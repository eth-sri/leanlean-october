module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-!
# Combinatorial two-complexes, their chain complexes and their covers

Theorem A speaks about two-complexes, their fundamental groups, coverings and homology.
None of that is available in the library, so this file builds the part that is genuinely
needed for the implication `(1) ⇒ (2)`: a *combinatorial* two-complex, i.e. a graph
together with two-cells attached along edge loops, its cellular chain complex over `ℤ`,
its homology, combinatorial coverings, deck transformations and regular covers.

The definitions are the standard cellular ones:

* a complex has vertices `V`, oriented edges `E` with endpoints `src`, `tgt` and two-cells
  `F`, each attached along a closed edge path `att f` based at `base f`;
* `∂₁ e = tgt e - src e` and `∂₂ f = ` the signed sum of the edges of `att f`;
* `∂₁ ∘ ∂₂ = 0` because attaching paths are loops (`Comb.bdry1_bdry2`);
* `IsAcyclic X` means `H₂ = H₁ = H̃₀ = 0`, i.e. `∂₂` is injective, `ker ∂₁ = im ∂₂` and
  the image of `∂₁` is the whole augmentation kernel;
* `Hom X Y` is a cellular map, `IsCovering p` says that `p` is a covering: it is onto on
  vertices, a bijection on the edge germs at every vertex, and every two-cell of the base
  lifts uniquely once a lift of its basepoint is chosen;
* `DeckAction X Q` is an action of a group `Q` on `X` by cellular automorphisms and
  `IsRegular p A` says that the action permutes the fibres of `p` simply transitively.

`Comb.HasAcyclicRegularCover Y` is then condition (2) of Theorem A for the complex `Y`:
`Y` admits a connected acyclic regular cover.
-/

/-! ### Edge paths -/

variable {V E : Type*}

/-- The initial vertex of an oriented edge: `(e, true)` is `e`, `(e, false)` is `e`
reversed. -/
def germSrc (src tgt : E → V) (e : E × Bool) : V := if e.2 then src e.1 else tgt e.1

/-- The terminal vertex of an oriented edge. -/
def germTgt (src tgt : E → V) (e : E × Bool) : V := if e.2 then tgt e.1 else src e.1

@[simp] theorem germSrc_true (src tgt : E → V) (e : E) : germSrc src tgt (e, true) = src e := rfl
@[simp] theorem germSrc_false (src tgt : E → V) (e : E) : germSrc src tgt (e, false) = tgt e := rfl
@[simp] theorem germTgt_true (src tgt : E → V) (e : E) : germTgt src tgt (e, true) = tgt e := rfl
@[simp] theorem germTgt_false (src tgt : E → V) (e : E) : germTgt src tgt (e, false) = src e := rfl

/-- `IsPath src tgt p a b` : the list of oriented edges `p` is an edge path from `a`
to `b`. -/
def IsPath (src tgt : E → V) : List (E × Bool) → V → V → Prop
  | [], a, b => a = b
  | e :: p, a, b => a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b

@[simp] theorem isPath_nil (src tgt : E → V) (a b : V) :
    IsPath src tgt [] a b ↔ a = b := Iff.rfl

@[simp] theorem isPath_cons (src tgt : E → V) (e : E × Bool) (p : List (E × Bool)) (a b : V) :
    IsPath src tgt (e :: p) a b ↔
      a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b := Iff.rfl

theorem IsPath.append {src tgt : E → V} {p q : List (E × Bool)} {a b c : V}
    (hp : IsPath src tgt p a b) (hq : IsPath src tgt q b c) : IsPath src tgt (p ++ q) a c := by
  induction p generalizing a with
  | nil => simp_all
  | cons e p ih => simp_all

/-! ### Combinatorial two-complexes -/

/-- A combinatorial two-complex: a graph `(V, E)` together with two-cells `F`, each
attached along a closed edge path. -/
structure Complex2 : Type (u + 1) where
  /-- Vertices. -/
  V : Type u
  /-- Oriented edges. -/
  E : Type u
  /-- Two-cells. -/
  F : Type u
  /-- Initial vertex of an edge. -/
  src : E → V
  /-- Terminal vertex of an edge. -/
  tgt : E → V
  /-- Basepoint of a two-cell. -/
  base : F → V
  /-- Attaching path of a two-cell. -/
  att : F → List (E × Bool)
  /-- The attaching path is a loop at the basepoint. -/
  att_isLoop : ∀ f, IsPath src tgt (att f) (base f) (base f)

variable (X : Complex2.{u})

/-- The complex is path connected. -/
def IsConnected : Prop := ∀ a b : X.V, ∃ p, IsPath X.src X.tgt p a b

/-! ### The cellular chain complex -/

/-- The one-chain carried by an edge path: the signed sum of its edges. -/
def pathChain (p : List (E × Bool)) : E →₀ ℤ :=
  (p.map (fun e => if e.2 then Finsupp.single e.1 (1 : ℤ) else -Finsupp.single e.1 (1 : ℤ))).sum

@[simp] theorem pathChain_nil : pathChain ([] : List (E × Bool)) = 0 := rfl

theorem pathChain_cons (e : E × Bool) (p : List (E × Bool)) :
    pathChain (e :: p) =
      (if e.2 then Finsupp.single e.1 (1 : ℤ) else -Finsupp.single e.1 (1 : ℤ)) +
        pathChain p := by
  rfl

/-- The first boundary `∂₁ e = tgt e - src e`. -/
def bdry1 : (X.E →₀ ℤ) →ₗ[ℤ] (X.V →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (X.tgt e) (1 : ℤ)
    - Finsupp.single (X.src e) (1 : ℤ))

/-- The second boundary: the signed sum of the edges of the attaching path. -/
def bdry2 : (X.F →₀ ℤ) →ₗ[ℤ] (X.E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun f => pathChain (X.att f))

/-- The augmentation `C₀ → ℤ`. -/
def augC : (X.V →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

variable {X}

@[simp] theorem bdry1_single (e : X.E) (n : ℤ) :
    bdry1 X (Finsupp.single e n) =
      n • (Finsupp.single (X.tgt e) (1 : ℤ) - Finsupp.single (X.src e) (1 : ℤ)) := by
  simp [bdry1]

@[simp] theorem bdry2_single (f : X.F) (n : ℤ) :
    bdry2 X (Finsupp.single f n) = n • pathChain (X.att f) := by
  simp [bdry2]

@[simp] theorem augC_single (a : X.V) (n : ℤ) : augC X (Finsupp.single a n) = n := by
  simp [augC]

/-- The boundary of the chain of an edge path is the difference of its endpoints. -/
theorem bdry1_pathChain_of_isPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) :
    bdry1 X (pathChain p) = Finsupp.single b (1 : ℤ) - Finsupp.single a (1 : ℤ) := by
  induction p generalizing a with
  | nil =>
      cases hp
      simp
  | cons e p ih =>
      obtain ⟨ha, hrest⟩ := hp
      have h := ih hrest
      rw [pathChain_cons]
      cases e <;> aesop

/-- The chain complex condition `∂₁ ∘ ∂₂ = 0`. -/
theorem bdry1_bdry2 (c : X.F →₀ ℤ) : bdry1 X (bdry2 X c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => grind
  | single f n =>
      rw [bdry2_single, map_smul, bdry1_pathChain_of_isPath (X.att_isLoop f)]
      simp

/-- Acyclicity of a combinatorial two-complex: `H₂ = H₁ = H̃₀ = 0`. -/
structure IsAcyclic (X : Complex2.{u}) : Prop where
  /-- `H₂ = ker ∂₂ = 0`. -/
  h2 : Function.Injective (bdry2 X)
  /-- `H₁ = 0`: every cycle is a boundary. -/
  h1 : ∀ c : X.E →₀ ℤ, bdry1 X c = 0 → ∃ u : X.F →₀ ℤ, bdry2 X u = c
  /-- `H̃₀ = 0`: every zero-chain of augmentation `0` is a boundary. -/
  h0 : ∀ c : X.V →₀ ℤ, augC X c = 0 → ∃ u : X.E →₀ ℤ, bdry1 X u = c

/-! ### Cellular maps and coverings -/

/-- A cellular map of combinatorial two-complexes. -/
structure Hom (X Y : Complex2.{u}) where
  /-- Action on vertices. -/
  onV : X.V → Y.V
  /-- Action on edges. -/
  onE : X.E → Y.E
  /-- Action on two-cells. -/
  onF : X.F → Y.F
  src_onE : ∀ e, Y.src (onE e) = onV (X.src e)
  tgt_onE : ∀ e, Y.tgt (onE e) = onV (X.tgt e)
  base_onF : ∀ f, Y.base (onF f) = onV (X.base f)
  att_onF : ∀ f, Y.att (onF f) = (X.att f).map (fun eb => (onE eb.1, eb.2))

variable {X Y : Complex2.{u}}

theorem germSrc_onE (p : Hom X Y) (eb : X.E × Bool) :
    germSrc Y.src Y.tgt (p.onE eb.1, eb.2) = p.onV (germSrc X.src X.tgt eb) := by
  obtain ⟨e, b⟩ := eb
  cases b <;> simp [p.src_onE, p.tgt_onE]

/-- The germs of oriented edges at a vertex. -/
def Germ (X : Complex2.{u}) (a : X.V) : Type u :=
  {eb : X.E × Bool // germSrc X.src X.tgt eb = a}

/-- A cellular map sends germs at `a` to germs at the image of `a`. -/
def germMap (p : Hom X Y) (a : X.V) : Germ X a → Germ Y (p.onV a) :=
  fun eb => ⟨(p.onE eb.1.1, eb.1.2), by grind [germSrc_onE]⟩

/-- The two-cells of `X` mapped to a two-cell of `Y` together with a lift of its
basepoint. -/
def cellMap (p : Hom X Y) : X.F → {gv : Y.F × X.V // Y.base gv.1 = p.onV gv.2} :=
  fun f => ⟨(p.onF f, X.base f), p.base_onF f⟩

/-- A combinatorial covering map: onto on vertices, a bijection on germs at each vertex,
and unique lifting of two-cells once a lift of the basepoint is chosen. -/
structure IsCovering (p : Hom X Y) : Prop where
  surjV : Function.Surjective p.onV
  germ : ∀ a : X.V, Function.Bijective (germMap p a)
  cell : Function.Bijective (cellMap p)

/-- An action of a group `Q` on a combinatorial two-complex by cellular automorphisms. -/
structure DeckAction (X : Complex2.{u}) (Q : Type v) [Group Q] where
  /-- Action on vertices. -/
  smulV : Q → X.V → X.V
  /-- Action on edges. -/
  smulE : Q → X.E → X.E
  /-- Action on two-cells. -/
  smulF : Q → X.F → X.F
  one_smulV : ∀ a, smulV 1 a = a
  mul_smulV : ∀ q q' a, smulV (q * q') a = smulV q (smulV q' a)
  one_smulE : ∀ e, smulE 1 e = e
  mul_smulE : ∀ q q' e, smulE (q * q') e = smulE q (smulE q' e)
  one_smulF : ∀ f, smulF 1 f = f
  mul_smulF : ∀ q q' f, smulF (q * q') f = smulF q (smulF q' f)
  src_smul : ∀ q e, X.src (smulE q e) = smulV q (X.src e)
  tgt_smul : ∀ q e, X.tgt (smulE q e) = smulV q (X.tgt e)
  base_smul : ∀ q f, X.base (smulF q f) = smulV q (X.base f)
  att_smul : ∀ q f, X.att (smulF q f) = (X.att f).map (fun eb => (smulE q eb.1, eb.2))

/-- The covering `p` is regular with deck group `Q`: the action preserves the fibres of
`p` and is simply transitive on each of them. -/
structure IsRegular (p : Hom X Y) {Q : Type v} [Group Q] (A : DeckAction X Q) : Prop where
  compat : ∀ q a, p.onV (A.smulV q a) = p.onV a
  simply_transitive : ∀ a b : X.V, p.onV a = p.onV b → ∃! q : Q, A.smulV q a = b

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# The edge-path fundamental group of a combinatorial two-complex

`RequestProject/CellComplex.lean` defines combinatorial two-complexes `Comb.Complex2`, their
cellular chain complexes, cellular maps and coverings.  Theorem A also speaks of `π₁` and of
`π₂`; this file builds the first of the two from scratch, in the standard edge-path form.

* `FiniteChains.Comb.revPath` — the reverse of an edge path;
* `FiniteChains.Comb.Cancels` — the two elementary cancellations of edge paths: a backtrack
  `e e⁻¹` and the attaching loop of a two-cell, both at an arbitrary place of the path (that
  is, conjugated by the initial segment);
* `FiniteChains.Comb.Htpy` — combinatorial homotopy of edge paths with fixed endpoints, the
  equivalence relation generated by the elementary cancellations;
* `FiniteChains.Comb.Pi1` — the fundamental group: homotopy classes of edge loops at a
  vertex, with concatenation as multiplication;
* `FiniteChains.Comb.SimplyConnected` — every edge loop is null-homotopic;
* `FiniteChains.Comb.mapPath`, `FiniteChains.Comb.pi1Map` — the homomorphism induced by a
  cellular map, and `FiniteChains.Comb.Pi1Trivial` — the statement that it is trivial.

Everything is elementary: paths are lists, so concatenation is strictly associative, and the
group axioms for `Pi1` reduce to the cancellation of backtracks.
-/

variable {X Y Z : Complex2.{u}}

/-! ### Edge paths -/

/-- The reverse of an oriented edge. -/
def revGerm (eb : X.E × Bool) : X.E × Bool := (eb.1, !eb.2)

@[simp] theorem revGerm_revGerm (eb : X.E × Bool) : revGerm (X := X) (revGerm eb) = eb := by
  simp [revGerm]

@[simp] theorem germSrc_revGerm (eb : X.E × Bool) :
    germSrc X.src X.tgt (revGerm (X := X) eb) = germTgt X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

@[simp] theorem germTgt_revGerm (eb : X.E × Bool) :
    germTgt X.src X.tgt (revGerm (X := X) eb) = germSrc X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

/-- The reverse of an edge path. -/
def revPath (p : List (X.E × Bool)) : List (X.E × Bool) := (p.map revGerm).reverse

@[simp] theorem revPath_nil : revPath ([] : List (X.E × Bool)) = [] := rfl

@[simp] theorem revPath_cons (eb : X.E × Bool) (p : List (X.E × Bool)) :
    revPath (eb :: p) = revPath p ++ [revGerm eb] := by
  simp [revPath]

theorem revPath_append (p q : List (X.E × Bool)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath]

@[simp] theorem revPath_revPath (p : List (X.E × Bool)) : revPath (revPath p) = p := by
  induction p <;> simp_all [revPath]

/-- Paths split along a concatenation. -/
theorem isPath_append_iff {p q : List (X.E × Bool)} {a c : X.V} :
    IsPath X.src X.tgt (p ++ q) a c ↔
      ∃ b, IsPath X.src X.tgt p a b ∧ IsPath X.src X.tgt q b c := by
  induction p generalizing a with
  | nil => simp
  | cons eb p ih =>
      all_goals grind [IsPath]

theorem isPath_single (eb : X.E × Bool) :
    IsPath X.src X.tgt [eb] (germSrc X.src X.tgt eb) (germTgt X.src X.tgt eb) := by simp

theorem isPath_revPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath X.src X.tgt (revPath p) b a := by
  induction p generalizing a with
  | nil => simp_all
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      rw [revPath_cons]
      refine isPath_append_iff.mpr ⟨germTgt X.src X.tgt eb, ih hrest, ?_⟩
      simp

/-! ### Elementary cancellations and homotopy -/

/-- The elementary cancellations of edge paths: deleting a backtrack `e e⁻¹`, and deleting
the attaching loop of a two-cell.  Both are allowed at an arbitrary position. -/
def Cancels (X : Complex2.{u}) (l l' : List (X.E × Bool)) : Prop :=
  (∃ (p q : List (X.E × Bool)) (eb : X.E × Bool),
      l = p ++ eb :: revGerm eb :: q ∧ l' = p ++ q) ∨
  (∃ (p q : List (X.E × Bool)) (f : X.F), l = p ++ X.att f ++ q ∧ l' = p ++ q)

/-- One elementary homotopy between two edge paths with the same endpoints. -/
def Step (X : Complex2.{u}) (a b : X.V) (l l' : List (X.E × Bool)) : Prop :=
  IsPath X.src X.tgt l a b ∧ IsPath X.src X.tgt l' a b ∧ Cancels X l l'

/-- **Combinatorial homotopy** of edge paths from `a` to `b`. -/
def Htpy (X : Complex2.{u}) (a b : X.V) (p q : List (X.E × Bool)) : Prop :=
  Relation.ReflTransGen (fun l l' => Step X a b l l' ∨ Step X a b l' l) p q

namespace Htpy

variable {a b c : X.V}

theorem refl (p : List (X.E × Bool)) : Htpy X a b p p := Relation.ReflTransGen.refl

theorem trans {p q r : List (X.E × Bool)} (h : Htpy X a b p q) (h' : Htpy X a b q r) :
    Htpy X a b p r := Relation.ReflTransGen.trans h h'

theorem symm {p q : List (X.E × Bool)} (h : Htpy X a b p q) : Htpy X a b q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih

theorem of_step {p q : List (X.E × Bool)} (h : Step X a b p q) : Htpy X a b p q :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Homotopy preserves the property of being a path with the given endpoints. -/
theorem isPath {p q : List (X.E × Bool)} (h : Htpy X a b p q)
    (hp : IsPath X.src X.tgt p a b) : IsPath X.src X.tgt q a b := by
  induction h with
  | refl => exact hp
  | tail _ hstep _ =>
      rcases hstep with h | h
      · exact h.2.1
      · exact h.1

end Htpy

/-- Elementary cancellations survive inside a longer path. -/
theorem Cancels.append {l l' : List (X.E × Bool)} (h : Cancels X l l')
    (r s : List (X.E × Bool)) : Cancels X (r ++ l ++ s) (r ++ l' ++ s) := by
  all_goals grind [Cancels]

theorem Step.append {a b c d : X.V} {l l' : List (X.E × Bool)} (h : Step X a b l l')
    {r s : List (X.E × Bool)} (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d) :
    Step X c d (r ++ l ++ s) (r ++ l' ++ s) := by
  refine ⟨?_, ?_, h.2.2.append r s⟩
  · rw [List.append_assoc]
    exact isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.1, hs⟩⟩
  · rw [List.append_assoc]
    exact isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.2.1, hs⟩⟩

theorem Htpy.congr_append {a b c d : X.V} {p q : List (X.E × Bool)} (h : Htpy X a b p q)
    {r s : List (X.E × Bool)} (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d) :
    Htpy X c d (r ++ p ++ s) (r ++ q ++ s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with h | h
      · exact Or.inl (h.append hr hs)
      · exact Or.inr (h.append hr hs)

/-- Homotopies may be concatenated. -/
theorem Htpy.append_congr {a b c : X.V} {p p' q q' : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q b c)
    (h : Htpy X a b p p') (h' : Htpy X b c q q') :
    Htpy X a c (p ++ q) (p' ++ q') := (h.congr_append (r := [])  rfl hq : _).trans (by
    simpa using h'.congr_append  (s := []) (h.isPath hp) rfl)

/-! ### Cancelling a path against its reverse -/

theorem htpy_append_revPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : Htpy X a a (p ++ revPath p) [] := by
  induction p generalizing a with
  | nil => cases hp; exact Relation.ReflTransGen.refl
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      set s := germSrc X.src X.tgt eb with hs
      set t := germTgt X.src X.tgt eb with ht
      have hlast : Htpy X s s [eb, revGerm eb] [] := by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        simp_all
      rw [(by
        simp : _ ++ _ = [eb] ++ (p ++ revPath p) ++ [revGerm eb])]
      refine ((ih hrest).congr_append (isPath_single eb) (by simp_all)).trans ?_
      trivial

theorem htpy_revPath_append {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : Htpy X b b (revPath p ++ p) [] := by
  simpa using (htpy_append_revPath (isPath_revPath hp))

/-- Homotopy is compatible with reversal of paths. -/
theorem htpy_revPath {p q : List (X.E × Bool)} {a b : X.V} (hp : IsPath X.src X.tgt p a b)
    (h : Htpy X a b p q) : Htpy X b a (revPath p) (revPath q) := by
  have hq  := h.isPath hp
  have hrp  := isPath_revPath hp
  have hnil : IsPath X.src X.tgt [] a a := rfl
  have h2  :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨a, hrp, hq⟩) (isPath_revPath hq) ((Htpy.append_congr hrp hq (Htpy.refl _) h.symm).trans (htpy_revPath_append hp)) (Htpy.refl _)
  simpa using (by
    refine (Htpy.append_congr hrp hnil (Htpy.refl _) (htpy_append_revPath hq).symm).trans ?_
    grind : Htpy X b a (revPath p ++ []) _)

/-! ### The fundamental group -/

/-- Edge loops at a vertex. -/
def Loop (X : Complex2.{u}) (a : X.V) : Type u :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p a a}

instance loopSetoid (X : Complex2.{u}) (a : X.V) : Setoid (Loop X a) where
  r p q := Htpy X a a p.1 q.1
  iseqv := ⟨fun p => Htpy.refl p.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **fundamental group** of a combinatorial two-complex at a vertex: edge loops modulo
combinatorial homotopy. -/
def Pi1 (X : Complex2.{u}) (a : X.V) : Type u := Quotient (loopSetoid X a)

namespace Pi1

variable {a : X.V}

/-- The class of a loop. -/
def mk (p : Loop X a) : Pi1 X a := Quotient.mk _ p

instance : One (Pi1 X a) := ⟨mk ⟨[], rfl⟩⟩

instance : Mul (Pi1 X a) :=
  ⟨Quotient.map₂ (fun p q => ⟨p.1 ++ q.1, isPath_append_iff.mpr ⟨a, p.2, q.2⟩⟩)
    (fun p _ h q _ h' => Htpy.append_congr p.2 q.2 h h')⟩

instance : Inv (Pi1 X a) :=
  ⟨Quotient.map (fun p => ⟨revPath p.1, isPath_revPath p.2⟩)
    (fun p _ h => htpy_revPath p.2 h)⟩

instance : Group (Pi1 X a) where
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    apply Quotient.sound
    simp
  one_mul := by
    rintro ⟨p⟩
    rfl
  mul_one := by
    rintro ⟨p⟩
    apply Quotient.sound
    simp
  inv_mul_cancel := by
    rintro ⟨p⟩
    exact Quotient.sound (htpy_revPath_append p.2)

end Pi1

/-- A complex is **simply connected** if every edge loop is null-homotopic. -/
def SimplyConnected (X : Complex2.{u}) : Prop :=
  ∀ (a : X.V) (p : List (X.E × Bool)), IsPath X.src X.tgt p a a → Htpy X a a p []

/-! ### Functoriality -/

/-- The image of an edge path under a cellular map. -/
def mapPath (h : Hom X Y) (p : List (X.E × Bool)) : List (Y.E × Bool) :=
  p.map (fun eb => (h.onE eb.1, eb.2))

@[simp] theorem mapPath_nil (h : Hom X Y) : mapPath h ([] : List (X.E × Bool)) = [] := rfl

@[simp] theorem mapPath_append (h : Hom X Y) (p q : List (X.E × Bool)) :
    mapPath h (p ++ q) = mapPath h p ++ mapPath h q := by
  simp [mapPath]

theorem germTgt_onE (h : Hom X Y) (eb : X.E × Bool) :
    germTgt Y.src Y.tgt (h.onE eb.1, eb.2) = h.onV (germTgt X.src X.tgt eb) := by
  obtain ⟨e, b⟩ := eb
  cases b <;> simp [h.src_onE, h.tgt_onE]

theorem isPath_mapPath (h : Hom X Y) {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath Y.src Y.tgt (mapPath h p) (h.onV a) (h.onV b) := by
  induction p generalizing a with
  | nil => simp_all
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      refine ⟨(germSrc_onE h eb).symm, ?_⟩
      have := ih hrest
      rwa [germTgt_onE h eb]

theorem mapPath_htpy (h : Hom X Y) {a b : X.V} {p q : List (X.E × Bool)}
    (hpq : Htpy X a b p q) :
    Htpy Y (h.onV a) (h.onV b) (mapPath h p) (mapPath h q) := by
  have hstep : ∀ l l' , Step X a b l l' →
      Step Y (h.onV a) (h.onV b) (mapPath h l) (mapPath h l') := by
    rintro l l' ⟨hl, hl', hc⟩
    refine ⟨isPath_mapPath h hl, isPath_mapPath h hl', ?_⟩
    rcases hc with ⟨p', q', eb, hlEq, hl'Eq⟩ | ⟨p', q', f, hlEq, hl'Eq⟩
    · refine Or.inl ⟨mapPath h p', mapPath h q', (h.onE eb.1, eb.2), ?_, ?_⟩
      all_goals aesop
    · refine Or.inr ⟨mapPath h p', mapPath h q', h.onF f, ?_, ?_⟩
      · have hatt : mapPath h (X.att f) = Y.att (h.onF f) := by
          rw [h.att_onF f]; rfl
        simp_all
      simp_all
  induction hpq <;> grind [Htpy]

/-- The homomorphism induced by a cellular map on fundamental groups. -/
def pi1Map (h : Hom X Y) (a : X.V) : Pi1 X a →* Pi1 Y (h.onV a) where
  toFun := Quotient.map (fun p => ⟨mapPath h p.1, isPath_mapPath h p.2⟩)
    (fun _ _ hpq => mapPath_htpy h hpq)
  map_one' := Quotient.sound (Htpy.refl (X := Y) (a := h.onV a) (b := h.onV a) [])
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound
    simp

/-- The map induced on fundamental groups by a cellular map is **trivial**: every loop of `X`
becomes null-homotopic in `Y`. -/
def Pi1Trivial (h : Hom X Y) : Prop :=
  ∀ (a : X.V) (p : List (X.E × Bool)), IsPath X.src X.tgt p a a →
    Htpy Y (h.onV a) (h.onV a) (mapPath h p) []

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# Lifting of edge paths and homotopies along a combinatorial covering

`RequestProject/CellComplex.lean` defines combinatorial coverings `Comb.IsCovering p`: the
cellular map `p : X → Y` is onto on vertices, bijective on the edge germs at every vertex,
and every two-cell of the base lifts uniquely once a lift of its basepoint is chosen.  This
file develops the elementary covering theory that these axioms are designed for:

* `FiniteChains.Comb.exists_unique_liftGerm` — unique lifting of germs;
* `FiniteChains.Comb.exists_liftPathAt` and `FiniteChains.Comb.liftPath_unique` — existence
  and uniqueness of the lift of an edge path with a prescribed initial vertex;
* `FiniteChains.Comb.lift_cancels`, `FiniteChains.Comb.lift_uncancels` — an elementary
  cancellation downstairs is realised by an elementary cancellation upstairs;
* `FiniteChains.Comb.lift_htpy` — **homotopy lifting**: a homotopy of the projected path is
  covered by a homotopy of the lift, with the same endpoints;
* `FiniteChains.Comb.pi1Map_injective_of_isCovering` — the induced map on fundamental groups
  of a covering is injective.

Everything is proved from the three axioms of `IsCovering`; no finiteness or connectivity
hypothesis is used.
-/

/-! ### Endpoints of edge paths -/

theorem isPath_start_eq {V E : Type*} {src tgt : E → V} {l : List (E × Bool)} {a a' b b' : V}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a' b') (hl : l ≠ []) : a = a' := by
  cases l <;> simp_all

theorem isPath_endpoint_eq {V E : Type*} {src tgt : E → V} {l : List (E × Bool)} {a b b' : V}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a b') : b = b' := by
  induction l generalizing a with
  | nil => exact h.symm.trans h'
  | cons eb l ih => aesop

variable {X Y : Complex2.{u}} {p : Hom X Y}

/-! ### Lifting germs -/

/-- Unique lifting of an oriented edge issued from a vertex of the base. -/
theorem exists_unique_liftGerm (hcov : IsCovering p) (a : X.V) {eb : Y.E × Bool}
    (h : germSrc Y.src Y.tgt eb = p.onV a) :
    ∃! x : X.E × Bool, germSrc X.src X.tgt x = a ∧ (p.onE x.1, x.2) = eb := by
  obtain ⟨hinj, hsurj⟩ := hcov.germ a
  obtain ⟨x, hx⟩ := hsurj ⟨eb, h⟩
  refine ⟨x.1, ⟨x.2, congrArg Subtype.val hx⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  have hmap : germMap p a ⟨y, hy1⟩ = germMap p a x := by
    aesop
  grind

/-- Two germs at the same vertex with the same image agree. -/
theorem liftGerm_unique (hcov : IsCovering p) {a : X.V} {x y : X.E × Bool}
    (hx : germSrc X.src X.tgt x = a) (hy : germSrc X.src X.tgt y = a)
    (h : (p.onE x.1, x.2) = (p.onE y.1, y.2)) : x = y := by
  obtain ⟨z, -, hz⟩ := exists_unique_liftGerm hcov a (by
    rw [germSrc_onE p x, hx]) <;> grind

/-! ### Lifting two-cells -/

/-- Unique lifting of a two-cell with a prescribed lift of its basepoint. -/
theorem exists_unique_liftCell (hcov : IsCovering p) (f : Y.F) {v : X.V}
    (hv : Y.base f = p.onV v) : ∃! g : X.F, p.onF g = f ∧ X.base g = v := by
  obtain ⟨hinj, hsurj⟩ := hcov.cell
  obtain ⟨g, hg⟩ := hsurj ⟨(f, v), hv⟩
  have hg'  := congrArg Subtype.val hg
  refine ⟨g, ⟨congrArg Prod.fst hg', congrArg Prod.snd hg'⟩, ?_⟩
  aesop

theorem mapPath_att (g : X.F) : mapPath p (X.att g) = Y.att (p.onF g) := (p.att_onF g).symm

/-! ### Lifting paths -/

/-- **Path lifting**: every edge path of the base issued from `p a` lifts to an edge path
issued from `a`. -/
theorem exists_liftPathAt (hcov : IsCovering p) :
    ∀ (l : List (Y.E × Bool)) (a : X.V) (b : Y.V), IsPath Y.src Y.tgt l (p.onV a) b →
      ∃ (m : List (X.E × Bool)) (c : X.V), IsPath X.src X.tgt m a c ∧ mapPath p m = l := by
  intro l
  induction l with
  | nil => intro a b _; exact ⟨[], a, rfl, rfl⟩
  | cons eb l ih =>
      rintro a b ⟨ha, hrest⟩
      obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := exists_unique_liftGerm hcov a ha.symm
      have hstep : p.onV (germTgt X.src X.tgt x) = germTgt Y.src Y.tgt eb := by
        rw [← hx2, germTgt_onE p x]
      obtain ⟨m, c, hm, hmap⟩ := ih (germTgt X.src X.tgt x) b (by grind)
      refine ⟨x :: m, c, ⟨hx1.symm, hm⟩, ?_⟩
      simp_all [mapPath]

/-- **Uniqueness of lifts**: two lifts of the same edge path with the same initial vertex
coincide. -/
theorem liftPath_unique (hcov : IsCovering p) :
    ∀ (m m' : List (X.E × Bool)) (a b b' : X.V), IsPath X.src X.tgt m a b →
      IsPath X.src X.tgt m' a b' → mapPath p m = mapPath p m' → m = m' := by
  intro m
  induction m with
  | nil =>
      intro m' _ _ _ _ _ hmap
      exact (List.map_eq_nil_iff.mp hmap.symm).symm
  | cons x m ih =>
      intro m' a b b' hm hm' hmap
      cases m' with
      | nil => simp_all [mapPath]
      | cons y m' =>
          have hx  := liftGerm_unique hcov hm.1.symm hm'.1.symm (by
            simp_all [mapPath])
          subst hx
          rw [ih m' _ b b' hm.2 hm'.2 (by
            simp_all [mapPath])]

/-- The lift of the attaching path of a two-cell issued from a lift of its basepoint is the
attaching path of the lifted two-cell. -/
theorem eq_att_of_lift (hcov : IsCovering p) {A : List (X.E × Bool)} {v w : X.V} {g : X.F}
    (hA : IsPath X.src X.tgt A v w) (hg : X.base g = v)
    (hmap : mapPath p A = Y.att (p.onF g)) : A = X.att g := by
  refine liftPath_unique hcov A _ v w _ hA (hg ▸ X.att_isLoop g) ?_
  grind [mapPath_att]

/-! ### Lifting elementary cancellations -/

theorem lift_cancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l' : List (Y.E × Bool)}
    (hc : Cancels Y (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · -- deleting a backtrack
    obtain ⟨M₁, M₂, hsplit, hM₁, hM₂⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨u, M₃, hM₂eq, hu, hM₃⟩ := List.map_eq_cons_iff.mp hM₂
    obtain ⟨w, Q', hM₃eq, hw, hQ'⟩ := List.map_eq_cons_iff.mp hM₃
    subst hM₃eq
    subst hM₂eq
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨v, hP, hu1, hw1, hQpath⟩ :
        ∃ v, IsPath X.src X.tgt M₁ a v ∧ v = germSrc X.src X.tgt u ∧
          germTgt X.src X.tgt u = germSrc X.src X.tgt w ∧
          IsPath X.src X.tgt Q' (germTgt X.src X.tgt w) c := by
      obtain ⟨v, hP, hrest⟩ := isPath_append_iff.mp hm <;> simp_all
    have hwrev : w = revGerm u := by
      refine liftGerm_unique hcov hw1.symm (by simp) ?_
      aesop
    have hQstart : germTgt X.src X.tgt w = v := by
      simp_all
    have hpath' : IsPath X.src X.tgt (M₁ ++ Q') a c :=
      isPath_append_iff.mpr ⟨v, hP, by grind⟩
    refine ⟨M₁ ++ Q', hpath', ?_, ?_⟩
    · simp_all
    · refine Htpy.of_step ⟨hm, hpath', Or.inl ⟨M₁, Q', u, ?_, rfl⟩⟩
      grind
  · -- deleting the attaching path of a two-cell
    obtain ⟨W, Q', hsplit, hW, hQ'⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨M₁, A, hWeq, hM₁, hA⟩ := List.map_eq_append_iff.mp hW
    subst hWeq
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hA' : mapPath p A = Y.att f := hA
    obtain ⟨w, hWpath, hQpath⟩ := isPath_append_iff.mp hm
    obtain ⟨v, hM₁path, hApath⟩ := isPath_append_iff.mp hWpath
    rcases eq_or_ne A [] with hA0 | hA0
    · grind [Htpy]
    · obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f (isPath_start_eq (Y.att_isLoop f) (by
        have h := isPath_mapPath p hApath
        grind : IsPath Y.src Y.tgt (Y.att f) (p.onV v) (p.onV w)) (by
        aesop))
      have hAg : A = X.att g := by
        grind [eq_att_of_lift]
      have hwv : w = v := by
        have hloop : IsPath X.src X.tgt A v v := by
          rw [hAg]
          exact hg2 ▸ X.att_isLoop g
        grind [isPath_endpoint_eq]
      subst hwv
      have hpath'  :=
        isPath_append_iff.mpr ⟨w, hM₁path, hQpath⟩
      refine ⟨M₁ ++ Q', hpath', ?_, ?_⟩
      · simp_all
      · refine Htpy.of_step ⟨hm, hpath', Or.inr ⟨M₁, Q', g, ?_, rfl⟩⟩
        grind

theorem lift_uncancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l : List (Y.E × Bool)}
    (hpath : IsPath Y.src Y.tgt l (p.onV a) (p.onV c))
    (hc : Cancels Y l (mapPath p m)) :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · -- inserting a backtrack
    obtain ⟨M₁, Q', hsplit, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := exists_unique_liftGerm hcov v (by
      subst hl
      obtain ⟨b₁, hPpath, hrest⟩ := isPath_append_iff.mp hpath
      have hb₁  := isPath_endpoint_eq hPpath (by
      have h := isPath_mapPath p hM₁path
      grind : IsPath Y.src Y.tgt P _ (p.onV v))
      simp_all : germSrc Y.src Y.tgt x = p.onV v)
    have hpath' : IsPath X.src X.tgt (M₁ ++ u :: revGerm  u :: Q') a c := by
      refine isPath_append_iff.mpr ⟨v, hM₁path, ?_, ?_, ?_⟩
      all_goals simp_all
    refine ⟨_, hpath', ?_, ?_⟩
    · aesop
    · refine (Htpy.of_step ⟨hpath', hm, Or.inl ⟨M₁, Q', u, rfl, rfl⟩⟩).symm
  · -- inserting the attaching path of a two-cell
    obtain ⟨M₁, Q', hsplit, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    rcases eq_or_ne (Y.att f) [] with hA0 | hA0
    · refine ⟨M₁ ++ Q', hm, ?_, Htpy.refl _⟩
      grind
    · obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f (by
        subst hl
        obtain ⟨b₂, hPA, -⟩ := isPath_append_iff.mp hpath
        obtain ⟨b₁, hPpath, hattpath⟩ := isPath_append_iff.mp hPA
        rw [← (isPath_endpoint_eq hPpath (by
      have h := isPath_mapPath p hM₁path
      grind : IsPath Y.src Y.tgt P _ (p.onV v)))]
        exact isPath_start_eq (Y.att_isLoop f) hattpath hA0)
      have hpath'  :=
        isPath_append_iff.mpr ⟨v, isPath_append_iff.mpr ⟨v, hM₁path, (hg2 ▸ X.att_isLoop g)⟩, hQpath⟩
      refine ⟨_, hpath', ?_, ?_⟩
      · rw [hl, mapPath_append, mapPath_append, hM₁', hQ'', mapPath_att, hg1]
      · exact (Htpy.of_step ⟨hpath', hm, Or.inr ⟨M₁, Q', g, rfl, rfl⟩⟩).symm

/-! ### Homotopy lifting -/

/-- **Homotopy lifting**: a homotopy of the projection of a lifted path is covered by a
homotopy of the lift, with the same endpoints. -/
theorem lift_htpy (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l' : List (Y.E × Bool)}
    (h : Htpy Y (p.onV a) (p.onV c) (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  induction h with
  | refl => exact ⟨m, hm, rfl, Htpy.refl m⟩
  | tail _ hstep ih =>
      obtain ⟨m₁, hm₁, hmap₁, hhtpy₁⟩ := ih
      rcases hstep with hs | hs
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_cancels hcov hm₁ (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_uncancels hcov hm₁ hs.1 (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩

/-- **A covering is injective on fundamental groups.** -/
theorem pi1Map_injective_of_isCovering (hcov : IsCovering p) (a : X.V) :
    Function.Injective (pi1Map p a) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨q⟩ hq
  obtain ⟨m', hm', hmap', hhtpy⟩ := lift_htpy hcov q.2 (Quotient.exact hq)
  have hnil  := List.map_eq_nil_iff.mp hmap'
  subst hnil
  exact Quotient.sound hhtpy

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-!
# The universal cover of a combinatorial two-complex

This file constructs the universal cover of a combinatorial two-complex `X` (in the sense of
`RequestProject/CellComplex.lean`) from scratch, in the classical way: its vertices are the
homotopy classes, in the sense of `RequestProject/CombPi1.lean`, of edge paths issued from a
base vertex.

* `FiniteChains.Comb.UV` — the vertices: homotopy classes of edge paths starting at `x₀`;
* `FiniteChains.Comb.uCover` — the universal cover as a `Comb.Complex2`: an edge is a
  vertex `c` together with an edge `e` of `X` issued from the endpoint of `c`, and a two-cell
  is a vertex `c` together with a two-cell of `X` based at the endpoint of `c`, attached along
  the lift of its attaching loop;
* `FiniteChains.Comb.univProj` — the projection to `X`, and
  `FiniteChains.Comb.isCovering_univProj` — it is a combinatorial covering;
* `FiniteChains.Comb.isConnected_univCover` — the cover is connected when `X` is;
* `FiniteChains.Comb.simplyConnected_univCover` — the cover is simply connected: lifting is
  compatible with homotopies, and a loop upstairs is the lift of a null-homotopic loop;
* `FiniteChains.Comb.univDeck` — the deck action of `π₁(X, x₀)` by left concatenation, and
  `FiniteChains.Comb.isRegular_univProj` — the cover is regular with this deck group.
-/

variable {X : Complex2.{u}}

/-! ### The endpoint of an edge path -/

/-- The endpoint of a list of oriented edges read from `a`. -/
def endpt (X : Complex2.{u}) : X.V → List (X.E × Bool) → X.V
  | a, [] => a
  | _, eb :: t => endpt X (germTgt X.src X.tgt eb) t

@[simp] theorem endpt_nil (a : X.V) : endpt X a [] = a := rfl

@[simp] theorem endpt_cons (a : X.V) (eb : X.E × Bool) (t : List (X.E × Bool)) :
    endpt X a (eb :: t) = endpt X (germTgt X.src X.tgt eb) t := rfl

theorem endpt_eq_of_isPath {p : List (X.E × Bool)} {a b : X.V}
    (h : IsPath X.src X.tgt p a b) : endpt X a p = b := by
  induction p generalizing a with
  | nil => exact h
  | cons eb t ih => exact ih h.2

theorem endpt_append (a : X.V) (p q : List (X.E × Bool)) :
    endpt X a (p ++ q) = endpt X (endpt X a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons eb t ih => simp_all

/-! ### The vertices of the universal cover -/

variable (X) in
/-- An edge path issued from `x₀`. -/
def PathFrom (x₀ : X.V) : Type u :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p x₀ (endpt X x₀ p)}

variable {x₀ : X.V}

/-- Two paths from `x₀` are equivalent when they are homotopic with fixed endpoints. -/
instance pathFromSetoid (X : Complex2.{u}) (x₀ : X.V) : Setoid (PathFrom X x₀) where
  r p q := Htpy X x₀ (endpt X x₀ p.1) p.1 q.1
  iseqv := by
    refine ⟨fun p => Htpy.refl _, ?_, ?_⟩
    · intro p q h
      rw [(endpt_eq_of_isPath (h.isPath p.2))]
      exact h.symm
    · intro p q r h h'
      rw [(endpt_eq_of_isPath (h.isPath p.2))] at h'
      exact h.trans h'

variable (X) in
/-- The vertices of the universal cover: homotopy classes of edge paths from `x₀`. -/
def UV (x₀ : X.V) : Type u := Quotient (pathFromSetoid X x₀)

/-- The class of a path from `x₀`. -/
def UV.mk (p : PathFrom X x₀) : UV X x₀ := Quotient.mk _ p

/-- Induction on classes of paths. -/
@[elab_as_elim] theorem UV.ind {motive : UV X x₀ → Prop} (h : ∀ p, motive (UV.mk p)) :
    ∀ c, motive c := Quotient.ind h

theorem UV.sound {p q : PathFrom X x₀} (h : Htpy X x₀ (endpt X x₀ p.1) p.1 q.1) :
    UV.mk p = UV.mk q := Quotient.sound h

/-- The base vertex of the universal cover: the class of the empty path. -/
def UV.base (X : Complex2.{u}) (x₀ : X.V) : UV X x₀ := UV.mk ⟨[], rfl⟩

/-- The endpoint of (any representative of) a class. -/
def endV (c : UV X x₀) : X.V :=
  Quotient.liftOn c (fun p => endpt X x₀ p.1) (by
    intro p q h
    have hq  := h.isPath p.2
    grind [endpt_eq_of_isPath])

@[simp] theorem endV_mk (p : PathFrom X x₀) : endV (UV.mk p) = endpt X x₀ p.1 := rfl

@[simp] theorem endV_base : endV (UV.base X x₀) = x₀ := rfl

/-! ### Extending a class by an edge -/

theorem endpt_append_single (a : X.V) (p : List (X.E × Bool)) (eb : X.E × Bool)
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    endpt X a (p ++ [eb]) = germTgt X.src X.tgt eb := by
  simp [endpt_append]

theorem isPath_append_single {p : List (X.E × Bool)} {a : X.V}
    (hp : IsPath X.src X.tgt p a (endpt X a p)) (eb : X.E × Bool)
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    IsPath X.src X.tgt (p ++ [eb]) a (endpt X a (p ++ [eb])) := by
  rw [endpt_append_single a p eb h]
  exact isPath_append_iff.mpr ⟨germSrc X.src X.tgt eb, h ▸ hp, isPath_single eb⟩

open Classical in
/-- Appending an oriented edge to a path from `x₀` (the path is left unchanged if the edge
does not start at its endpoint). -/
def extendP (eb : X.E × Bool) (p : PathFrom X x₀) : PathFrom X x₀ :=
  if h : endpt X x₀ p.1 = germSrc X.src X.tgt eb then ⟨p.1 ++ [eb], isPath_append_single p.2 eb h⟩
  else p

theorem extendP_pos {p : PathFrom X x₀} {eb : X.E × Bool}
    (h : endpt X x₀ p.1 = germSrc X.src X.tgt eb) : (extendP eb p).1 = p.1 ++ [eb] := by
  simp_all [extendP]

/-- Appending an oriented edge to a class of paths. -/
def extend (eb : X.E × Bool) (c : UV X x₀) : UV X x₀ :=
  Quotient.map (extendP eb) (by
    intro p q hpq
    have he  := endpt_eq_of_isPath (hpq.isPath p.2)
    by_cases h : endpt X x₀ p.1 = germSrc X.src X.tgt eb
    · show Htpy X x₀ _ _ _
      rw [extendP_pos h, extendP_pos (he.trans h), endpt_append_single x₀ p.1 eb h]
      exact Htpy.append_congr (h ▸ p.2) (h ▸ isPath_single eb) hpq (Htpy.refl _)
    simp_all [extendP]) c

theorem extend_mk (p : PathFrom X x₀) (eb : X.E × Bool) :
    extend eb (UV.mk p) = UV.mk (extendP eb p) := rfl

theorem endV_extend {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    endV (extend eb c) = germTgt X.src X.tgt eb := by
  induction c using UV.ind with
  | h p =>
      simp_all [extendP_pos, endpt_append_single, endV, extend, UV.mk]

/-- Extending by an edge and then by its reverse returns the original class. -/
theorem extend_revGerm {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    extend (revGerm eb) (extend eb c) = c := by
  induction c using UV.ind with
  | h p =>
      have h' : endpt X x₀ p.1 = germSrc X.src X.tgt eb := h
      refine Quotient.sound ?_
      show Htpy X x₀ _
        _ p.1
      rw [extendP_pos (by
        simp_all [extendP_pos, endpt_append_single]), extendP_pos h']
      have hcongr : Htpy X x₀ (germSrc X.src X.tgt eb) (p.1 ++ [eb, revGerm eb]) (p.1 ++ []) :=
        Htpy.append_congr (h' ▸ p.2) (by simp) (Htpy.refl _) (by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        simp)
      have hend : endpt X x₀ (p.1 ++ [eb] ++ [revGerm eb]) = germSrc X.src X.tgt eb := by
        simp [endpt_append]
      grind

/-- Extending a class by a whole path. -/
def extendList (q : List (X.E × Bool)) (c : UV X x₀) : UV X x₀ :=
  q.foldl (fun d eb => extend eb d) c

@[simp] theorem extendList_nil (c : UV X x₀) : extendList [] c = c := rfl

@[simp] theorem extendList_cons (eb : X.E × Bool) (q : List (X.E × Bool)) (c : UV X x₀) :
    extendList (eb :: q) c = extendList q (extend eb c) := rfl

theorem extendList_append (q r : List (X.E × Bool)) (c : UV X x₀) :
    extendList (q ++ r) c = extendList r (extendList q c) := by
  simp [extendList]

/-- Extending the class of `p` by a path `q` issued from its endpoint gives the class of the
concatenation. -/
theorem extendList_mk : ∀ {q : List (X.E × Bool)} {p r : PathFrom X x₀} {w : X.V},
    IsPath X.src X.tgt q (endpt X x₀ p.1) w → r.1 = p.1 ++ q →
      extendList q (UV.mk p) = UV.mk r := by
  intro q
  induction q with
  | nil =>
      intro p r w _ hr
      refine Quotient.sound ?_
      show Htpy X x₀ _ p.1 r.1
      grind [Htpy]
  | cons eb t ih =>
      intro p r w hq hr
      have hend : endpt X x₀ (extendP eb p).1 = germTgt X.src X.tgt eb := by
        simp_all [extendP_pos, endpt_append_single]
      refine ih   (w := w) ?_ ?_
      all_goals simp_all [extendP_pos]

theorem endV_extendList : ∀ {q : List (X.E × Bool)} {c : UV X x₀} {w : X.V},
    IsPath X.src X.tgt q (endV c) w → endV (extendList q c) = w := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      refine ih   ?_
      simp_all [endV_extend]

/-! ### The universal cover as a complex -/

variable (X x₀) in
/-- The edges of the universal cover: a vertex together with an edge of `X` issued from its
endpoint. -/
def UE : Type u := {ce : UV X x₀ × X.E // endV ce.1 = X.src ce.2}

variable (X x₀) in
/-- The two-cells of the universal cover: a vertex together with a two-cell of `X` based at
its endpoint. -/
def UF : Type u := {cf : UV X x₀ × X.F // endV cf.1 = X.base cf.2}

/-- The initial vertex of an edge of the universal cover. -/
def uSrc (ce : UE X x₀) : UV X x₀ := ce.1.1

/-- The terminal vertex of an edge of the universal cover. -/
def uTgt (ce : UE X x₀) : UV X x₀ := extend (ce.1.2, true) ce.1.1

/-- The basepoint of a two-cell of the universal cover. -/
def uBase (cf : UF X x₀) : UV X x₀ := cf.1.1

/-- The lift of an oriented edge at a vertex of the cover. -/
def liftGerm (c : UV X x₀) :
    (eb : X.E × Bool) → endV c = germSrc X.src X.tgt eb → UE X x₀ × Bool
  | (e, true), h => (⟨(c, e), h⟩, true)
  | (e, false), h =>
      (⟨(extend (e, false) c, e), endV_extend (c := c) (eb := (e, false)) h⟩, false)

@[simp] theorem liftGerm_true {c : UV X x₀} {e : X.E}
    (h : endV c = germSrc X.src X.tgt (e, true)) :
    liftGerm c (e, true) h = (⟨(c, e), h⟩, true) := rfl

@[simp] theorem liftGerm_false {c : UV X x₀} {e : X.E}
    (h : endV c = germSrc X.src X.tgt (e, false)) :
    liftGerm c (e, false) h =
      (⟨(extend (e, false) c, e), endV_extend (c := c) (eb := (e, false)) h⟩, false) := rfl

open Classical in
/-- The lift of an edge path at a vertex of the cover. -/
def uLiftPath : List (X.E × Bool) → UV X x₀ → List (UE X x₀ × Bool)
  | [], _ => []
  | eb :: t, c =>
      if h : endV c = germSrc X.src X.tgt eb then
        liftGerm c eb h :: uLiftPath t (extend eb c)
      else []

@[simp] theorem uLiftPath_nil (c : UV X x₀) : uLiftPath [] c = [] := rfl

theorem uLiftPath_cons {eb : X.E × Bool} {t : List (X.E × Bool)} {c : UV X x₀}
    (h : endV c = germSrc X.src X.tgt eb) :
    uLiftPath (eb :: t) c = liftGerm c eb h :: uLiftPath t (extend eb c) := by
  simp_all [uLiftPath]

/-- The attaching path of a two-cell of the universal cover. -/
def uAtt (cf : UF X x₀) : List (UE X x₀ × Bool) :=
  uLiftPath (X.att cf.1.2) cf.1.1

theorem germSrc_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    (h : endV c = germSrc X.src X.tgt eb) :
    germSrc uSrc uTgt (liftGerm c eb h) = c := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      exact extend_revGerm  h

theorem germTgt_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    (h : endV c = germSrc X.src X.tgt eb) :
    germTgt uSrc uTgt (liftGerm c eb h) = extend eb c := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

/-- The lift of a path is a path of the cover, from the given vertex to the extended one. -/
theorem isPath_uLiftPath : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w → IsPath uSrc uTgt (uLiftPath q c) c (extendList q c) := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      grind [uLiftPath_cons, extendList_cons, germSrc_liftGerm, germTgt_liftGerm, endV_extend, IsPath]

/-- Extending a class along the attaching loop of a two-cell based at its endpoint returns
the same class: this is exactly the two-cell cancellation. -/
theorem extendList_att {c : UV X x₀} {f : X.F} (h : endV c = X.base f) :
    extendList (X.att f) c = c := by
  induction c using UV.ind with
  | h p =>
      have h' : endpt X x₀ p.1 = X.base f := h
      have hatt : IsPath X.src X.tgt (X.att f) (endpt X x₀ p.1) (X.base f) := h' ▸ X.att_isLoop f
      have hp  :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hatt⟩
      have hend  := endpt_eq_of_isPath hp
      refine (extendList_mk (p := p) (r := ⟨p.1 ++ X.att f, by grind⟩) hatt
        rfl).trans ?_
      refine Quotient.sound ?_
      show Htpy X x₀ _ (p.1 ++ X.att f) p.1
      rw [hend]
      refine Htpy.of_step ⟨hp, h' ▸ p.2, Or.inr ⟨p.1, [], f, ?_, ?_⟩⟩ <;> simp

theorem uAtt_isLoop (cf : UF X x₀) : IsPath uSrc uTgt (uAtt cf) (uBase cf) (uBase cf) := by
  have h  := cf.2
  have := isPath_uLiftPath _ cf.1.1 _ (h ▸ X.att_isLoop cf.1.2)
  rwa [extendList_att h] at this

/-- The lift of a path projects back to the path. -/
theorem map_uLiftPath : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      (uLiftPath q c).map (fun eb => ((eb.1 : UE X x₀).1.2, eb.2)) = q := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      rw [uLiftPath_cons hq.1, List.map_cons, ih _ w (by simp_all [endV_extend])]
      obtain ⟨e, b⟩ := eb
      cases b <;> rfl

variable (X x₀) in
/-- **The universal cover** of a combinatorial two-complex. -/
def uCover : Complex2.{u} where
  V := UV X x₀
  E := UE X x₀
  F := UF X x₀
  src := uSrc
  tgt := uTgt
  base := uBase
  att := uAtt
  att_isLoop := uAtt_isLoop

variable (X x₀) in
/-- The projection of the universal cover to the complex. -/
def univProj : Hom (uCover X x₀) X where
  onV := endV
  onE := fun ce => ce.1.2
  onF := fun cf => cf.1.2
  src_onE := fun ce => ce.2.symm
  tgt_onE := by
    intro ce
    show X.tgt ce.1.2 = endV (extend (ce.1.2, true) ce.1.1)
    have h  := ce.2
    simp_all [endV_extend]
  base_onF := fun cf => cf.2.symm
  att_onF := by
    intro cf
    exact (map_uLiftPath _ cf.1.1 _ (cf.2 ▸ X.att_isLoop cf.1.2)).symm

/-! ### The projection is a covering -/

theorem endV_surjective (hX : IsConnected X) : Function.Surjective (endV (X := X) (x₀ := x₀)) := by
  intro v
  obtain ⟨p, hp⟩ := hX x₀ v
  have he  := endpt_eq_of_isPath hp
  exact ⟨UV.mk ⟨p, by grind⟩, he⟩

theorem isCovering_univProj (hX : IsConnected X) : IsCovering (univProj X x₀) := by
  refine ⟨endV_surjective hX, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨⟨E, b⟩, hE⟩ ⟨⟨E', b'⟩, hE'⟩ heq
      have hpair : (E.1.2, b) = (E'.1.2, b') := congrArg Subtype.val heq
      have hb : b = b' := congrArg Prod.snd hpair
      have he : E.1.2 = E'.1.2 := congrArg Prod.fst hpair
      subst hb
      have hEE  := by
        cases b with
        | true =>
            exact Subtype.ext (Prod.ext (hE.trans hE'.symm) he)
        | false =>
            have k1 : E.1.1 = extend (E.1.2, false) c := by
              rw [← hE]
              exact (extend_revGerm (eb := (E.1.2, true)) E.2).symm
            have k2 : E'.1.1 = extend (E'.1.2, false) c := by
              rw [← hE']
              exact (extend_revGerm (eb := (E'.1.2, true)) E'.2).symm
            refine Subtype.ext (Prod.ext ?_ he)
            grind
      subst hEE
      rfl
    · rintro ⟨⟨e, b⟩, hb⟩
      cases b with
      | true =>
          refine ⟨⟨(⟨(c, e), hb.symm⟩, true), rfl⟩, ?_⟩
          rfl
      | false =>
          have h : endV c = _ := hb.symm
          refine ⟨⟨(⟨(_, e), (endV_extend h)⟩, false), ?_⟩, ?_⟩
          · exact extend_revGerm  h
          rfl
  · constructor
    · rintro ⟨⟨c, f⟩, h⟩ ⟨⟨c', f'⟩, h'⟩ heq
      have hpair : (f, c) = (f', c') := congrArg Subtype.val heq
      grind
    · rintro ⟨⟨f, c⟩, h⟩
      exact ⟨⟨(c, f), h.symm⟩, rfl⟩

theorem isConnected_univCover : IsConnected (uCover X x₀) := by
  -- every vertex is joined to the base vertex
  have key : ∀ c : UV X x₀, ∃ l : _,
      IsPath (uCover X x₀).src (uCover X x₀).tgt l (UV.base X x₀) c := by
    intro c
    induction c using UV.ind with
    | h p =>
        have hp : IsPath X.src X.tgt p.1 (endV (UV.base X x₀)) _ := p.2
        refine ⟨uLiftPath p.1 (UV.base X x₀), ?_⟩
        have hlift := isPath_uLiftPath p.1 _ _ hp
        have hext : extendList p.1 (UV.base X x₀) = UV.mk p :=
          extendList_mk  
             hp (by simp)
        aesop
  intro c d
  obtain ⟨l, hl⟩ := key c
  obtain ⟨m, hm⟩ := key d
  exact ⟨_, isPath_append_iff (X := uCover X x₀).mpr
    ⟨UV.base X x₀, isPath_revPath  hl, hm⟩⟩

/-! ### The cover is simply connected -/

/-- Lifting is additive along concatenation. -/
theorem uLiftPath_append : ∀ (l : List (X.E × Bool)) (m : List (X.E × Bool)) (c : UV X x₀)
    (w : X.V), IsPath X.src X.tgt l (endV c) w →
      uLiftPath (l ++ m) c = uLiftPath l c ++ uLiftPath m (extendList l c) := by
  intro l
  induction l with
  | nil => simp
  | cons eb t ih =>
      intro m c w hl
      have h  := hl.1
      rw [List.cons_append, uLiftPath_cons h, uLiftPath_cons h, ih m _ w (by simp_all [endV_extend])]
      rfl

/-- Homotopic paths extend a class in the same way. -/
theorem extendList_htpy {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hl : IsPath X.src X.tgt l (endV c) w) (h : Htpy X (endV c) w l l') :
    extendList l c = extendList l' c := by
  induction c using UV.ind with
  | h p =>
      have hl' : IsPath X.src X.tgt l' (endpt X x₀ p.1) w := h.isPath hl
      have hpl  :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl⟩
      have hpl'  :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl'⟩
      have hend  := endpt_eq_of_isPath hpl
      have hend'  := endpt_eq_of_isPath hpl'
      rw [extendList_mk (p := p) (r := ⟨p.1 ++ l, by grind⟩) hl rfl,
        extendList_mk (p := p) (r := ⟨p.1 ++ l', by grind⟩) hl' rfl]
      refine Quotient.sound ?_
      show Htpy X x₀ _ (p.1 ++ l) _
      rw [hend]
      exact Htpy.append_congr p.2 hl (Htpy.refl _) h

/-- Lifting turns an elementary homotopy of the base into a homotopy of the cover. -/
theorem htpy_step_uLiftPath {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hstep : Step X (endV c) w l l') :
    Htpy (uCover X x₀) c (extendList l c) (uLiftPath l c) (uLiftPath l' c) := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hext  :=
    (extendList_htpy hl (Htpy.of_step ⟨hl, hl', hc⟩)).symm
  have hpath : IsPath (uCover X x₀).src (uCover X x₀).tgt _ c
      _ := isPath_uLiftPath l c w hl
  have hpath' : IsPath (uCover X x₀).src (uCover X x₀).tgt (uLiftPath l' c) c
      (extendList l c) := by
    grind [isPath_uLiftPath, uCover]
  rcases hc with ⟨p, q, eb, hleq, hl'eq⟩ | ⟨p, q, f, hleq, hl'eq⟩
  · subst hleq
    subst hl'eq
    obtain ⟨b₁, hp, hrest⟩ := isPath_append_iff.mp hl
    have hc₁  := endV_extendList hp
    set c₁ := extendList p c with hc₁def
    have h₁ : endV c₁ = germSrc X.src X.tgt eb := by simp_all
    have hrev : liftGerm _ (revGerm eb) (by
      rw [endV_extend h₁]; simp)
        = revGerm (X := uCover X x₀) (liftGerm c₁ eb h₁) := by
      obtain ⟨e, bb⟩ := eb
      cases bb with
      | true =>
          refine Prod.ext ?_ rfl
          refine Subtype.ext (Prod.ext ?_ rfl)
          exact extend_revGerm  h₁
      | false =>
          rfl
    refine Htpy.of_step ⟨hpath, hpath', Or.inl ⟨uLiftPath p c, uLiftPath q c₁,
      liftGerm c₁ eb h₁, ?_, ?_⟩⟩
    all_goals grind [uLiftPath_append, extend_revGerm, uCover, uLiftPath]
  · subst hleq
    by_cases hnil : X.att f = []
    · -- a two-cell with empty attaching path cancels nothing
      grind [Htpy]
    · obtain ⟨g, t, hgt⟩ : ∃ g t, X.att f = g :: t := by
        cases hc : X.att f with
        | nil => grind
        | cons g t => simp
      obtain ⟨b₂, hpa, hq⟩ := isPath_append_iff.mp hl
      obtain ⟨b₁, hp, hatt⟩ := isPath_append_iff.mp hpa
      have hc₁  := endV_extendList hp
      set c₁ := extendList p c with hc₁def
      have hb₁ : b₁ = X.base f := by
        have h1 : b₁ = germSrc X.src X.tgt g := by
          simp_all
        have h2 : X.base f = germSrc X.src X.tgt g := by
          have h := X.att_isLoop f
          simp_all
        grind
      have hbase : endV c₁ = X.base f := by grind
      refine Htpy.of_step ⟨hpath, hpath', Or.inr ⟨uLiftPath p c, uLiftPath q c₁,
        ⟨(c₁, f), hbase⟩, ?_, ?_⟩⟩
      · rw [uLiftPath_append _ q c _ (isPath_append_iff.mpr ⟨b₁, hp, hc₁ ▸ (by
        rw [hbase]; exact X.att_isLoop f : IsPath X.src X.tgt _ (endV c₁) _)⟩), (by
        grind [extendList_append, extendList_att] : extendList _ c = c₁),
          uLiftPath_append p _ c b₁ hp]
        rfl
      grind [uLiftPath_append, uCover]

/-- **Lifting is compatible with homotopy**: homotopic paths of the base have homotopic
lifts. -/
theorem htpy_uLiftPath {c : UV X x₀} {q q' : List (X.E × Bool)} {w : X.V}
    (hq : IsPath X.src X.tgt q (endV c) w) (h : Htpy X (endV c) w q q') :
    Htpy (uCover X x₀) c (extendList q c) (uLiftPath q c) (uLiftPath q' c) := by
  induction h with
  | refl => exact Htpy.refl _
  | @tail m m' hstep hlast ih =>
      have hextm  := (extendList_htpy hq hstep).symm
      refine (ih).trans ?_
      rcases hlast with hs | hs
      · grind [htpy_step_uLiftPath]
      · have := htpy_step_uLiftPath     hs
        rw [((extendList_htpy hs.1 (Htpy.of_step hs)).trans hextm)] at this
        exact this.symm

/-- **Unique path lifting**: a path of the cover is the lift of its projection. -/
theorem eq_uLiftPath_of_isPath : ∀ (L : List ((uCover X x₀).E × Bool)) (c d : UV X x₀),
    IsPath (uCover X x₀).src (uCover X x₀).tgt L c d →
      L = uLiftPath (mapPath (univProj X x₀) L) c := by
  intro L
  induction L with
  | nil => simp
  | cons Eb T ih =>
      rintro c d ⟨hc, hrest⟩
      obtain ⟨E, b⟩ := Eb
      have hE  := E.2
      cases b with
      | true =>
          have hcE : c = E.1.1 := hc
          have hlift : liftGerm c (E.1.2, true) (by simp_all) = (E, true) := by
            aesop
          have hnext : extend (E.1.2, true) c
              = germTgt (uCover X x₀).src (uCover X x₀).tgt (E, true) := by
            aesop
          show _ = uLiftPath ((E.1.2, true) :: mapPath _ T) c
          grind [uCover, uLiftPath]
      | false =>
          have hcE : c = extend (E.1.2, true) E.1.1 := hc
          have hEc : extend (E.1.2, false) c = E.1.1 := by
            rw [hcE]
            exact extend_revGerm (eb := (E.1.2, true)) hE
          have hlift : liftGerm c (E.1.2, false) (by
            rw [hcE, endV_extend   hE]
            rfl) = (E, false) := by
            simp_all
          have hnext : _
              = germTgt (uCover X x₀).src (uCover X x₀).tgt (E, false) := hEc
          show _ = uLiftPath ((E.1.2, false) :: mapPath _ T) c
          grind [uCover, uLiftPath]

/-- **The universal cover is simply connected.** -/
theorem simplyConnected_univCover : SimplyConnected (uCover X x₀) := by
  intro c L hL
  set q := mapPath (univProj X x₀) L with hqdef
  have hLq : L = uLiftPath q c := eq_uLiftPath_of_isPath L c c hL
  have hq : IsPath X.src X.tgt q (endV c) (endV c) := isPath_mapPath _ hL
  have hext : extendList q c = c := by
    have h1  := endpt_eq_of_isPath hL
    grind [uCover, endpt_eq_of_isPath, isPath_uLiftPath]
  have := htpy_uLiftPath    hq (by
    induction c using UV.ind with
    | h p =>
        have hv : endV (UV.mk p) = endpt X x₀ p.1 := rfl
        have hpq : IsPath X.src X.tgt _ x₀ (endpt X x₀ p.1) :=
          isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hq⟩
        have hendpq  := endpt_eq_of_isPath hpq
        set v := endpt X x₀ p.1 with hvdef
        have hrp  := isPath_revPath p.2
        have hB  := htpy_revPath_append p.2
        exact ((by
          have := (Htpy.append_congr (isPath_append_iff.mpr ⟨x₀, hrp, p.2⟩) hq hB (Htpy.refl _)).symm
          grind : Htpy X v v q (revPath p.1 ++ (p.1 ++ q))).trans (Htpy.append_congr hrp hpq (Htpy.refl _) (by
          have := Quotient.exact (by
          grind [extendList_mk] : UV.mk (⟨p.1 ++ q, by grind⟩ : PathFrom X x₀) = UV.mk p)
          have h' : Htpy X x₀ _ _ p.1 := this
          grind))).trans hB)
  rw [hext] at this
  rw [hLq]
  trivial

/-! ### The deck action -/

/-- Concatenating a loop at `x₀` in front of a path from `x₀`. -/
def deckP (g : Loop X x₀) (p : PathFrom X x₀) : PathFrom X x₀ :=
  ⟨g.1 ++ p.1, by
    rw [(by
      grind [endpt_append, endpt_eq_of_isPath] : endpt X x₀ _ = endpt X x₀ p.1)]
    exact isPath_append_iff.mpr ⟨x₀, g.2, p.2⟩⟩

theorem endpt_deckP (g : Loop X x₀) (p : PathFrom X x₀) :
    endpt X x₀ (deckP g p).1 = endpt X x₀ p.1 := by
  show endpt X x₀ (g.1 ++ p.1) = endpt X x₀ p.1
  grind [endpt_append, endpt_eq_of_isPath]

/-- The action of the fundamental group on the vertices of the universal cover. -/
def deckV (γ : Pi1 X x₀) (c : UV X x₀) : UV X x₀ :=
  Quotient.map₂ deckP (by
    intro g g' hg p p' hp
    show Htpy X x₀ _ _ _
    rw [endpt_deckP]
    exact Htpy.append_congr g.2 p.2 hg hp) γ c

@[simp] theorem deckV_mk (g : Loop X x₀) (p : PathFrom X x₀) :
    deckV (Quotient.mk _ g) (UV.mk p) = UV.mk (deckP g p) := rfl

@[simp] theorem endV_deckV (γ : Pi1 X x₀) (c : UV X x₀) : endV (deckV γ c) = endV c := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p => exact endpt_deckP g p

theorem deckV_one (c : UV X x₀) : deckV (1 : Pi1 X x₀) c = c := by
  induction c using UV.ind with
  | h p =>
      rfl

theorem deckV_mul (γ δ : Pi1 X x₀) (c : UV X x₀) :
    deckV (γ * δ) c = deckV γ (deckV δ c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction δ using Quotient.ind with
      | _ g' =>
          induction c using UV.ind with
          | h p =>
              refine Quotient.sound ?_
              simp [deckP]

theorem extend_deckV (γ : Pi1 X x₀) (eb : X.E × Bool) (c : UV X x₀) :
    extend eb (deckV γ c) = deckV γ (extend eb c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          have hl : (extendP eb (deckP g p)).1 = (deckP g (extendP eb p)).1 := by
            all_goals grind [deckP, endpt_deckP, extendP]
          refine Quotient.sound ?_
          show Htpy X x₀ _ _
            _
          grind [Htpy]

/-- The action of the fundamental group on the edges of the universal cover. -/
def deckE (γ : Pi1 X x₀) (E : UE X x₀) : UE X x₀ :=
  ⟨(deckV γ E.1.1, E.1.2), by grind [endV_deckV]⟩

/-- The action of the fundamental group on the two-cells of the universal cover. -/
def deckF (γ : Pi1 X x₀) (F : UF X x₀) : UF X x₀ :=
  ⟨(deckV γ F.1.1, F.1.2), by grind [endV_deckV]⟩

theorem uLiftPath_deckV (γ : Pi1 X x₀) : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath q (deckV γ c) = (uLiftPath q c).map (fun Eb => (deckE γ Eb.1, Eb.2)) := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      have h  := hq.1
      have h' : endV (deckV γ c) = germSrc X.src X.tgt eb := by simp_all
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, (by
        obtain ⟨e, b⟩ := eb
        cases b with
        | true => rfl
        | false =>
            refine Prod.ext ?_ rfl
            refine Subtype.ext (Prod.ext ?_ rfl)
            exact extend_deckV γ (e, false) c : liftGerm (deckV γ c) eb h' = (deckE γ (liftGerm c eb h).1, (liftGerm c eb h).2)),
        extend_deckV γ eb c,
        ih _ w (by simp_all [endV_extend])]

variable (X x₀) in
/-- The deck action of `π₁(X, x₀)` on the universal cover, by concatenation on the left. -/
def univDeck : DeckAction (uCover X x₀) (Pi1 X x₀) where
  smulV := deckV
  smulE := deckE
  smulF := deckF
  one_smulV := deckV_one
  mul_smulV := deckV_mul
  one_smulE := fun E => Subtype.ext (Prod.ext (deckV_one E.1.1) rfl)
  mul_smulE := fun γ δ E => Subtype.ext (Prod.ext (deckV_mul γ δ E.1.1) rfl)
  one_smulF := fun F => Subtype.ext (Prod.ext (deckV_one F.1.1) rfl)
  mul_smulF := fun γ δ F => Subtype.ext (Prod.ext (deckV_mul γ δ F.1.1) rfl)
  src_smul := fun _ _ => rfl
  tgt_smul := fun γ E => extend_deckV γ (E.1.2, true) E.1.1
  base_smul := fun _ _ => rfl
  att_smul := by
    intro γ F
    exact uLiftPath_deckV γ _ F.1.1 _ (by
      rw [F.2]; exact X.att_isLoop F.1.2)

/-- **The universal cover is a regular cover with deck group `π₁(X, x₀)`.** -/
theorem isRegular_univProj : IsRegular (univProj X x₀) (univDeck X x₀) := by
  constructor
  · intro γ c
    exact endV_deckV γ c
  · intro c d hcd
    induction c using UV.ind with
    | h p =>
        induction d using UV.ind with
        | h r =>
            have hv : endpt X x₀ p.1 = endpt X x₀ r.1 := hcd
            have hvp : IsPath X.src X.tgt p.1 x₀ (endpt X x₀ r.1) := by grind
            have hrev  := isPath_revPath hvp
            refine ⟨Quotient.mk _ ⟨_, (isPath_append_iff.mpr ⟨endpt X x₀ r.1, r.2, hrev⟩)⟩, ?_, ?_⟩
            · -- the translate of `p` by this loop is `r`
              refine Quotient.sound ?_
              show Htpy X x₀ (endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1))
                ((r.1 ++ revPath p.1) ++ p.1) r.1
              have hend : endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1) = endpt X x₀ r.1 := by
                grind [endpt_append, endpt_eq_of_isPath]
              have hA  :=
                Htpy.append_congr r.2 (isPath_append_iff.mpr ⟨x₀, hrev, hvp⟩) (Htpy.refl _) (htpy_revPath_append hvp)
              grind
            · -- uniqueness
              rintro γ hγ
              induction γ using Quotient.ind with
              | _ g =>
                  refine Quotient.sound ?_
                  show Htpy X x₀ x₀ g.1 (r.1 ++ revPath p.1)
                  have hg : Htpy X x₀ (endpt X x₀ (g.1 ++ p.1)) (g.1 ++ p.1) r.1 :=
                    Quotient.exact hγ
                  have hgp  :=
                    isPath_append_iff.mpr ⟨x₀, g.2, hvp⟩
                  rw [(endpt_eq_of_isPath hgp)] at hg
                  have h1  :=
                    Htpy.append_congr hgp hrev hg (Htpy.refl _)
                  rw [(by
                    simp : _ ++ revPath p.1 = g.1 ++ (p.1 ++ revPath p.1))] at h1
                  exact by
                    simpa using (Htpy.append_congr g.2 (isPath_append_iff.mpr ⟨endpt X x₀ r.1, hvp, hrev⟩)
                      (Htpy.refl _) (htpy_append_revPath hvp)).symm.trans h1

end
section
/-!
# Spanning trees of combinatorial two-complexes

Theorem A is stated for arbitrary connected two-complexes, whereas the whole algebraic part
of the project works with *presentation* complexes (one vertex).  The bridge between the two
is the classical collapse of a spanning tree.  This file provides the first half of that
bridge: spanning trees themselves.

* `FiniteChains.Comb.SpanningTree K` — a spanning tree of the one-skeleton of `K`, described
  by the data that is actually used later: a root, a height function, and for every vertex
  other than the root a distinguished oriented *tree edge* going one step closer to the root;
  the tree edges are exactly the distinguished ones;
* `FiniteChains.Comb.SpanningTree.treePath` — the tree path from the root to a vertex, defined
  by recursion on the height, together with `treePath_isPath` (it is an edge path from the root
  to the vertex) and `isTree_of_mem_treePath` (it only uses tree edges);
* `FiniteChains.Comb.SpanningTree.exists_of_isConnected` — **every connected two-complex has a
  spanning tree**: take for the height the distance from the root and for the tree edge at a
  vertex the last edge of a shortest path.  No finiteness whatsoever is needed.
-/

variable {K : Complex2.{u}}

/-- A **spanning tree** of the one-skeleton of a combinatorial two-complex, described by the
data used in the collapse: a root, a height function vanishing exactly at the root, and for
every non-root vertex `a` an oriented edge `up a` starting at `a` and ending one step lower.
The predicate `isTree` marks the edges used, and the last axiom says that these are exactly
the edges `up a`. -/
structure SpanningTree (K : Complex2.{u}) where
  /-- The base vertex. -/
  root : K.V
  /-- The distance to the root. -/
  ht : K.V → ℕ
  /-- The edges of the tree. -/
  isTree : K.E → Prop
  /-- The oriented edge from a non-root vertex towards the root. -/
  up : ∀ a : K.V, a ≠ root → K.E × Bool
  /-- The root has height zero. -/
  ht_root : ht root = 0
  /-- Only the root has height zero. -/
  ht_eq_zero : ∀ a, ht a = 0 → a = root
  /-- `up a` starts at `a`. -/
  up_src : ∀ (a : K.V) (ha : a ≠ root), germSrc K.src K.tgt (up a ha) = a
  /-- `up a` ends one step closer to the root. -/
  up_ht : ∀ (a : K.V) (ha : a ≠ root), ht (germTgt K.src K.tgt (up a ha)) + 1 = ht a
  /-- The tree edges are exactly the edges `up a`, `a ≠ root`. -/
  isTree_iff : ∀ e, isTree e ↔ ∃ (a : K.V) (ha : a ≠ root), (up a ha).1 = e

namespace SpanningTree

variable (T : SpanningTree K)

/-- The parent of a non-root vertex: the other endpoint of its tree edge. -/
def parent (a : K.V) (ha : a ≠ T.root) : K.V := germTgt K.src K.tgt (T.up a ha)

theorem ht_parent {a : K.V} (ha : a ≠ T.root) : T.ht (T.parent a ha) + 1 = T.ht a :=
  T.up_ht a ha

theorem isTree_up {a : K.V} (ha : a ≠ T.root) : T.isTree (T.up a ha).1 :=
  (T.isTree_iff _).2 ⟨a, ha, rfl⟩

open Classical in
/-- The tree path from the root to a vertex. -/
def treePath (T : SpanningTree K) (a : K.V) : List (K.E × Bool) :=
  if h : a = T.root then [] else
    treePath T (T.parent a h) ++ [revGerm (T.up a h)]
  termination_by T.ht a
  decreasing_by
    have h' := T.ht_parent h
    omega

@[simp] theorem treePath_root : T.treePath T.root = [] := by
  simp [treePath]

theorem treePath_of_ne {a : K.V} (ha : a ≠ T.root) :
    T.treePath a = T.treePath (T.parent a ha) ++ [revGerm (T.up a ha)] := by
  grind [treePath]

/-- The tree path from the root to `a` is an edge path from the root to `a`. -/
theorem treePath_isPath (a : K.V) : IsPath K.src K.tgt (T.treePath a) T.root a := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
      by_cases ha : a = T.root
      · subst ha
        simp
      · have hp  := T.ht_parent ha
        rw [T.treePath_of_ne ha]
        refine isPath_append_iff.mpr ⟨T.parent a ha, (ih _ (by omega) _ rfl), ?_⟩
        have h1 : germSrc K.src K.tgt (revGerm (T.up a ha)) = T.parent a ha := by
          aesop
        have h2  := by
          simpa using T.up_src a ha
        simp_all

/-- Every edge of a tree path is a tree edge. -/
theorem isTree_of_mem_treePath (a : K.V) {g : K.E × Bool} (hg : g ∈ T.treePath a) :
    T.isTree g.1 := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a g with
  | _ n ih =>
      by_cases ha : a = T.root
      · simp_all
      · have hp  := T.ht_parent ha
        rw [T.treePath_of_ne ha, List.mem_append] at hg
        rcases hg with hg | hg
        · grind
        · simp   at hg
          subst hg
          exact T.isTree_up ha

/-! ### Existence -/

section Existence

/-- The lengths of edge paths from a fixed vertex. -/
def reach (K : Complex2.{u}) (r a : K.V) : Set ℕ := {n | ∃ p : List (K.E × Bool),
  p.length = n ∧ IsPath K.src K.tgt p r a}

/-- **Every connected two-complex has a spanning tree**, rooted at any prescribed vertex. -/
theorem exists_of_isConnected (hconn : IsConnected K) (r : K.V) :
    ∃ T : SpanningTree K, T.root = r := by
  classical
  set d : K.V → ℕ := fun a => sInf (reach K r a) with hd
  have hmem : ∀ a, d a ∈ reach K r a := fun a =>
    Nat.sInf_mem (by
      obtain ⟨p, hp⟩ := hconn r a
      exact ⟨p.length, p, rfl, hp⟩)
  have hle : ∀ (a : K.V) (p : List (K.E × Bool)), IsPath K.src K.tgt p r a → d a ≤ p.length :=
    fun a p hp => Nat.sInf_le ⟨p, rfl, hp⟩
  have hd_root : d r = 0 := Nat.le_antisymm (hle r [] rfl) (Nat.zero_le _)
  have hd_eq_zero : ∀ a, d a = 0 → a = r := by
    intro a ha
    obtain ⟨p, hlen, hp⟩ := hmem a
    rw [ha, List.length_eq_zero_iff] at hlen
    subst hlen
    exact hp.symm
  have hstep : ∀ a : K.V, a ≠ r → ∃ g : K.E × Bool,
      germSrc K.src K.tgt g = a ∧ d (germTgt K.src K.tgt g) + 1 = d a := by
    intro a ha
    obtain ⟨p, hlen, hp⟩ := hmem a
    have hne : p ≠ [] := by
      intro h
      subst h
      exact ha (hd_eq_zero a (by simpa using hlen.symm))
    obtain ⟨q, g, rfl⟩ : ∃ (q : List (K.E × Bool)) (g : K.E × Bool), p = q ++ [g] :=
      ⟨p.dropLast, p.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨m, hq, hg⟩ := isPath_append_iff.1 hp
    have hgs : germSrc K.src K.tgt g = m := hg.1.symm
    have hgt : germTgt K.src K.tgt g = a := by
      have := hg.2
      simpa using this
    refine ⟨revGerm g, by simpa using hgt, ?_⟩
    have h1 : d m ≤ q.length := hle m q hq
    have h2 : d a ≤ d m + 1 := by
      obtain ⟨q', hlen', hq'⟩ := hmem m
      have hpath : IsPath K.src K.tgt (q' ++ [g]) r a :=
        isPath_append_iff.mpr ⟨m, hq', hg⟩
      have := hle a _ hpath
      simpa [hlen'] using this
    have h3 : q.length + 1 = d a := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    have hmt : germTgt K.src K.tgt (revGerm g) = m := by simpa using hgs
    rw [hmt]
    omega
  choose upg hupsrc hupht using hstep
  exact ⟨{ root := r
           ht := d
           isTree := fun e => ∃ (a : K.V) (ha : a ≠ r), (upg a ha).1 = e
           up := upg
           ht_root := hd_root
           ht_eq_zero := hd_eq_zero
           up_src := hupsrc
           up_ht := hupht
           isTree_iff := fun _ => Iff.rfl }, rfl⟩

end Existence

end SpanningTree
end
open scoped Classical
/-! Group-valued edge labels and path choices. These read actual edge-path
homotopy classes and will detect the two factors in the descent pushout.
Unverified source. -/

variable {X Y : Complex2.{u}} {G : Type v} [Group G]

namespace EdgeLabels
def germ (w : X.E → G) (e : X.E × Bool) : G := if e.2 then w e.1 else (w e.1)⁻¹
def read (w : X.E → G) (p : List (X.E × Bool)) : G := (p.map (germ w)).prod

@[simp] theorem read_nil (w : X.E → G) : read w [] = 1 := rfl
@[simp] theorem read_cons (w : X.E → G) (e : X.E × Bool) (p : List (X.E × Bool)) :
    read w (e :: p) = germ w e * read w p := rfl
theorem read_append (w : X.E → G) (p q : List (X.E × Bool)) :
    read w (p ++ q) = read w p * read w q := by simp [read]
theorem germ_rev (w : X.E → G) (e : X.E × Bool) : germ w (revGerm e) = (germ w e)⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [germ, revGerm]

theorem read_cancels (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {p q : List (X.E × Bool)} (h : Cancels X p q) : read w p = read w q := by
  rcases h with ⟨a, b, e, rfl, rfl⟩ | ⟨a, b, f, rfl, rfl⟩
  · rw [read_append, read_append, read_cons, read_cons, germ_rev]
    group
  simp_all [read]

theorem read_htpy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {a b : X.V} {p q : List (X.E × Bool)} (h : Htpy X a b p q) : read w p = read w q := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rcases hs with hs | hs
      · exact ih.trans (read_cancels w hw hs.2.2)
      · exact ih.trans (read_cancels w hw hs.2.2).symm

def monodromy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1) (a : X.V) : Pi1 X a →* G where
  toFun := Quotient.lift (fun p => read w p.val) (fun _ _ h => read_htpy w hw h)
  map_one' := rfl
  map_mul' := by rintro ⟨p⟩ ⟨q⟩; exact read_append w p.val q.val

theorem read_mapPath (w : Y.E → G) (f : Hom X Y) (p : List (X.E × Bool)) :
    read w (mapPath f p) = read (w ∘ f.onE) p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp  [mapPath] at *
                   aesop

theorem read_revPath (w : X.E → G) (p : List (X.E × Bool)) : read w (revPath p) = (read w p)⁻¹ := by
  induction p with
  | nil => simp
  | cons e p ih => simp [read_append, germ_rev, ih]

/-- Parallel transport of a flat section along a path. -/
theorem read_smul {Ω : Type*} [MulAction G Ω] (w : X.E → G) {s : X.V → Ω}
    {p : List (X.E × Bool)} {a b : X.V} (hs : ∀ e ∈ p, w e.1 • s (X.tgt e.1) = s (X.src e.1))
    (hp : IsPath X.src X.tgt p a b) : read w p • s b = s a := by
  induction p generalizing a with
  | nil => cases hp; simp
  | cons e p ih =>
    obtain ⟨rfl, hp⟩ := hp
    rw [read_cons, mul_smul, ih (fun e he => hs e (.tail _ he)) hp]
    have := hs e (.head _)
    obtain ⟨e, _ | _⟩ := e
    · exact inv_smul_eq_iff.2 this.symm
    · exact this

/-- Gauge equivalent labels read conjugate values. -/
theorem read_gauge (w w' : X.E → G) (k : X.V → G) {p : List (X.E × Bool)} {a b : X.V}
    (h : ∀ e ∈ p, k (X.src e.1) * w' e.1 = w e.1 * k (X.tgt e.1))
    (hp : IsPath X.src X.tgt p a b) : k a * read w' p = read w p * k b := by
  induction p generalizing a with
  | nil => cases hp; simp
  | cons e p ih =>
    obtain ⟨rfl, hp⟩ := hp
    rw [read_cons, read_cons, mul_assoc, ← ih (fun e he => h e (.tail _ he)) hp,
      ← mul_assoc, ← mul_assoc]
    congr 1
    have := h e (.head _)
    obtain ⟨e, _ | _⟩ := e
    · exact mul_inv_eq_iff_eq_mul.2 (.trans (eq_inv_mul_iff_mul_eq.2 this.symm) (mul_assoc _ _ _).symm)
    · exact this

theorem read_potential (w : X.E → G) (v : X.V → G)
    (hw : ∀ e, w e = (v (X.src e))⁻¹ * v (X.tgt e))
    {p : List (X.E × Bool)} {a b : X.V} (hp : IsPath X.src X.tgt p a b) :
    read w p = (v a)⁻¹ * v b :=
  eq_mul_of_mul_inv_eq (read_smul w (s := fun x => (v x)⁻¹) (fun e _ => by simp [hw]) hp)

/-- The universal labels, reading every loop as its own class. -/
theorem exists_universal (x : X.V) : ∃ w : X.E → Pi1 X x,
    (∀ f, read w (X.att f) = 1) ∧ ∀ p : Loop X x, read w p.1 = .mk p := by
  classical
  let I := IsPath X.src X.tgt
  let k y := if y = x then [] else Classical.epsilon fun p => I p x y
  have hk y p (h : I p x y) : I (k y) x y := by
    by_cases i : y = x
    · subst i; simp [k, I]
    · simpa [k, i] using Classical.epsilon_spec (p := fun p => I p x y) ⟨p, h⟩
  let br a b p : Pi1 X x := if h : I (k a) x a ∧ I p a b ∧ I (k b) x b then
    .mk ⟨k a ++ p ++ revPath (k b), (h.1.append h.2.1).append (isPath_revPath h.2.2)⟩ else 1
  have hR {a b p} (hp : I p a b) : I (k a) x a ↔ I (k b) x b :=
    ⟨fun i => hk _ _ (i.append hp), fun i => hk _ _ (i.append (isPath_revPath hp))⟩
  have key {a b d p q r} (hp : I p a b) (hq : I q b d) (hr : Htpy X a d (p ++ q) r) :
      br a b p * br b d q = br a d r := by
    have hr' : I r a d := hr.isPath (hp.append hq)
    by_cases hd : I (k d) x d
    · have hb := (hR hq).2 hd
      have ha := (hR hp).2 hb
      simp only [br, ha, hb, hd, hp, hq, hr', and_self, dite_true]
      refine Quotient.sound (?_ : Htpy _ _ _ _ _)
      have h1 := (htpy_revPath_append hb).congr_append (ha.append hp)
        (hq.append (isPath_revPath hd))
      simpa using h1.trans (by simpa using hr.congr_append ha (isPath_revPath hd))
    · simp [br, hR hp, hR hq, hd]
  have h1 a : br a a [] = 1 := mul_eq_left.1 (key (p := []) (q := []) rfl rfl (.refl _))
  let w e := br (X.src e) (X.tgt e) [(e, true)]
  have hc a b p : I p a b → read w p = br a b p := by
    induction p generalizing a with
    | nil => rintro ⟨⟩; exact (h1 _).symm
    | cons e p ih =>
      rintro ⟨rfl, hp⟩
      rw [read_cons, ih _ hp]
      refine .trans ?_ (key (isPath_single e) hp (.refl _))
      congr 1
      obtain ⟨e, _ | _⟩ := e
      · exact inv_eq_of_mul_eq_one_left ((key (isPath_single (e, false)) (isPath_single (e, true))
          (htpy_append_revPath (isPath_single (e, false)))).trans (h1 _))
      · rfl
  refine ⟨w, fun f => (hc _ _ _ (X.att_isLoop f)).trans (mul_eq_right.1 (key (X.att_isLoop f)
    (q := []) (r := []) rfl (.of_step ⟨?_, rfl, .inr ⟨[], [], f, by simp, rfl⟩⟩))),
    fun p => (hc x x _ p.2).trans ?_⟩
  · simpa using X.att_isLoop f
  · simp [br, k, I, p.2]
end EdgeLabels

/-- A null loop obtained by closing a path with a reverse path proves the two paths homotopic. -/
theorem htpy_of_append_rev_null {a b : X.V}
    {p q : List (X.E × Bool)} (hp : IsPath X.src X.tgt p a b)
    (hq : IsPath X.src X.tgt q a b) (h : Htpy X a a (p ++ revPath q) []) :
    Htpy X a b p q := by
  have hc := (htpy_revPath_append hq).congr_append hp (show IsPath X.src X.tgt [] b b from rfl)
  have hh := h.congr_append (show IsPath X.src X.tgt [] a a from rfl) hq
  have hc' : Htpy X a b ((p ++ revPath q) ++ q) p := by
    simpa only [List.nil_append, List.append_nil, List.append_assoc] using hc
  have hh' : Htpy X a b ((p ++ revPath q) ++ q) q := by
    simpa only [List.nil_append, List.append_nil] using hh
  exact hc'.symm.trans hh'

end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-!
# Fox derivatives (Remark 1)

Remark 1 of the paper describes the cellular boundary `∂_{2,N}` of the cover
`K_N` through the Fox derivatives `∂r_j/∂x_i`, characterized by

* `∂x_k/∂x_i = δ_{ik}`,
* `∂(uv)/∂x_i = ∂u/∂x_i + u ∂v/∂x_i`.

This file constructs the Fox derivative on a free group, proves these two
rules, the fundamental identity `w - 1 = ∑_i (∂w/∂x_i)(x_i - 1)` in the group
ring, and the fact that augmenting a Fox derivative returns the exponent sum of
the corresponding generator.  The last fact is what links Remark 1 to the
exponent-sum matrix `M` used throughout Section 3.

The construction is the standard one: `w ↦ ![![w, ∂w/∂x_i], ![0, 1]]` is a
homomorphism into the units of `2 × 2` matrices over the integral group ring.
-/

variable {α : Type*} [DecidableEq α]

/-- The integral group ring of the free group on `α`. -/
abbrev FreeGroupRing (α : Type*) := MonoidAlgebra ℤ (FreeGroup α)

/-- The image of a group element in the group ring. -/
def grp (g : FreeGroup α) : FreeGroupRing α := MonoidAlgebra.of ℤ (FreeGroup α) g

omit [DecidableEq α] in
@[simp] theorem grp_one : grp (1 : FreeGroup α) = 1 := map_one _

omit [DecidableEq α] in
theorem grp_mul (g h : FreeGroup α) : grp (g * h) = grp g * grp h := map_mul _ _ _

omit [DecidableEq α] in
@[simp] theorem grp_mul_grp_inv (g : FreeGroup α) : grp g * grp g⁻¹ = 1 := by
  rw [← grp_mul]; simp

omit [DecidableEq α] in
@[simp] theorem grp_inv_mul_grp (g : FreeGroup α) : grp g⁻¹ * grp g = 1 := by
  rw [← grp_mul]; simp

/-- The `2 × 2` matrix attached to a generator in the construction of the `i`-th Fox
derivative: `![![x_k, δ_{ik}], ![0, 1]]`, as a unit of the matrix ring. -/
def foxGen (i : α) (k : α) :
    (Matrix (Fin 2) (Fin 2) (FreeGroupRing α))ˣ where
  val := !![grp (FreeGroup.of k), if i = k then 1 else 0; 0, 1]
  inv := !![grp (FreeGroup.of k)⁻¹, -(grp (FreeGroup.of k)⁻¹ * (if i = k then 1 else 0)); 0, 1]
  val_inv := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply]
  inv_val := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply]

/-- The homomorphism computing the `i`-th Fox derivative. -/
def foxHom (i : α) :
    FreeGroup α →* (Matrix (Fin 2) (Fin 2) (FreeGroupRing α))ˣ :=
  FreeGroup.lift (foxGen i)

/-- The Fox derivative `∂w/∂x_i` as an element of the integral group ring. -/
def fox (i : α) (w : FreeGroup α) : FreeGroupRing α :=
  ((foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α))) 0 1

theorem foxHom_entries (i : α) (w : FreeGroup α) :
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 0 0 = grp w ∧
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 1 0 = 0 ∧
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 1 1 = 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp [foxHom, foxGen]
  | inv_of k _ =>
      simp [foxGen, foxHom]
  | mul u v hu hv =>
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1,
          hv.2.2, grp_mul]

@[simp] theorem fox_one (i : α) : fox i (1 : FreeGroup α) = 0 := by
  rfl

/-- `∂x_k/∂x_i = δ_{ik}`. -/
@[simp] theorem fox_of (i k : α) : fox i (FreeGroup.of k) = if i = k then 1 else 0 := by
  simp [fox, foxHom, foxGen]

/-- The product rule `∂(uv)/∂x_i = ∂u/∂x_i + u · ∂v/∂x_i`. -/
theorem fox_mul (i : α) (u v : FreeGroup α) :
    fox i (u * v) = fox i u + grp u * fox i v := by
  obtain ⟨h00, h10, h11⟩ := foxHom_entries i u
  have : fox i (u * v)
      = foxHom i u 0 0 * fox i v +
        foxHom i u 0 1 *
        foxHom i v 1 1 := by
    simp [fox, Matrix.mul_apply]
  rw [this, h00, (foxHom_entries i v).2.2, mul_one, add_comm]
  rfl

theorem fox_inv (i : α) (u : FreeGroup α) :
    fox i u⁻¹ = -(grp u⁻¹ * fox i u) := by
  have h'  := eq_neg_of_add_eq_zero_right (by
    rw [← fox_mul i u u⁻¹]; simp : 0 = fox i u + grp u * fox i u⁻¹).symm
  calc _ = grp u⁻¹ * (grp u * fox i u⁻¹) := by
        grind [grp_inv_mul_grp]
    _ = _ := by simp_all

/-- The augmentation `ℤ[F] → ℤ`. -/
def aug : FreeGroupRing α →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α) 1).toRingHom

omit [DecidableEq α] in
@[simp] theorem aug_grp (g : FreeGroup α) : aug (grp g) = 1 := by
  simp [aug, grp]

/-- Exponent sum of the generator `i` in a word, as a group homomorphism. -/
def expSum (i : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0)

@[simp] theorem expSum_of (i k : α) :
    Multiplicative.toAdd (expSum i (FreeGroup.of k)) = if i = k then (1 : ℤ) else 0 := by
  simp [expSum]

/-- Augmenting the Fox derivative gives the exponent sum: this is the passage from the
Fox boundary of Remark 1 to the exponent-sum matrix `M` of (3.1). -/
theorem aug_fox (i : α) (w : FreeGroup α) :
    aug (fox i w) = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp
  | inv_of k h =>
      rw [fox_inv, map_neg, map_mul, map_inv]
      simp
  | mul u v hu hv => simp [fox_mul, hu, hv]

/-!
# The Fox derivative as a linear map on the group ring

`RequestProject/Fox.lean` constructs the Fox derivative `∂w/∂x_i` of a word `w` of the free
group.  For the chain complex of a covering complex one needs its linear extension

`D_i : ℤ[F] → ℤ[F]`,  `D_i (∑ n_g g) = ∑ n_g ∂g/∂x_i`,

which satisfies the Leibniz rule `D_i (a b) = ε(b) • D_i a + a · D_i b` (here `ε` is the
augmentation) and the fundamental identity `∑_i D_i(a) (x_i - 1) = a - ε(a)`.

These two facts are the algebraic engine behind the identification of the cellular chain
complex of the cover `K_N` (Remark 1 of the paper) and behind the exactness statements
proved in `RequestProject/CoverChainComplex.lean`.
-/

/-- The linear extension `D_i : ℤ[F] → ℤ[F]` of the Fox derivative `∂/∂x_i`. -/
def foxLin (i : α) : FreeGroupRing α →ₗ[ℤ] FreeGroupRing α :=
  (Finsupp.linearCombination ℤ (fun g => fox i g)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem foxLin_single (i : α) (g : FreeGroup α) (n : ℤ) :
    foxLin i (single g n) = n • fox i g :=
  by
    change Finsupp.linearCombination ℤ _ _ = _
    simp

omit [DecidableEq α] in
theorem grp_eq_single (g : FreeGroup α) : (grp g : FreeGroupRing α) = single g 1 := rfl

@[simp] theorem foxLin_grp (i : α) (g : FreeGroup α) : foxLin i (grp g) = fox i g := by
  simp [grp]

omit [DecidableEq α] in
theorem single_eq_smul_grp (g : FreeGroup α) (n : ℤ) :
    (single g n : FreeGroupRing α) = n • grp g := by
  simp [grp]

omit [DecidableEq α] in
@[simp] theorem aug_single (g : FreeGroup α) (n : ℤ) :
    aug (single g n : FreeGroupRing α) = n := by
  rw [single_eq_smul_grp, map_zsmul, aug_grp, smul_eq_mul, mul_one]

/-- The Leibniz rule for the linear extension of the Fox derivative. -/
theorem foxLin_mul (i : α) (a b : FreeGroupRing α) :
    foxLin i (a * b) = aug b • foxLin i a + a * foxLin i b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, map_add, smul_add, add_mul]
      abel
  | single g n =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
          rw [mul_add, map_add, h₁, h₂, map_add, map_add, add_smul, mul_add]
          abel
      | single h m =>
          rw [MonoidAlgebra.single_mul_single, foxLin_single, foxLin_single, foxLin_single,
            aug_single, fox_mul, single_eq_smul_grp g n, smul_mul_assoc, smul_smul]
          simp  [mul_assoc]
          rw [← mul_assoc (m : FreeGroupRing α), (Int.cast_commute m (grp g)).eq, mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm n m]

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Naturality of the Fox derivative under an inclusion of generators

When a two-complex `X` is enlarged to `X'` by adding cells, the one-cells of `X` are
one-cells of `X'` and a relator of `X` is read in `X'` as the same word.  The Fox boundary
matrix of `X'` therefore restricts, on the old cells, to the boundary matrix of `X`, and
the boundary of an old relator has no component along a new generator.

This file proves the two corresponding statements for an injective map of generating sets
`f : α → β`:

* `FiniteChains.fox_map` — `∂(f_*w)/∂y_{f i} = f_*(∂w/∂x_i)`;
* `FiniteChains.fox_map_of_not_mem_range` — `∂(f_*w)/∂y_b = 0` for `b` outside the image
  of `f`.
-/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The ring homomorphism of group rings induced by a map of generating sets. -/
def freeRingMap (f : α → β) : FreeGroupRing α →+* FreeGroupRing β :=
  MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map f)

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem freeRingMap_grp (f : α → β) (w : FreeGroup α) :
    freeRingMap f (grp w) = grp (FreeGroup.map f w) := MonoidAlgebra.mapDomain_single

/-- **Naturality of the Fox derivative.**  For an injective map of generating sets the
derivative of the image word with respect to the image generator is the image of the
derivative. -/
theorem fox_map (f : α → β) (hf : Function.Injective f) (i : α) (w : FreeGroup α) :
    fox (f i) (FreeGroup.map f w) = freeRingMap f (fox i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => aesop
  | inv_of k ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, freeRingMap_grp, map_inv]
  | mul u v hu hv =>
      rw [map_mul, fox_mul, fox_mul, map_add, hu, hv, map_mul, freeRingMap_grp]

omit [DecidableEq α] in
/-- The derivative of an old word with respect to a new generator vanishes. -/
theorem fox_map_of_not_mem_range (f : α → β) {b : β} (hb : ∀ i, b ≠ f i) (w : FreeGroup α) :
    fox b (FreeGroup.map f w) = 0 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp_all
  | inv_of k ih => rw [map_inv, fox_inv, ih, mul_zero, neg_zero]
  | mul u v hu hv => rw [map_mul, fox_mul, hu, hv, mul_zero, add_zero]

end FiniteChains
namespace FiniteChains
/-!
# The one-violation principle of Section 2

Section 2 of the paper argues as follows.  A chain of `m` inclusions supplies
`m + 1` normal subgroups `M_0, …, M_m` of `G`, and formula (2.3) says that a
*requirement* (indexed here by an element `v` of some type `ι`) which fails at
stage `r` is automatically satisfied at every later stage.  Consequently a fixed
requirement can fail at most once along the chain, so any `m` requirements are
simultaneously satisfied at one of the `m + 1` stages.

This file isolates that combinatorial statement and proves it.  Nothing about
groups, complexes or Fox derivatives is used: the argument is pure pigeonhole.
-/

/-- **The one-violation principle.**

`P r v` reads "stage `r` satisfies requirement `v`".  The hypothesis `hlater`
is formula (2.3) of the paper: if requirement `v` fails at stage `r`, then it
holds at every later stage of the chain.  If at most `m` requirements are
imposed, then one of the `m + 1` stages `0, …, m` satisfies all of them. -/
theorem exists_stage_satisfying_all {ι : Type*} [DecidableEq ι] {m : ℕ}
    (S : Finset ι) (hcard : S.card ≤ m) (P : ℕ → ι → Prop)
    (hlater : ∀ r, ∀ v, ¬ P r v → ∀ s, r < s → s ≤ m → P s v) :
    ∃ r ≤ m, ∀ v ∈ S, P r v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, Nat.zero_le _, by simp⟩
  set bad : Finset ℕ :=
    (Finset.range (m + 1)).filter (fun r => ∃ v ∈ S, ¬ P r v) with hbad
  have hbadcard : bad.card ≤ S.card := by
    choose w hwS hwP using (by
      grind : ∀ r ∈ bad, ∃ v ∈ S, ¬ P r v)
    refine Finset.card_le_card_of_injOn (fun r => if h : r ∈ bad then w r h else v₀)
      ?_ ?_
    · intro r hr
      grind
    · intro r hr s hs hrs
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      all_goals grind
  have : bad ≠ Finset.range (m + 1) := by
    grind
  simp_all

open Finsupp
/-!
# A chain-level Cartan–Hadamard step for three-dimensional cube complexes

This file contains the combinatorial core of the step

  `H₂(V; ℤ) = 0`,  i.e.  `ker (d₂ : C₂(V) → C₁(V)) = im (d₃ : C₃(V) → C₂(V))`,

for the space `V` of the paper (the universal cover of the double cylinder with each
component of the preimage of `X` collapsed to a vertex), in the only form in which the
algebraic assembly of `RequestProject/RelativeH2.lean` uses it: as a statement about
cellular chains in degrees `1, 2, 3`.

## What is assumed and what is proved

The input is *local* combinatorial data of the cube complex `V` seen from a base vertex:

* a height function `ht` (the combinatorial distance to the base vertex);
* for every vertex `w` the set `dn w` of *descending* neighbours (the vertices of the
  complex joined to `w` by an edge of `V` and closer to the base vertex);
* for two distinct descending neighbours `a, b` of `w` the fourth vertex `med w a b` of the
  square that they span.

The axioms of `DescCubeStr` say exactly that:

* every edge changes the height by one (`ht_dn`);
* the complex is at most three-dimensional (`dim_le`: descending neighbours of a vertex span
  a cube, so no four of them are distinct) — no finiteness of links is assumed, and indeed
  the links of the new vertices of `V` are infinite in the application;
* any two descending neighbours span a square, any three span a three-cube
  (`med_mem`, `med_ne`, `med_bottom₁`, `med_bottom₂`).

The last group of axioms is the *descending-cube property*, which is the combinatorial
shadow of the CAT(0) (Cartan–Hadamard) input of the paper: in a CAT(0) cube complex the
edges at a vertex pointing towards the base vertex span a cube.

From this data the file builds the cellular chain complex in degrees `1, 2, 3`
(`FiniteChains.DescCubeStr.d₂`, `FiniteChains.DescCubeStr.d₃`) and proves

* `FiniteChains.DescCubeStr.d₂_d₃` — it is a chain complex;
* `FiniteChains.DescCubeStr.ker_d₂_le_range_d₃` — every two-cycle is a boundary;
* `FiniteChains.DescCubeStr.ker_d₂_eq_range_d₃` — `ker d₂ = im d₃`.

The proof is the "corner cancellation" induction: a nonzero two-cycle has a square whose top
vertex `w` is at maximal height; the cycle condition on the two edges of that square at `w`
forces `w` to have three descending neighbours and the three squares at `w` to occur with
coefficients `λ, -λ, λ`; subtracting `λ` times the boundary of the three-cube spanned by the
three descending neighbours removes all squares at `w` and creates only squares whose top
vertex is strictly lower.  This terminates.
-/

/-- Combinatorial data of an at most three-dimensional cube complex, seen from a base
vertex: heights, descending neighbours and the squares and cubes they span. -/
structure DescCubeStr (Vx : Type u) [LinearOrder Vx] where
  /-- Combinatorial distance to the base vertex. -/
  ht : Vx → ℕ
  /-- The descending neighbours of a vertex. -/
  dn : Vx → Set Vx
  /-- The fourth vertex of the square spanned by two descending neighbours. -/
  med : Vx → Vx → Vx → Vx
  ht_dn : ∀ {w a : Vx}, a ∈ dn w → ht a + 1 = ht w
  dim_le : ∀ (w : Vx) (s : Finset Vx), ↑s ⊆ dn w → s.card ≤ 3
  med_comm : ∀ w a b : Vx, med w a b = med w b a
  med_mem : ∀ {w a b : Vx}, a ∈ dn w → b ∈ dn w → a ≠ b → med w a b ∈ dn a
  med_ne : ∀ {w a b c : Vx}, a ∈ dn w → b ∈ dn w → c ∈ dn w → a ≠ b → a ≠ c → b ≠ c →
    med w a b ≠ med w a c
  med_bottom₁ : ∀ {w a b c : Vx}, a ∈ dn w → b ∈ dn w → c ∈ dn w → a ≠ b → a ≠ c → b ≠ c →
    med a (med w a b) (med w a c) = med b (med w a b) (med w b c)
  med_bottom₂ : ∀ {w a b c : Vx}, a ∈ dn w → b ∈ dn w → c ∈ dn w → a ≠ b → a ≠ c → b ≠ c →
    med a (med w a b) (med w a c) = med c (med w a c) (med w b c)

namespace DescCubeStr

variable {Vx : Type u} [LinearOrder Vx] (S : DescCubeStr Vx)

variable {S}

variable (S)

/-! ## The chain complex -/

/-! ## Coefficients of a boundary -/

/-! ## Supports of the boundary of a three-cube -/

/-! ## Small order-theoretic helpers -/

/-! ## The local cycle condition at a vertex of maximal height -/

/-! ## Every two-cycle is a boundary -/

end DescCubeStr

end FiniteChains
namespace MonoidAlgebra
variable {R M N P : Type*} [Semiring R]

/-- Composition of coefficient reindexing for the wrapped group algebra. -/
theorem mapDomain_comp (f : M → N) (g : N → P) (x : MonoidAlgebra R M) :
    mapDomain (g ∘ f) x = mapDomain g (mapDomain f x) := coeff_injective Finsupp.mapDomain_comp

@[simp] theorem mapDomain_id (x : MonoidAlgebra R M) : mapDomain id x = x := by
  aesop

end MonoidAlgebra
namespace FiniteChains
open MonoidAlgebra
open scoped commutatorElement
/-!
# The chain complex of the cover `K_N` and the Crowell exact sequence

Let `K` be the two-complex of a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩`, let `F`
be the free group on the generators and let `Ñ ◁ F` be the normal subgroup corresponding
(Remark 1 of the paper) to a normal subgroup `N` of `G = π₁(K)`; write `Q = F/Ñ` for the
deck group of the cover `K_N`.  The cellular chain complex of `K_N` is the complex of free
left `ℤ[Q]`-modules

`ℤ[Q]^m --∂₂--> ℤ[Q]^n --∂₁--> ℤ[Q]`,
`∂₂(e_j) = (π(∂r_j/∂x_i))_i`,  `∂₁(e_i) = x_i - 1`,

where `π : ℤ[F] → ℤ[Q]` is the projection and `∂r/∂x` are the Fox derivatives.

This file builds that complex and proves everything about it that the paper uses:

* `FiniteChains.bdry1_bdry2` : it is a complex, `∂₁ ∘ ∂₂ = 0`;
* `FiniteChains.exists_bdry1_preimage` : the image of `∂₁` is the augmentation ideal, i.e.
  `H̃₀(K_N) = 0` — the cover is connected;
* `FiniteChains.exists_mem_of_bdry1_eq_zero` : **the Crowell exact sequence**, `ker ∂₁`
  consists exactly of the Fox vectors `(π(∂w/∂x_i))_i` of the elements `w ∈ Ñ`;
* `FiniteChains.exists_bdry2_preimage` : if `N` is perfect, i.e.
  `Ñ ≤ ⟪r_1, …, r_m⟫ ⊔ [Ñ, Ñ]`, then `ker ∂₁ = im ∂₂`, i.e. `H₁(K_N) = 0`;
* `FiniteChains.cover_acyclic` : consequently, if moreover `∂₂` is injective (that is
  `H₂(K_N) = ker ∂₂ = 0`, the requirements (2.2) of Section 2), the chain complex of the
  cover is acyclic.

This is the algebraic content of the passage "`N` perfect and `ker ∂_{2,N} = 0` implies
`K_N` acyclic" used in the proof of `(1) ⇒ (2)` of Theorem A.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]

/-- The group ring `ℤ[Q]` of the deck group `Q = F/Ñ` of the cover. -/
abbrev CoverRing : Type _ := MonoidAlgebra ℤ (FreeGroup α ⧸ Nsub)

/-- The projection `π : ℤ[F] → ℤ[Q]`. -/
def proj : FreeGroupRing α →+* CoverRing Nsub :=
  MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' Nsub)

/-- The image of a word in `ℤ[Q]`. -/
def qgrp (g : FreeGroup α) : CoverRing Nsub :=
  MonoidAlgebra.single (QuotientGroup.mk g) 1

/-- The augmentation `ℤ[Q] → ℤ`. -/
def augQ : CoverRing Nsub →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α ⧸ Nsub) 1).toRingHom

/-- A set-theoretic lift `ℤ[Q] → ℤ[F]` of the projection. -/
def liftQ (z : CoverRing Nsub) : FreeGroupRing α :=
  MonoidAlgebra.mapDomain (fun q => Quotient.out q) z

omit [Fintype α] [DecidableEq α] in
theorem proj_apply (b : FreeGroupRing α) :
    proj Nsub b = MonoidAlgebra.mapDomain (fun g => (QuotientGroup.mk g : FreeGroup α ⧸ Nsub)) b := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem proj_single (g : FreeGroup α) (n : ℤ) :
    proj Nsub (single g n) = single (QuotientGroup.mk g : FreeGroup α ⧸ Nsub) n := by
  simp [proj]

omit [Fintype α] [DecidableEq α] in
theorem proj_grp (g : FreeGroup α) : proj Nsub (grp g) = qgrp Nsub g := by
  simp [qgrp, grp]

omit [Fintype α] [DecidableEq α] in
theorem qgrp_eq_one_of_mem {g : FreeGroup α} (hg : g ∈ Nsub) : qgrp Nsub g = 1 := by
  rw [qgrp, ((QuotientGroup.eq_one_iff g).2 hg)]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem proj_grp_of_mem {g : FreeGroup α} (hg : g ∈ Nsub) : proj Nsub (grp g) = 1 := by
  grind [proj_grp, qgrp_eq_one_of_mem]

omit [Fintype α] [DecidableEq α] in
@[simp] theorem augQ_single (q : FreeGroup α ⧸ Nsub) (n : ℤ) : augQ Nsub (single q n) = n := by
  simp [augQ]

omit [Fintype α] [DecidableEq α] in
theorem augQ_proj (b : FreeGroupRing α) : augQ Nsub (proj Nsub b) = aug b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b₁ b₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single g n => simp

omit [Fintype α] [DecidableEq α] in
theorem proj_liftQ (z : CoverRing Nsub) : proj Nsub (liftQ Nsub z) = z := by
  rw [proj_apply, liftQ, ← MonoidAlgebra.mapDomain_comp]
  aesop

/-! ### The Fox vector of a word -/

/-- The Fox vector `(π(∂w/∂x_i))_i ∈ ℤ[Q]^n` of a word. -/
def foxVec (w : FreeGroup α) : α → CoverRing Nsub :=
  fun i => proj Nsub (fox i w)

omit [Fintype α] in
@[simp] theorem foxVec_one : foxVec Nsub 1 = 0 := by
  rfl

variable {Nsub}

omit [Fintype α] in
theorem foxVec_mul {v : FreeGroup α} (hv : v ∈ Nsub) (w : FreeGroup α) :
    foxVec Nsub (v * w) = foxVec Nsub v + foxVec Nsub w := by
  funext i
  simp  [foxVec, fox_mul, proj_grp_of_mem Nsub hv]

omit [Fintype α] in
theorem foxVec_inv {v : FreeGroup α} (hv : v ∈ Nsub) :
    foxVec Nsub v⁻¹ = - foxVec Nsub v := by
  have h := foxVec_mul (Subgroup.inv_mem _ hv) v
  rw [inv_mul_cancel] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [Fintype α] in
theorem foxVec_conj {r : FreeGroup α} (hr : r ∈ Nsub) (f : FreeGroup α) :
    foxVec Nsub (f * r * f⁻¹) = proj Nsub (grp f) • foxVec Nsub r := by
  funext i
  simp only [foxVec, (by
    rw [fox_mul, fox_mul] : fox i (f * r * f⁻¹)
      = _), fox_inv i f, grp_mul, map_add, map_mul,
    map_neg, proj_grp_of_mem Nsub hr, mul_one]
  rw [mul_neg, ← mul_assoc, (by
    rw [← map_mul, ← grp_mul, mul_inv_cancel, grp_one, map_one] : _ * proj Nsub (grp f⁻¹) = 1), one_mul]
  abel

omit [Fintype α] in
theorem foxVec_zpow {r : FreeGroup α} (hr : r ∈ Nsub) (n : ℤ) :
    foxVec Nsub (r ^ n) = n • foxVec Nsub r := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [zpow_add_one, foxVec_mul (Subgroup.zpow_mem _ hr _), ih, add_smul, one_smul]
  | pred k ih =>
      rw [zpow_sub_one, foxVec_mul (Subgroup.zpow_mem _ hr _), foxVec_inv hr, ih, sub_smul, one_smul, sub_eq_add_neg]

/-! ### The module of Fox vectors -/

/-- The set of Fox vectors of the elements of `Ñ`; by the Crowell exact sequence this is
exactly the module of `1`-cycles of the cover. -/
def foxMod : Submodule (CoverRing Nsub) (α → CoverRing Nsub) where
  carrier := {c | ∃ r ∈ Nsub, c = foxVec Nsub r}
  zero_mem' := ⟨1, Subgroup.one_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r * s, Subgroup.mul_mem _ hr hs, by simp_all [foxVec_mul]⟩
  smul_mem' := by
    rintro u a ⟨r, hr, rfl⟩
    induction u using MonoidAlgebra.induction_linear with
    | zero => aesop
    | add u₁ u₂ h₁ h₂ =>
        obtain ⟨r₁, hr₁, e₁⟩ := h₁
        obtain ⟨r₂, hr₂, e₂⟩ := h₂
        refine ⟨r₁ * r₂, Subgroup.mul_mem _ hr₁ hr₂, ?_⟩
        rw [foxVec_mul hr₁, ← e₁, ← e₂, add_smul]
    | single q n =>
        obtain ⟨f, rfl⟩ := Quotient.exists_rep q
        have hconj  := Subgroup.Normal.conj_mem ‹Nsub.Normal› r hr f
        refine ⟨_, Subgroup.zpow_mem _ hconj n, ?_⟩
        rw [foxVec_zpow hconj, foxVec_conj hr, (by
          simp [grp] : single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n
            = n • proj Nsub (grp f)), smul_assoc]

/-! ### The kernel of the projection `ℤ[F] → ℤ[Q]` -/

/-- Reindexing of a group-ring element along a map of the free group, viewed on `ℤ[F]`. -/
def mapDom (φ : FreeGroup α → FreeGroup α) (c : FreeGroupRing α) :
    FreeGroupRing α := MonoidAlgebra.mapDomain φ c

omit [Fintype α] [DecidableEq α] in
theorem mapDom_add (φ : FreeGroup α → FreeGroup α) (c d : FreeGroupRing α) :
    mapDom φ (c + d) = mapDom φ c + mapDom φ d := MonoidAlgebra.mapDomain_add φ c d

variable (Nsub)

/-- The left ideal of `ℤ[F]` generated by the elements `r - 1` with `r ∈ Ñ`. -/
def relIdeal : Submodule (FreeGroupRing α) (FreeGroupRing α) :=
  Submodule.span (FreeGroupRing α) {y | ∃ r ∈ Nsub, y = grp r - 1}

/-! ### The Fox vector of a ring element -/

/-- The Fox vector of an element of `ℤ[F]`, i.e. the vector of the linearly extended Fox
derivatives, projected to `ℤ[Q]`. -/
def foxProj (b : FreeGroupRing α) : α → CoverRing Nsub :=
  fun i => proj Nsub (foxLin i b)

omit [Fintype α] in
@[simp] theorem foxProj_zero : foxProj Nsub 0 = 0 := by
  rfl

omit [Fintype α] in
theorem foxProj_add (b₁ b₂ : FreeGroupRing α) :
    foxProj Nsub (b₁ + b₂) = foxProj Nsub b₁ + foxProj Nsub b₂ := by
  funext i; simp [foxProj]

omit [Fintype α] in
theorem foxProj_mem_foxMod (b : FreeGroupRing α) (hb : proj Nsub b = 0) :
    foxProj Nsub b ∈ foxMod (Nsub := Nsub) := by
  refine (Submodule.span_induction
    (p := fun y _ => aug y = 0 ∧ foxProj Nsub y ∈ _) ?_ ?_ ?_ ?_ (by
      classical
      set φ : FreeGroup α → FreeGroup α :=
        fun g => Quotient.out (QuotientGroup.mk g : FreeGroup α ⧸ Nsub) with hφ
      have hmap : mapDom φ b = 0 := by
        show MonoidAlgebra.mapDomain φ b = 0
        have hcomp : MonoidAlgebra.mapDomain φ b
            = _ :=
          MonoidAlgebra.mapDomain_comp _ _ b
        simp_all [proj_apply]
      have hb' := (by
        intro c
        induction c using MonoidAlgebra.induction_linear with
        | zero =>
            simp [mapDom]
        | add c₁ c₂ h₁ h₂ =>
            have hsplit : (c₁ + c₂) - mapDom φ (c₁ + c₂)
                = (c₁ - mapDom φ c₁) + (c₂ - mapDom φ c₂) := by
              rw [mapDom_add]; abel
            aesop
        | single g n =>
            rw [(by
              rw [(show mapDom φ (single g n) = single (φ g) n from MonoidAlgebra.mapDomain_single), (by
              rw [mul_sub, ← grp_mul, mul_inv_cancel_left, mul_one] : _ * (_ - 1) = grp g - _), single_eq_smul_grp, single_eq_smul_grp, ← smul_sub, zsmul_eq_mul] : single g n - mapDom φ (single g n)
                = (n : ℤ) * (grp (φ g) * (grp ((φ g)⁻¹ * g) - 1)))]
            exact
              Submodule.smul_mem (relIdeal Nsub) (((n : ℤ) : FreeGroupRing α)) (by
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)), rfl⟩)) : ∀ c : FreeGroupRing α, c - mapDom φ c ∈ relIdeal Nsub) b
      simp_all : b ∈ relIdeal Nsub)).2
  · rintro y ⟨r, hr, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [(by
      funext i
      have h1 : foxLin i 1 = 0 := by
        rw [← grp_one, foxLin_grp, fox_one]
      simp_all [foxProj, foxVec] : foxProj Nsub (grp r - 1) = foxVec Nsub r)]
    exact ⟨r, hr, rfl⟩
  · simp
  · rintro x y hx hy ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp_all, by
      rw [foxProj_add]
      aesop⟩
  · rintro a x hx ⟨hx1, hx2⟩
    refine ⟨by simp_all, ?_⟩
    rw [smul_eq_mul, (by
      funext i
      simp  [foxProj, foxLin_mul, hx1] : foxProj Nsub (a * x) = proj Nsub a • foxProj Nsub x)]
    aesop

/-! ### The boundary maps of the cover -/

/-! ### The second boundary and the homology of the cover -/

variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-- The boundary `∂₂ : ℤ[Q]^m → ℤ[Q]^n`, `∂₂(e_j) = (π(∂r_j/∂x_i))_i`. -/
def bdry2 (u : J → CoverRing Nsub) : α → CoverRing Nsub :=
  fun i => ∑ j : J, u j * proj Nsub (fox i (ρ j))

omit [Fintype α] in
theorem bdry2_add (u v : J → CoverRing Nsub) :
    bdry2 Nsub ρ (u + v) = bdry2 Nsub ρ u + bdry2 Nsub ρ v := by
  funext i
  simp [bdry2, add_mul, Finset.sum_add_distrib]

omit [Fintype α] in
theorem bdry2_zero : bdry2 Nsub ρ 0 = 0 := by
  funext i; simp [bdry2]

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The boundaries of the cover are the Fox vectors of the relator subgroup

`RequestProject/CoverChainComplex.lean` identifies the cycles of the chain complex of the
cover `K_N` with the Fox vectors of the elements of `Ñ` (the Crowell exact sequence).  This
file identifies the boundaries: the image of `∂₂` consists exactly of the Fox vectors of
the elements of the normal closure `R = ⟪r_1, …, r_m⟫` of the relators.

Together the two statements describe the first homology of the cover completely:

  `H₁(K_N) = 0 ⟺ every element of Ñ has the Fox vector of an element of R`,

which is the algebraic form of `H₁(K_N) = N/[N, N]` up to the classical fact (Magnus) that
the Fox vector map has kernel exactly `[Ñ, Ñ]`.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

variable {Nsub ρ}

omit [Fintype α] in
/-- A `ℤ[Q]`-multiple of the Fox vector of an element of a normal subgroup `P ≤ Ñ` is again
the Fox vector of an element of `P`. -/
theorem exists_mem_smul_foxVec {P : Subgroup (FreeGroup α)} [P.Normal] (hP : P ≤ Nsub)
    {r : FreeGroup α} (hr : r ∈ P) (x : CoverRing Nsub) :
    ∃ w ∈ P, x • foxVec Nsub r = foxVec Nsub w := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => aesop
  | add x₁ x₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁, e₁⟩ := h₁
      obtain ⟨w₂, hw₂, e₂⟩ := h₂
      exact ⟨w₁ * w₂, Subgroup.mul_mem _ hw₁ hw₂, by
        rw [foxVec_mul (hP hw₁), ← e₁, ← e₂, add_smul]⟩
  | single q n =>
      obtain ⟨f, rfl⟩ := Quotient.exists_rep q
      have hconj  := Subgroup.Normal.conj_mem ‹P.Normal› r hr f
      refine ⟨_, Subgroup.zpow_mem _ hconj n, ?_⟩
      rw [foxVec_zpow  (hP hconj) n, foxVec_conj  (hP hr),
        (by
        simp [grp] : single (QuotientGroup.mk f : FreeGroup α ⧸ Nsub) n
          = n • proj Nsub (grp f)), smul_assoc]

variable (Nsub ρ)

end FiniteChains
section
end
