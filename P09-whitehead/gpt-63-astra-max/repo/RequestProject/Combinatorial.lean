module

public import Mathlib

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.Comb

section
variable {V E : Type*}

/-! ### Combinatorial two-complexes, their chain complexes and their covers -/
/-! ### Edge paths -/

/-- The initial vertex of an oriented edge: `(e, true)` is `e`, `(e, false)` is `e`
reversed. -/
def germSrc (src tgt : E → V) (e : E × Bool) := if e.2 then src e.1 else tgt e.1

/-- The terminal vertex of an oriented edge. -/
def germTgt (src tgt : E → V) (e : E × Bool) := if e.2 then tgt e.1 else src e.1

@[simp] theorem germSrc_true (src tgt : E → V) e : germSrc src tgt (e, true) = src e := rfl

@[simp] theorem germSrc_false (src tgt : E → V) e : germSrc src tgt (e, false) = tgt e := rfl

@[simp] theorem germTgt_true (src tgt : E → V) e : germTgt src tgt (e, true) = tgt e := rfl

@[simp] theorem germTgt_false (src tgt : E → V) e : germTgt src tgt (e, false) = src e := rfl

/-- `IsPath src tgt p a b` : the list of oriented edges `p` is an edge path from `a`
to `b`. -/
def IsPath (src tgt : E → V) : List (E × Bool) → V → V → Prop
  | [], a, b => a = b
  | e :: p, a, b => a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b

@[simp] theorem isPath_nil (src tgt : E → V) a b :
    IsPath src tgt [] a b ↔ a = b := Iff.rfl

@[simp] theorem isPath_cons src tgt (e : E × Bool) p (a b : V) :
    IsPath src tgt (e :: p) a b ↔
      a = germSrc src tgt e ∧ IsPath src tgt p (germTgt src tgt e) b := Iff.rfl

theorem IsPath.append {src tgt : E → V} {p q : List (E × Bool)} {a b c : V}
    (hp : IsPath src tgt p a b) (hq : IsPath src tgt q b c) : IsPath src tgt (p ++ q) a c := by
  induction p generalizing a <;> simp_all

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
def IsConnected := ∀ a b : X.V, ∃ p, IsPath X.src X.tgt p a b

/-! ### The cellular chain complex -/

/-- The one-chain carried by an edge path: the signed sum of its edges. -/
def pathChain (p : List (E × Bool)) :=
  (p.map fun e => if e.2 then Finsupp.single e.1 1 else -Finsupp.single e.1 (1 : ℤ)).sum

@[simp] theorem pathChain_nil : pathChain ([] : List (E × Bool)) = 0 := rfl

theorem pathChain_cons (e : E × Bool) p :
    pathChain (e :: p) =
      (if e.2 then Finsupp.single e.1 1 else -Finsupp.single e.1 1) +
        pathChain p := by
  simp [pathChain]

/-- The first boundary `∂₁ e = tgt e - src e`. -/
def bdry1 :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single (X.tgt e) 1
    - Finsupp.single (X.src e) (1 : ℤ)

/-- The second boundary: the signed sum of the edges of the attaching path. -/
def bdry2 :=
  Finsupp.linearCombination ℤ fun f => pathChain (X.att f)

/-- The augmentation `C₀ → ℤ`. -/
def augC : (X.V →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

variable {X}

@[simp] theorem bdry1_single e n :
    bdry1 X (Finsupp.single e n) =
      n • (Finsupp.single (X.tgt e) 1 - Finsupp.single (X.src e) 1) := by
  simp [bdry1]

@[simp] theorem bdry2_single f n :
    bdry2 X (Finsupp.single f n) = n • pathChain (X.att f) := by
  simp [bdry2]

@[simp] theorem augC_single a n : augC X (Finsupp.single a n) = n := by
  simp [augC]

/-- The boundary of the chain of an edge path is the difference of its endpoints. -/
theorem bdry1_pathChain_of_isPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) :
    bdry1 X (pathChain p) = Finsupp.single b 1 - Finsupp.single a 1 := by
  induction p generalizing a with
  | nil =>
      cases hp
      simp
  | cons e p ih =>
      obtain ⟨ha, hrest⟩ := hp
      have h := ih hrest
      rw [pathChain_cons, map_add, h]
      cases e with
      | mk e b =>
          cases b <;> simp [ha, germSrc, germTgt]

/-- The chain complex condition `∂₁ ∘ ∂₂ = 0`. -/
theorem bdry1_bdry2 c : bdry1 X (bdry2 X c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp_all
  | single f n =>
      simp [bdry2_single, map_smul, bdry1_pathChain_of_isPath (X.att_isLoop f)]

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

theorem germSrc_onE (p : Hom X Y) eb :
    germSrc Y.src Y.tgt (p.onE eb.1, eb.2) = p.onV (germSrc X.src X.tgt eb) := by
  grind [germSrc, p.src_onE, p.tgt_onE]

/-- The germs of oriented edges at a vertex. -/
def Germ (X : Complex2) a :=
  {eb : X.E × Bool // germSrc X.src X.tgt eb = a}

/-- A cellular map sends germs at `a` to germs at the image of `a`. -/
def germMap (p : Hom X Y) a : Germ X a → Germ Y (p.onV a) :=
  fun eb => ⟨(p.onE eb.1.1, eb.1.2), by rw [germSrc_onE, eb.2]⟩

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

end

section
variable {X Y Z : Complex2.{u}}

/-! ### The edge-path fundamental group of a combinatorial two-complex -/
/-! ### Edge paths -/

/-- The reverse of an oriented edge. -/
def revGerm (eb : X.E × Bool) := (eb.1, !eb.2)

@[simp] theorem revGerm_revGerm eb : revGerm (X := X) (revGerm eb) = eb := by
  cases eb with
  | mk e b => cases b <;> rfl

@[simp] theorem germSrc_revGerm eb :
    germSrc X.src X.tgt (revGerm eb) = germTgt X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

@[simp] theorem germTgt_revGerm eb :
    germTgt X.src X.tgt (revGerm eb) = germSrc X.src X.tgt eb := by
  cases eb with
  | mk e b => cases b <;> rfl

/-- The reverse of an edge path. -/
def revPath (p : List (X.E × Bool)) := (p.map revGerm).reverse

@[simp] theorem revPath_nil : revPath ([] : List (X.E × Bool)) = [] := rfl

@[simp] theorem revPath_cons (eb : X.E × Bool) p :
    revPath (eb :: p) = revPath p ++ [revGerm eb] := by
  simp [revPath]

theorem revPath_append (p q : List (X.E × Bool)) :
    revPath (p ++ q) = revPath q ++ revPath p := by
  simp [revPath]

@[simp] theorem revPath_revPath (p : List (X.E × Bool)) : revPath (revPath p) = p := by
  induction p <;> simp_all [revPath_append]

/-- Paths split along a concatenation. -/
theorem isPath_append_iff {p q : List (X.E × Bool)} {a c : X.V} :
    IsPath X.src X.tgt (p ++ q) a c ↔
      ∃ b, IsPath X.src X.tgt p a b ∧ IsPath X.src X.tgt q b c := by
  induction p generalizing a <;> aesop

theorem isPath_single eb :
    IsPath X.src X.tgt [eb] (germSrc X.src X.tgt eb) (germTgt X.src X.tgt eb) := ⟨rfl, rfl⟩

theorem isPath_revPath {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath X.src X.tgt (revPath p) b a := by
  induction p generalizing a with
  | nil => cases hp; exact rfl
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      rw [revPath_cons]
      refine isPath_append_iff.mpr ⟨germTgt X.src X.tgt eb, ih hrest, ?_⟩
      simp

/-! ### Elementary cancellations and homotopy -/

/-- The elementary cancellations of edge paths: deleting a backtrack `e e⁻¹`, and deleting
the attaching loop of a two-cell.  Both are allowed at an arbitrary position. -/
def Cancels (X : Complex2) (l l' : List (X.E × Bool)) :=
  (∃ (p q : List (X.E × Bool)) (eb : X.E × Bool),
      l = p ++ eb :: revGerm eb :: q ∧ l' = p ++ q) ∨
  (∃ (p q : List (X.E × Bool)) (f : X.F), l = p ++ X.att f ++ q ∧ l' = p ++ q)

/-- One elementary homotopy between two edge paths with the same endpoints. -/
def Step (X : Complex2) a b (l l' : List (X.E × Bool)) :=
  IsPath X.src X.tgt l a b ∧ IsPath X.src X.tgt l' a b ∧ Cancels X l l'

/-- **Combinatorial homotopy** of edge paths from `a` to `b`. -/
def Htpy X a b p q :=
  Relation.ReflTransGen (fun l l' => Step X a b l l' ∨ Step X a b l' l) p q

namespace Htpy

variable {a b c : X.V}

theorem refl p : Htpy X a b p p := Relation.ReflTransGen.refl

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
    r s : Cancels X (r ++ l ++ s) (r ++ l' ++ s) := by
  rcases h with ⟨p, q, eb, hl, hl'⟩ | ⟨p, q, f, hl, hl'⟩
  · refine Or.inl ⟨r ++ p, q ++ s, eb, ?_, ?_⟩
    · simp_all
    · simp_all
  · refine Or.inr ⟨r ++ p, q ++ s, f, ?_, ?_⟩
    · simp_all
    · simp_all

theorem Step.append {a b c d : X.V} {l l' : List (X.E × Bool)} (h : Step X a b l l')
    {r s : List (X.E × Bool)} (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d) :
    Step X c d (r ++ l ++ s) (r ++ l' ++ s) := by
  refine ⟨?_, ?_, h.2.2.append r s⟩
  · simpa using isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.1, hs⟩⟩
  · simpa using isPath_append_iff.mpr ⟨a, hr, isPath_append_iff.mpr ⟨b, h.2.1, hs⟩⟩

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
    Htpy X a c (p ++ q) (p' ++ q') := by
  have hp' := h.isPath hp
  have h1 := h.congr_append (r := ([] : List (X.E × Bool))) rfl hq
  have h2 : Htpy X a c (p' ++ q) (p' ++ q') := by
    simpa using h'.congr_append (s := ([] : List (X.E × Bool))) hp' rfl
  exact h1.trans h2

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
      have hih := ih hrest
      have hcongr : Htpy X s s ([eb] ++ (p ++ revPath p) ++ [revGerm eb])
          ([eb] ++ [] ++ [revGerm eb]) :=
        hih.congr_append (isPath_single eb) (by simp_all)
      have hrw : (eb :: p) ++ revPath (eb :: p) = [eb] ++ (p ++ revPath p) ++ [revGerm eb] := by
        simp
      have hlast : Htpy X s s [eb, revGerm eb] [] := by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        simp_all
      rw [hrw]
      refine hcongr.trans ?_
      exact hlast

theorem htpy_revPath_append {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : Htpy X b b (revPath p ++ p) [] := by
  simpa using htpy_append_revPath (isPath_revPath hp)

/-- Homotopy is compatible with reversal of paths. -/
theorem htpy_revPath {p q : List (X.E × Bool)} {a b : X.V} (hp : IsPath X.src X.tgt p a b)
    (h : Htpy X a b p q) : Htpy X b a (revPath p) (revPath q) := by
  have hq := h.isPath hp
  have hrp := isPath_revPath hp
  have hrq := isPath_revPath hq
  have hnil : IsPath X.src X.tgt ([] : List (X.E × Bool)) a a := rfl
  -- `revPath p ++ [] ~ revPath p ++ (q ++ revPath q)`
  have h1 :=
    Htpy.append_congr hrp hnil (Htpy.refl _) (htpy_append_revPath hq).symm
  -- `revPath p ++ q ~ revPath p ++ p ~ []`
  have h3 :=
    (Htpy.append_congr hrp hq (Htpy.refl _) h.symm).trans (htpy_revPath_append hp)
  have h2 :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨a, hrp, hq⟩) hrq h3 (Htpy.refl _)
  have hfinal : Htpy X b a (revPath p ++ []) (revPath q) := by
    refine h1.trans ?_
    simp_all
  simpa using hfinal

/-! ### The fundamental group -/

/-- Edge loops at a vertex. -/
def Loop (X : Complex2) a :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p a a}

instance loopSetoid X a : Setoid (Loop X a) where
  r p q := Htpy X a a p.1 q.1
  iseqv := ⟨fun p => Htpy.refl p.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The **fundamental group** of a combinatorial two-complex at a vertex: edge loops modulo
combinatorial homotopy. -/
def Pi1 X a := Quotient (loopSetoid X a)

namespace Pi1

variable {a : X.V}

/-- The class of a loop. -/
def mk (p : Loop X a) : Pi1 X a := Quotient.mk _ p

instance : One (Pi1 X a) := ⟨mk ⟨[], rfl⟩⟩

instance : Mul (Pi1 X a) :=
  ⟨Quotient.map₂ (fun p q => ⟨p.1 ++ q.1, isPath_append_iff.mpr ⟨a, p.2, q.2⟩⟩)
    fun p _ h q _ h' => Htpy.append_congr p.2 q.2 h h'⟩

instance : Inv (Pi1 X a) :=
  ⟨Quotient.map (fun p => ⟨revPath p.1, isPath_revPath p.2⟩)
    fun p _ h => htpy_revPath p.2 h⟩

instance : Group (Pi1 X a) where
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    apply Quotient.sound <;> simp_all
  one_mul := by
    rintro ⟨p⟩
    rfl
  mul_one := by
    rintro ⟨p⟩
    apply Quotient.sound <;> simp_all
  inv_mul_cancel := by
    rintro ⟨p⟩
    exact Quotient.sound (htpy_revPath_append p.2)

end Pi1

/-- A complex is **simply connected** if every edge loop is null-homotopic. -/
def SimplyConnected X :=
  ∀ a p, IsPath X.src X.tgt p a a → Htpy X a a p []

/-! ### Functoriality -/

/-- The image of an edge path under a cellular map. -/
def mapPath (h : Hom X Y) (p : List (X.E × Bool)) :=
  p.map fun eb => (h.onE eb.1, eb.2)

@[simp] theorem mapPath_nil (h : Hom X Y) : mapPath h [] = [] := rfl

@[simp] theorem mapPath_append (h : Hom X Y) p q :
    mapPath h (p ++ q) = mapPath h p ++ mapPath h q := by
  simp [mapPath]

theorem germTgt_onE (h : Hom X Y) eb :
    germTgt Y.src Y.tgt (h.onE eb.1, eb.2) = h.onV (germTgt X.src X.tgt eb) := by
  grind [germTgt, h.src_onE, h.tgt_onE]

theorem isPath_mapPath h {p : List (X.E × Bool)} {a b : X.V}
    (hp : IsPath X.src X.tgt p a b) : IsPath Y.src Y.tgt (mapPath h p) (h.onV a) (h.onV b) := by
  induction p generalizing a with
  | nil => cases hp; exact rfl
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      refine ⟨(germSrc_onE h eb).symm, ?_⟩
      have := ih hrest
      rwa [germTgt_onE]

theorem mapPath_htpy h {a b : X.V} {p q : List (X.E × Bool)}
    (hpq : Htpy X a b p q) :
    Htpy Y (h.onV a) (h.onV b) (mapPath h p) (mapPath h q) := by
  have hstep : ∀ l l' : List (X.E × Bool), Step X a b l l' →
      Step Y (h.onV a) (h.onV b) (mapPath h l) (mapPath h l') := by
    rintro l l' ⟨hl, hl', hc⟩
    refine ⟨isPath_mapPath h hl, isPath_mapPath h hl', ?_⟩
    rcases hc with ⟨p', q', eb, hlEq, hl'Eq⟩ | ⟨p', q', f, hlEq, hl'Eq⟩
    · refine Or.inl ⟨mapPath h p', mapPath h q', (h.onE eb.1, eb.2), ?_, ?_⟩
      · simp [hlEq, mapPath, revGerm]
      · simp_all
    · refine Or.inr ⟨mapPath h p', mapPath h q', h.onF f, ?_, ?_⟩
      · rw [hlEq]
        have hatt : mapPath h (X.att f) = Y.att (h.onF f) := by
          rw [h.att_onF]; rfl
        simp [hatt]
      · simp_all
  induction hpq with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
      rcases hs with hel | hel
      · exact ih.trans (Htpy.of_step (hstep _ _ hel))
      · exact ih.trans (Htpy.of_step (hstep _ _ hel)).symm

/-- The homomorphism induced by a cellular map on fundamental groups. -/
def pi1Map (h : Hom X Y) a : Pi1 X a →* Pi1 Y (h.onV a) where
  toFun := Quotient.map (fun p => ⟨mapPath h p.1, isPath_mapPath h p.2⟩)
    fun _ _ hpq => mapPath_htpy h hpq
  map_one' := Quotient.sound (Htpy.refl [])
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound <;> simp_all

/-- The map induced on fundamental groups by a cellular map is **trivial**: every loop of `X`
becomes null-homotopic in `Y`. -/
def Pi1Trivial h :=
  ∀ a p, IsPath X.src X.tgt p a a →
    Htpy Y (h.onV a) (h.onV a) (mapPath h p) []

end

section
variable {K : Complex2.{u}}

/-! ### Spanning trees of combinatorial two-complexes -/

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
def parent a ha := germTgt K.src K.tgt (T.up a ha)

theorem ht_parent {a : K.V} ha : T.ht (T.parent a ha) + 1 = T.ht a :=
  T.up_ht a ha

theorem isTree_up {a : K.V} ha : T.isTree (T.up a ha).1 :=
  (T.isTree_iff _).2 ⟨a, ha, rfl⟩

open Classical in
/-- The tree path from the root to a vertex. -/
def treePath (T : SpanningTree K) a :=
  if h : a = T.root then [] else
    treePath T (T.parent a h) ++ [revGerm (T.up a h)]
  termination_by T.ht a
  decreasing_by
    have h' := T.ht_parent h
    omega

@[simp] theorem treePath_root : T.treePath T.root = [] := by
  simp [treePath]

theorem treePath_of_ne {a : K.V} ha :
    T.treePath a = T.treePath (T.parent a ha) ++ [revGerm (T.up a ha)] := by
  rw [treePath]
  simp [ha]

/-- The tree path from the root to `a` is an edge path from the root to `a`. -/
theorem treePath_isPath a : IsPath K.src K.tgt (T.treePath a) T.root a := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
      by_cases ha : a = T.root
      · subst ha
        simp
      · have hp := T.ht_parent ha
        have hlt : T.ht (T.parent a ha) < n := by omega
        have hrest := ih _ hlt (T.parent a ha) rfl
        rw [T.treePath_of_ne ha]
        refine isPath_append_iff.mpr ⟨T.parent a ha, hrest, ?_⟩
        have h1 : germSrc K.src K.tgt (revGerm (T.up a ha)) = T.parent a ha := by
          simp [parent]
        have h2 : germTgt K.src K.tgt (revGerm (T.up a ha)) = a := by
          simpa using T.up_src a ha
        exact ⟨h1.symm, by simp [h2]⟩

/-- Every edge of a tree path is a tree edge. -/
theorem isTree_of_mem_treePath a {g : K.E × Bool} (hg : g ∈ T.treePath a) :
    T.isTree g.1 := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a g with
  | _ n ih =>
      by_cases ha : a = T.root
      · subst ha
        simp at hg
      · have hp := T.ht_parent ha
        have hlt : T.ht (T.parent a ha) < n := by omega
        rw [T.treePath_of_ne ha, List.mem_append] at hg
        rcases hg with hg | hg
        · exact ih _ hlt (a := T.parent a ha) hg rfl
        · simp only [List.mem_singleton] at hg
          subst hg
          exact T.isTree_up ha

/-! ### Existence -/

/-- The lengths of edge paths from a fixed vertex. -/
def reach (K : Complex2) r a := {n | ∃ p : List (K.E × Bool),
  p.length = n ∧ IsPath K.src K.tgt p r a}

theorem reach_nonempty (hconn : IsConnected K) r a :
    (reach K r a).Nonempty := by
  obtain ⟨p, hp⟩ := hconn r a
  exact ⟨p.length, p, rfl, hp⟩

/-- **Every connected two-complex has a spanning tree**, rooted at any prescribed vertex. -/
theorem exists_of_isConnected (hconn : IsConnected K) r :
    ∃ T : SpanningTree K, T.root = r := by
  set d : K.V → ℕ := fun a => sInf (reach K r a) with hd
  have hmem : ∀ a, d a ∈ reach K r a := fun a =>
    Nat.sInf_mem (reach_nonempty hconn r a)
  have hle : ∀ (a : K.V) (p : List (K.E × Bool)), IsPath K.src K.tgt p r a → d a ≤ p.length :=
    fun a p hp => Nat.sInf_le ⟨p, rfl, hp⟩
  have hd_root := Nat.le_antisymm (hle r [] rfl) (Nat.zero_le _)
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
    have hgs := hg.1.symm
    have hgt : germTgt K.src K.tgt g = a := by
      have := hg.2
      exact this
    refine ⟨revGerm g, by simpa using hgt, ?_⟩
    have h1 := hle m q hq
    have h2 : d a ≤ d m + 1 := by
      obtain ⟨q', hlen', hq'⟩ := hmem m
      have hpath :=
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

end SpanningTree

end

/-! ### Theorem A over honest combinatorial two-complexes -/
/-! ### Identity and composition of cellular maps -/

/-- The identity cellular map. -/
def Hom.id X : Hom X X where
  onV := _root_.id
  onE := _root_.id
  onF := _root_.id
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun f => by simp

/-- The composition of cellular maps. -/
def Hom.comp {X Y Z : Complex2} (g : Hom Y Z) (h : Hom X Y) : Hom X Z where
  onV := g.onV ∘ h.onV
  onE := g.onE ∘ h.onE
  onF := g.onF ∘ h.onF
  src_onE := fun e => by
    simp [g.src_onE, h.src_onE]
  tgt_onE := fun e => by
    simp [g.tgt_onE, h.tgt_onE]
  base_onF := fun f => by
    simp [g.base_onF, h.base_onF]
  att_onF := fun f => by
    simp [g.att_onF, h.att_onF]

end FiniteChains.Comb
