module

public import RequestProject.OrderPaths
public import RequestProject.Presentations

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.PresModel

section

open Comb
variable {α J : Type u}

/-! ### The poset model of a presentation complex -/
/-! ### Two elementary congruences for edges of an order complex -/

theorem ordPos_congr {P : Type u} [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordPos h = ordPos h' := by
  simp_all

theorem ordNeg_congr {P : Type u} [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordNeg h = ordNeg h' := by
  simp_all

/-! ### The subdivided rose -/

/-- The cells of the subdivided rose: the base vertex, the midpoint of the loop of a generator,
and the two halves of that loop. -/
inductive Rose (α : Type u) : Type u
  | base : Rose α
  | mid (i : α) : Rose α
  | edg (i : α) (b : Bool) : Rose α

namespace Rose

/-- The face order of the subdivided rose. -/
protected def le : Rose α → Rose α → Prop
  | base, base => True
  | base, edg .. => True
  | mid i, mid i' => i = i'
  | mid i, edg i' _ => i = i'
  | edg i b, edg i' b' => i = i' ∧ b = b'
  | _, _ => False

instance : Preorder (Rose α) where
  le := Rose.le
  le_refl x := by
    cases x with
    | base => exact trivial
    | mid i => exact rfl
    | edg i b => exact ⟨rfl, rfl⟩
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [Rose.le]

@[simp] theorem base_le_edg i b : (base : Rose α) ≤ edg i b := trivial

@[simp] theorem mid_le_edg i b : (mid i : Rose α) ≤ edg i b := rfl

end Rose

/-! ### The subdivided attaching circles -/

/-- The four elements of the circle attached to one letter of a relator: the corner in front of
the letter, the midpoint of the letter, and the two halves of the letter. -/
inductive CPos : Type
  | cor : CPos
  | cmid : CPos
  | cedgL : CPos
  | cedgR : CPos
  deriving DecidableEq

/-- The disjoint union of the subdivided attaching circles of the relators with words `w`.  The
element `(j, k, t)` belongs to the circle of the relator `j` at the position `k` of its word;
positions beyond the length of the word carry no relation. -/
def TCirc (_w : J → List (α × Bool)) := J × ℕ × CPos

namespace TCirc

variable (w : J → List (α × Bool))

/-- An element of a circle. -/
def pt (j : J) (k : ℕ) (t : CPos) : TCirc w := (j, k, t)

/-- The cyclic successor of a position of the word of the relator `j`. -/
def csucc j k := (k + 1) % (w j).length

/-- The strict relations of the circles: the corner and the midpoint of a letter lie under its
two halves, and the corner in front of the next letter lies under the right half. -/
protected def lt : TCirc w → TCirc w → Prop
  | (j, k, t), (j', k', t') =>
      j = j' ∧ k' < (w j).length ∧
        ((t = CPos.cor ∧ t' = CPos.cedgL ∧ k = k') ∨
         (t = CPos.cmid ∧ t' = CPos.cedgL ∧ k = k') ∨
         (t = CPos.cmid ∧ t' = CPos.cedgR ∧ k = k') ∨
         (t = CPos.cor ∧ t' = CPos.cedgR ∧ k = csucc w j k'))

/-- The face order of the circles. -/
protected def le x y := x = y ∨ TCirc.lt w x y

theorem lt_left_tag {x y : TCirc w} (h : TCirc.lt w x y) :
    x.2.2 = CPos.cor ∨ x.2.2 = CPos.cmid := by
  obtain ⟨-, -, h⟩ := h
  grind

theorem lt_right_tag {x y : TCirc w} (h : TCirc.lt w x y) :
    y.2.2 = CPos.cedgL ∨ y.2.2 = CPos.cedgR := by
  obtain ⟨-, -, h⟩ := h
  grind

instance : Preorder (TCirc w) where
  le := TCirc.le w
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    rcases hbc with rfl | h2
    · exact Or.inr h1
    exact absurd ((lt_left_tag w h2).elim (fun h => (lt_right_tag w h1).elim
      (fun h' => by simp_all)
      fun h' => by simp_all)
      fun h => (lt_right_tag w h1).elim
      (fun h' => by simp_all)
      fun h' => by simp_all) not_false

/-- The corner of a letter lies under its left half. -/
theorem cor_le_cedgL {j : J} {k : ℕ} (hk : k < (w j).length) :
    pt w j k CPos.cor ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The midpoint of a letter lies under its left half. -/
theorem cmid_le_cedgL {j : J} {k : ℕ} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- The midpoint of a letter lies under its right half. -/
theorem cmid_le_cedgR {j : J} {k : ℕ} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgR :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

/-- The corner in front of the next letter lies under the right half of a letter. -/
theorem cor_csucc_le_cedgR {j : J} {k : ℕ} (hk : k < (w j).length) :
    pt w j (csucc w j k) CPos.cor ≤ pt w j k CPos.cedgR :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

end TCirc

section
variable (w : J → List (α × Bool))

/-! ### The attaching map -/

/-- The attaching map of the circles onto the rose: a corner goes to the base vertex, the
midpoint of a letter to the midpoint of its generator, and the two halves of a letter to the two
halves of the loop of its generator, in the order prescribed by the sign of the letter. -/
def aFun : TCirc w → Rose α
  | (_, _, CPos.cor) => Rose.base
  | (j, k, CPos.cmid) =>
      match (w j)[k]? with
      | some p => Rose.mid p.1
      | none => Rose.base
  | (j, k, CPos.cedgL) =>
      match (w j)[k]? with
      | some p => Rose.edg p.1 (!p.2)
      | none => Rose.base
  | (j, k, CPos.cedgR) =>
      match (w j)[k]? with
      | some p => Rose.edg p.1 p.2
      | none => Rose.base

@[simp] theorem aFun_cor j k : aFun w (j, k, CPos.cor) = Rose.base := rfl

theorem aFun_cmid_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cmid) = Rose.mid p.1 := by
  show (match (w j)[k]? with
    | some p => Rose.mid p.1
    | none => Rose.base) = _
  rw [h]

theorem aFun_cedgL_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgL) = Rose.edg p.1 (!p.2) := by
  show (match (w j)[k]? with
    | some p => Rose.edg p.1 (!p.2)
    | none => Rose.base) = _
  rw [h]

theorem aFun_cedgR_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgR) = Rose.edg p.1 p.2 := by
  show (match (w j)[k]? with
    | some p => Rose.edg p.1 p.2
    | none => Rose.base) = _
  rw [h]

theorem aFun_pt_cmid_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid p.1 := aFun_cmid_of_get w h

theorem aFun_pt_cedgL_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg p.1 (!p.2) := aFun_cedgL_of_get w h

theorem aFun_pt_cedgR_of_get {j : J} {k : ℕ} {p : α × Bool} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg p.1 p.2 := aFun_cedgR_of_get w h

theorem aFun_pt_cor j k : aFun w (TCirc.pt w j k CPos.cor) = Rose.base := rfl

/-- The letter at a valid position, as an element of the word. -/
theorem exists_get_of_lt {j : J} {k : ℕ} (hk : k < (w j).length) :
    ∃ p : α × Bool, (w j)[k]? = some p :=
  ⟨(w j)[k], List.getElem?_eq_getElem hk⟩

theorem aFun_monotone : Monotone (aFun w) := by
  rintro x y (rfl | h)
  · exact le_refl _
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', hcase⟩ := h
  subst hj
  obtain ⟨p, hp⟩ := exists_get_of_lt w hk'
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp_all [aFun_cor, aFun_cedgL_of_get]
  · simp_all [aFun_cmid_of_get, aFun_cedgL_of_get]
  · simp_all [aFun_cmid_of_get, aFun_cedgR_of_get]
  · simp_all [aFun_cor, aFun_cedgR_of_get]

/-- The attaching map as a monotone map. -/
def aHom : TCirc w →o Rose α := ⟨aFun w, aFun_monotone w⟩

/-! ### The model -/

/-- The mapping cylinder of the attaching map: the rose with the attaching circles sitting under
their images. -/
abbrev CylBase := CylP (aHom w)

/-- The circle of the relator `j`, as a subset of the cylinder. -/
def circSet j x :=
  ∃ k t, k < (w j).length ∧ x = cylOuter (aHom w) (TCirc.pt w j k t)

/-- **The poset model of the presentation complex**: the mapping cylinder of the attaching
circles with a cone point added over each circle. -/
def PresPos := ConeAdj (circSet w)

instance : Preorder (PresPos w) := inferInstanceAs (Preorder (ConeAdj (circSet w)))

/-- The rose inside the model. -/
def iRose (x : Rose α) : PresPos w := ConeAdj.inc (cylIn (aHom w) x)

/-- The attaching circles inside the model. -/
def iCirc (x : TCirc w) : PresPos w := ConeAdj.inc (cylOuter (aHom w) x)

/-- The two-cell of the relator `j`. -/
def apexOf (j : J) : PresPos w := ConeAdj.apex j

theorem iRose_monotone : Monotone (iRose w) := fun _ _ h => h

theorem iCirc_monotone : Monotone (iCirc w) := fun _ _ h => h

theorem iRose_aFun_monotone : Monotone fun x => iRose w (aFun w x) :=
  (iRose_monotone w).comp (aFun_monotone w)

/-- The defining relation of the cylinder: a point of a circle lies under its image. -/
theorem iCirc_le_iRose_aFun x : iCirc w x ≤ iRose w (aFun w x) :=
  le_refl (aFun w x)

/-- A point of the circle of `j` lies under the two-cell of `j`. -/
theorem iCirc_le_apexOf {j : J} {k : ℕ} t (hk : k < (w j).length) :
    iCirc w (TCirc.pt w j k t) ≤ apexOf w j :=
  ConeAdj.inc_le_apex_of_mem ⟨k, t, hk, rfl⟩

/-- The base point of the model. -/
def ptBase := iRose w Rose.base

/-! ### The loops of the generators -/

/-- The loop of the generator `i`: the four-edge circuit of its subdivided loop. -/
def genLoop i :=
  [ordPos ((iRose_monotone w) (Rose.base_le_edg i false)),
   ordNeg ((iRose_monotone w) (Rose.mid_le_edg i false)),
   ordPos ((iRose_monotone w) (Rose.mid_le_edg i true)),
   ordNeg ((iRose_monotone w) (Rose.base_le_edg i true))]

theorem isPath_genLoop i :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (genLoop w i)
      (ptBase w) (ptBase w) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of a generator traversed backwards. -/
def genLoopRev i :=
  [ordPos ((iRose_monotone w) (Rose.base_le_edg i true)),
   ordNeg ((iRose_monotone w) (Rose.mid_le_edg i true)),
   ordPos ((iRose_monotone w) (Rose.mid_le_edg i false)),
   ordNeg ((iRose_monotone w) (Rose.base_le_edg i false))]

theorem isPath_genLoopRev i :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (genLoopRev w i)
      (ptBase w) (ptBase w) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of a letter: the loop of its generator, reversed for a negative letter. -/
def letterLoop (p : α × Bool) :=
  if p.2 then genLoop w p.1 else genLoopRev w p.1

/-- The loop read off a word. -/
def wordLoop (l : List (α × Bool)) :=
  l.flatMap (letterLoop w)

@[simp] theorem wordLoop_append l l' :
    wordLoop w (l ++ l') = wordLoop w l ++ wordLoop w l' := by
  simp [wordLoop]

theorem isPath_letterLoop p :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (letterLoop w p)
      (ptBase w) (ptBase w) := by
  obtain ⟨i, b⟩ := p
  cases b with
  | true => exact isPath_genLoop w i
  | false => exact isPath_genLoopRev w i

theorem isPath_wordLoop l :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (wordLoop w l)
      (ptBase w) (ptBase w) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      exact isPath_append_iff.mpr ⟨ptBase w, isPath_letterLoop w p, ih⟩

/-! ### The loops of the attaching circles -/

/-- The four edges of the circle of `j` at the position `k`, as a path of the order complex of
the circles. -/
def segAt j k :=
  if hk : k < (w j).length then
    [ordPos (TCirc.cor_le_cedgL w hk), ordNeg (TCirc.cmid_le_cedgL w hk),
     ordPos (TCirc.cmid_le_cedgR w hk), ordNeg (TCirc.cor_csucc_le_cedgR w hk)]
  else []

/-- The path along the circle of `j` through its first `m` letters. -/
def circPath (j : J) : ℕ → List ((orderCx (TCirc w)).E × Bool)
  | 0 => []
  | m + 1 => circPath j m ++ segAt w j m

/-- The attaching loop of the relator `j`. -/
def circLoop j := circPath w j (w j).length

end

instance rose_partialOrder : PartialOrder (Rose α) :=
  { (inferInstance : Preorder (Rose α)) with
    le_antisymm := by
      intro x y hxy hyx
      change Rose.le x y at hxy
      change Rose.le y x at hyx
      cases x <;> cases y <;> simp_all [Rose.le] }

instance tCirc_partialOrder (w : J → List (α × Bool)) : PartialOrder (TCirc w) :=
  { (inferInstance : Preorder (TCirc w)) with
    le_antisymm := by
      intro x y hxy hyx
      rcases hxy with h | h
      · exact h
      rcases hyx with h' | h'
      · exact h'.symm
      have hl := TCirc.lt_left_tag w h
      have hr := TCirc.lt_right_tag w h'
      grind }

instance presPos_partialOrder (w : J → List (α × Bool)) : PartialOrder (PresPos w) :=
  inferInstanceAs (PartialOrder (ConeAdj (circSet w)))

def roseDimension : Rose α → ℕ
  | Rose.base => 1
  | Rose.mid _ => 1
  | Rose.edg .. => 2

theorem roseDimension_monotone : Monotone (roseDimension (α := α)) := by
  intro x y h
  change Rose.le x y at h
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

theorem roseDimension_strictMono : StrictMono (roseDimension (α := α)) := by
  intro x y h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  change Rose.le x y at hl
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

def circleDimension (w : J → List (α × Bool)) (x : TCirc w) : ℕ := if x.2.1 < (w x.1).length ∧
    (x.2.2 = CPos.cedgL ∨ x.2.2 = CPos.cedgR) then 1 else 0

theorem circleDimension_le_one (w : J → List (α × Bool)) x :
    circleDimension w x ≤ 1 := by
  unfold circleDimension
  split <;> omega

theorem circleDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (circleDimension w) := by
  intro x y h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  change x = y ∨ TCirc.lt w x y at hl
  rcases hl with he | hl
  · simp_all
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk, htags⟩ := hl
  grind [circleDimension]

theorem circleDimension_lt_aFun (w : J → List (α × Bool)) x :
    circleDimension w x < roseDimension (aFun w x) := by
  obtain ⟨j, k, t⟩ := x
  by_cases hk : k < (w j).length
  · obtain ⟨p, hp⟩ := exists_get_of_lt w hk
    cases t <;> simp_all [circleDimension, aFun, roseDimension]
  · have hp : (w j)[k]? = none := List.getElem?_eq_none (by omega)
    cases t <;> simp_all [circleDimension, aFun, roseDimension]

def cylinderDimension (w : J → List (α × Bool)) : CylBase w → ℕ :=
  Sum.elim roseDimension (circleDimension w)

theorem cylinderDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (cylinderDimension w) := by
  intro p q h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact roseDimension_strictMono (lt_of_le_of_ne hl (by
        grind))
    | inr q => exact hl.elim
  | inr p =>
    cases q with
    | inl q =>
      exact (circleDimension_lt_aFun w p).trans_le (roseDimension_monotone hl)
    | inr q =>
      exact circleDimension_strictMono w (lt_of_le_of_ne hl (by
        grind))

def presPosDimension (w : J → List (α × Bool)) : PresPos w → ℕ :=
  Sum.elim (cylinderDimension w) fun _ => 2

theorem presPosDimension_le_two (w : J → List (α × Bool)) p :
    presPosDimension w p ≤ 2 := by
  cases p with
  | inl p =>
    cases p with
    | inl r => cases r <;> simp [presPosDimension, cylinderDimension, roseDimension]
    | inr c => exact (circleDimension_le_one w c).trans (by decide)
  | inr j => exact le_refl _

theorem presPosDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (presPosDimension w) := by
  intro p q h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact cylinderDimension_strictMono w (lt_of_le_of_ne hl (by
        grind))
    | inr j =>
      obtain ⟨r, hr, hpr⟩ := hl
      obtain ⟨k, t, _, he⟩ := hr
      subst r
      have hm := (cylinderDimension_strictMono w).monotone hpr
      have hb := circleDimension_le_one w (TCirc.pt w j k t)
      change cylinderDimension w p < 2
      change cylinderDimension w p ≤ circleDimension w (TCirc.pt w j k t) at hm
      omega
  | inr j =>
    cases q with
    | inl q => exact hl.elim
    | inr k => exact (hn (congrArg Sum.inr hl)).elim

section
variable (w : J → List (α × Bool))

/-! ### The generators of a presentation as loops of the poset model -/
/-! ### The attaching circle as a path -/

theorem isPath_segAt j {k : ℕ} (hk : k < (w j).length) :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (segAt w j k)
      (TCirc.pt w j k CPos.cor) (TCirc.pt w j (TCirc.csucc w j k) CPos.cor) := by
  rw [segAt, dif_pos hk]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isPath_circPath j : ∀ {m : ℕ}, m ≤ (w j).length →
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circPath w j m)
      (TCirc.pt w j 0 CPos.cor) (TCirc.pt w j (m % (w j).length) CPos.cor) := by
  intro m
  induction m with
  | zero =>
      solve_by_elim
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hmod := Nat.mod_eq_of_lt hlt
      have hprev := ih (le_of_lt hlt)
      rw [hmod] at hprev
      exact isPath_append_iff.mpr ⟨_, hprev, isPath_segAt w j hlt⟩

/-- The attaching loop of a relator is a loop at the corner in front of its first letter. -/
theorem isPath_circLoop j :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circLoop w j)
      (TCirc.pt w j 0 CPos.cor) (TCirc.pt w j 0 CPos.cor) := by
  have h := isPath_circPath w j (le_refl (w j).length)
  rwa [Nat.mod_self] at h

/-! ### The attaching circle lies under the two-cell -/

theorem pathIn_mapPath_segAt j {k : ℕ} (hk : k < (w j).length) :
    PathIn (fun x : PresPos w => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (segAt w j k)) := by
  have hcs : TCirc.csucc w j k < (w j).length :=
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le k) hk)
  rw [segAt, dif_pos hk]
  intro e he
  simp only [mapPath, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨g, hg, rfl⟩ := he
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨iCirc_le_apexOf w CPos.cor hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgL hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cmid hk, iCirc_le_apexOf w CPos.cedgR hk⟩
  · exact ⟨iCirc_le_apexOf w CPos.cor hcs, iCirc_le_apexOf w CPos.cedgR hk⟩

theorem pathIn_mapPath_circPath j : ∀ {m : ℕ}, m ≤ (w j).length →
    PathIn (fun x : PresPos w => x ≤ apexOf w j)
      (mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) (circPath w j m)) := by
  intro m
  induction m with
  | zero => intro _; exact pathIn_nil _
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      erw [mapPath_append]
      intro e he
      rcases List.mem_append.1 he with h | h
      · exact ih (le_of_lt hlt) e h
      · exact pathIn_mapPath_segAt w j hlt e h

/-! ### The attaching circle is carried onto the loop of its word -/

theorem mapPath_segAt j {k : ℕ} (hk : k < (w j).length) :
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (segAt w j k)
      = letterLoop w (w j)[k] := by
  have hp := List.getElem?_eq_getElem hk
  have hcor : iRose w (aFun w (TCirc.pt w j k CPos.cor)) = iRose w Rose.base := rfl
  have hcorS : iRose w (aFun w (TCirc.pt w j (TCirc.csucc w j k) CPos.cor))
      = iRose w Rose.base := rfl
  have hmid : iRose w (aFun w (TCirc.pt w j k CPos.cmid))
      = iRose w (Rose.mid (w j)[k].1) := by simp_all [aFun_pt_cmid_of_get]
  have hL : iRose w (aFun w (TCirc.pt w j k CPos.cedgL))
      = iRose w (Rose.edg (w j)[k].1 (!(w j)[k].2)) := by simp_all [aFun_pt_cedgL_of_get]
  have hR : iRose w (aFun w (TCirc.pt w j k CPos.cedgR))
      = iRose w (Rose.edg (w j)[k].1 (w j)[k].2) := by simp_all [aFun_pt_cedgR_of_get]
  rw [segAt, dif_pos hk]
  show [ordPos ((iRose_aFun_monotone w) (TCirc.cor_le_cedgL w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgL w hk)),
      ordPos ((iRose_aFun_monotone w) (TCirc.cmid_le_cedgR w hk)),
      ordNeg ((iRose_aFun_monotone w) (TCirc.cor_csucc_le_cedgR w hk))]
    = letterLoop w (w j)[k]
  rcases hpair : (w j)[k] with ⟨i, b⟩
  rw [hpair] at hmid hL hR
  cases b with
  | true =>
      aesop
  | false =>
      aesop

theorem mapPath_circPath j : ∀ {m : ℕ}, m ≤ (w j).length →
    mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w)) (circPath w j m)
      = wordLoop w ((w j).take m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro hm
      have hlt := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hsplit : (w j).take (m + 1) = (w j).take m ++ [(w j)[m]] := by
        simp
      erw [mapPath_append, ih (le_of_lt hlt), mapPath_segAt w j hlt, hsplit, wordLoop_append]
      simp [wordLoop]

/-! ### The loop of a relator word is null-homotopic in the model -/

theorem htpy_wordLoop_nil j :
    Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w) (wordLoop w (w j)) [] := by
  by_cases h0 : 0 < (w j).length
  case neg =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    rw [hnil]
    exact Htpy.refl _
  case pos =>
  set u : TCirc w := TCirc.pt w j 0 CPos.cor with hu
  have hloop :=
    isPath_circLoop w j
  have hfg := iCirc_le_iRose_aFun w
  -- the image of the attaching circle in the base copy is the loop of the word
  have himg : mapPath (orderCxMap (fun x => iRose w (aFun w x)) (iRose_aFun_monotone w))
      (circLoop w j) = wordLoop w (w j) := by
    have h := mapPath_circPath w j (le_refl (w j).length)
    rwa [List.take_length] at h
  -- the attaching circle itself dies under the cone point of the two-cell
  have hcone :=
    htpy_nil_of_pathIn_le (apexOf w j) (iCirc_le_apexOf w CPos.cor h0)
      (isPath_mapPath (orderCxMap (iCirc w) (iCirc_monotone w)) hloop)
      (pathIn_mapPath_circPath w j (le_refl (w j).length))
  -- the naturality homotopy relates the two images
  have hnat := htpy_loop_mapPath_le (iCirc_monotone w) (iRose_aFun_monotone w) hfg hloop
  rw [himg] at hnat
  have h1 :=
    hcone.congr_append (isPath_ordNeg (hfg u)) (isPath_ordPos (hfg u))
  have h2 := htpy_ordNeg_ordPos (hfg u)
  refine hnat.trans (h1.trans ?_)
  exact h2

/-! ### The comparison homomorphism -/

/-- The class of the loop of a word. -/
def wordClass l :=
  Pi1.mk ⟨wordLoop w l, isPath_wordLoop w l⟩

/-- The class of the loop of a generator. -/
def genClass i :=
  Pi1.mk ⟨genLoop w i, isPath_genLoop w i⟩

theorem wordClass_append l l' :
    wordClass w (l ++ l') = wordClass w l * wordClass w l' := by
  refine Quotient.sound ?_
  simp

theorem wordClass_single_true i : wordClass w [(i, true)] = genClass w i := rfl

theorem wordClass_single_false i : wordClass w [(i, false)] = (genClass w i)⁻¹ := rfl

/-- The homomorphism of the free group into the fundamental group of the model. -/
def alphaFree :=
  FreeGroup.lift (genClass w)

theorem alphaFree_of i : alphaFree w (FreeGroup.of i) = genClass w i := by
  simp [alphaFree]

theorem alphaFree_mk l : alphaFree w (FreeGroup.mk l) = wordClass w l := by
  induction l with
  | nil =>
      rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih, wordClass_append]
      congr 1
      cases b
      · rfl
      · rfl

/-- **The relators die in the model.** -/
theorem alphaFree_relator j : alphaFree w (FreeGroup.mk (w j)) = 1 := by
  rw [alphaFree_mk]
  exact Quotient.sound (htpy_wordLoop_nil w j)

/-! ### The model of a presentation -/

/-- A word representing each relator of the presentation `ρ`. -/
def presWords (ρ : J → FreeGroup α) := fun j => Quot.out (ρ j)

theorem mk_presWords (ρ : J → FreeGroup α) j :
    FreeGroup.mk (presWords ρ j) = ρ j := Quot.out_eq _

variable {G : Type v} [Group G] (gen : α → G)

/-! ### The reading homomorphism of the poset model, and injectivity of the comparison -/
/-! ### The values of letters and words -/

/-- The value of a letter. -/
def letterVal (p : α × Bool) := if p.2 then gen p.1 else (gen p.1)⁻¹

/-- The value of a word. -/
def wordVal l := FreeGroup.lift gen (FreeGroup.mk l)

@[simp] theorem wordVal_nil : wordVal (gen := gen) [] = 1 := by
  simp [wordVal]

theorem wordVal_append l l' :
    wordVal gen (l ++ l') = wordVal gen l * wordVal gen l' := by
  simp [wordVal, FreeGroup.mul_mk]

theorem wordVal_single p : wordVal gen [p] = letterVal gen p := by
  simp [wordVal, letterVal, FreeGroup.lift_mk]

/-! ### The cocycle of the rose -/

/-- The cocycle of the subdivided rose: the generator is read off the second half of its loop. -/
def roseVal : Rose α → Rose α → G
  | Rose.base, Rose.edg i b => if b then (gen i)⁻¹ else 1
  | _, _ => 1

@[simp] theorem roseVal_base_edg i b :
    roseVal gen Rose.base (Rose.edg i b) = if b then (gen i)⁻¹ else 1 := rfl

@[simp] theorem roseVal_mid_edg i i' b :
    roseVal gen (Rose.mid i) (Rose.edg i' b) = 1 := rfl

@[simp] theorem roseVal_self x : roseVal gen x x = 1 := by
  cases x <;> rfl

/-- The cocycle of the rose. -/
def roseCoc : OrdCocycle (Rose α) G where
  val := roseVal gen
  comp := by
    intro a b c hab hbc
    cases b with
    | base =>
        cases a with
        | base => simp
        | mid i => exact hab.elim
        | edg i b => exact hab.elim
    | mid i =>
        cases a with
        | base => exact hab.elim
        | mid i' =>
            have hii : i' = i := hab
            simp_all
        | edg i' b => exact hab.elim
    | edg i bb =>
        cases c with
        | base => exact hbc.elim
        | mid i' => exact hbc.elim
        | edg i' b' =>
            obtain ⟨hi, hb⟩ := hbc
            simp_all

/-- The cocycle of the mapping cylinder: the cocycle of the rose read through the retraction. -/
def cylCoc :=
  (roseCoc gen).comap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))

/-! ### The trivialisation over a two-cell -/

/-- The prefix product of the first `k` letters of the relator `j`. -/
def prefixVal j k := wordVal gen ((w j).take k)

@[simp] theorem prefixVal_zero j : prefixVal w gen j 0 = 1 := by
  simp [prefixVal]

theorem prefixVal_succ j {k : ℕ} (hk : k < (w j).length) :
    prefixVal w gen j (k + 1) = prefixVal w gen j k * letterVal gen (w j)[k] := by
  have hsplit : (w j).take (k + 1) = (w j).take k ++ [(w j)[k]] := by
    simp
  rw [prefixVal, prefixVal, hsplit, wordVal_append, wordVal_single]

/-- The value of the trivialisation at a point of a circle. -/
def trivVal j k t :=
  match t with
  | CPos.cor => (prefixVal w gen j k)⁻¹
  | _ => (roseVal gen Rose.base (aFun w (j, k, CPos.cedgL)))⁻¹ * (prefixVal w gen j k)⁻¹

/-- The trivialisation of the cocycle under the cone point of the relator `j`. -/
def trivFun (_j : J) : CylBase w → G :=
  Sum.elim (fun _ => 1) fun x => trivVal w gen x.1 x.2.1 x.2.2

/-- The prefix product at the cyclic successor of a position: the relator word closes up
because it evaluates to `1`. -/
theorem prefixVal_csucc (hrel : ∀ j : J, wordVal gen (w j) = 1) j {k : ℕ}
    (hk : k < (w j).length) :
    prefixVal w gen j (TCirc.csucc w j k) = prefixVal w gen j (k + 1) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
  · rw [TCirc.csucc, Nat.mod_eq_of_lt hlt]
  · have hlen : (w j).length = k + 1 := heq.symm
    have h0 : TCirc.csucc w j k = 0 := by simp [TCirc.csucc, hlen]
    rw [h0, prefixVal_zero, prefixVal, ← hlen, List.take_length, hrel]

/-- **The trivialisation is parallel for the cocycle**: this is the cocycle identity for a
comparability of the attaching circle and the cone point over it. -/
theorem trivVal_step (hrel : ∀ j : J, wordVal gen (w j) = 1) {x y : TCirc w} (h : x ≤ y) :
    roseVal gen (aFun w x) (aFun w y) * trivVal w gen y.1 y.2.1 y.2.2
      = trivVal w gen x.1 x.2.1 x.2.2 := by
  rcases h with rfl | hlt
  · rw [roseVal_self, one_mul]
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', hcase⟩ := hlt
  subst hj
  obtain ⟨p, hp⟩ := exists_get_of_lt w hk'
  have hL := aFun_cedgL_of_get w hp
  have hR := aFun_cedgR_of_get w hp
  have hM := aFun_cmid_of_get w hp
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- corner ≤ left half
    show roseVal gen (aFun w (j, k, CPos.cor)) (aFun w (j, k, CPos.cedgL))
        * trivVal w gen j k CPos.cedgL = trivVal w gen j k CPos.cor
    show roseVal gen Rose.base (aFun w (j, k, CPos.cedgL))
        * ((roseVal gen Rose.base (aFun w (j, k, CPos.cedgL)))⁻¹
          * (prefixVal w gen j k)⁻¹) = (prefixVal w gen j k)⁻¹
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · -- midpoint ≤ left half
    erw [hM, hL, roseVal_mid_edg, one_mul]
    rfl
  · -- midpoint ≤ right half
    erw [hM, hR, roseVal_mid_edg, one_mul]
    rfl
  · -- the corner in front of the next letter ≤ right half: here the letter is read
    show roseVal gen (aFun w (j, TCirc.csucc w j k', CPos.cor)) (aFun w (j, k', CPos.cedgR))
        * trivVal w gen j k' CPos.cedgR = trivVal w gen j (TCirc.csucc w j k') CPos.cor
    show roseVal gen Rose.base (aFun w (j, k', CPos.cedgR))
        * ((roseVal gen Rose.base (aFun w (j, k', CPos.cedgL)))⁻¹
          * (prefixVal w gen j k')⁻¹) = (prefixVal w gen j (TCirc.csucc w j k'))⁻¹
    rw [prefixVal_csucc w gen hrel j hk', prefixVal_succ w gen j hk', hL, hR,
      roseVal_base_edg, roseVal_base_edg]
    have hpk : (w j)[k'] = p := by
      have := List.getElem?_eq_getElem hk'
      rw [hp] at this
      exact (Option.some.injEq .. ▸ this.symm) ▸ rfl
    rw [hpk, letterVal]
    cases hp2 : p.2 with
    | true => simp [mul_inv_rev]
    | false => simp [mul_inv_rev]

/-- **The cocycle of the model.**  The hypothesis is that every relator word evaluates to `1`,
which is what makes the trivialisation over a two-cell consistent. -/
def presCoc (hrel : ∀ j : J, wordVal gen (w j) = 1) : OrdCocycle (PresPos w) G :=
  (cylCoc w gen).coneAdj (trivFun w gen) (by
    intro t p q hpq hq
    obtain ⟨r, hr, hqr⟩ := hq
    obtain ⟨k0, t0, hk0, rfl⟩ := hr
    -- the elements under a cone point are the points of its circle
    cases q with
    | inl y => exact hqr.elim
    | inr y =>
        cases p with
        | inl x => exact hpq.elim
        | inr x => exact trivVal_step w gen hrel hpq)

/-! ### The reading homomorphism -/

/-- **The reading homomorphism** of the model: the monodromy of the cocycle. -/
def reading hrel :=
  (presCoc w gen hrel).monodromy (ptBase w)

/-- **The reading homomorphism reads the generators.** -/
theorem reading_genClass hrel i :
    reading w gen hrel (genClass w i) = gen i := by
  show (presCoc w gen hrel).readPath (genLoop w i) = gen i
  show roseVal gen Rose.base (Rose.edg i false) *
      ((roseVal gen (Rose.mid i) (Rose.edg i false))⁻¹ *
        (roseVal gen (Rose.mid i) (Rose.edg i true) *
          ((roseVal gen Rose.base (Rose.edg i true))⁻¹ * 1))) = gen i
  simp

end

variable (ρ : J → FreeGroup α) (w : J → List (α × Bool)) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

section

include hw

/-! ### The comparison with the model built on a prescribed choice of relator words -/

/-- **The marked comparison homomorphism** of the presentation `ρ` with the model built on the
prescribed relator words `w`. -/
def alphaHomW : PresGroup ρ →* Pi1 (orderCx (PresPos w)) (ptBase w) :=
  QuotientGroup.lift _ (alphaFree w) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    have h := alphaFree_relator w j
    simp_all)

@[simp] theorem alphaHomW_mk x :
    alphaHomW ρ w hw (QuotientGroup.mk x) = alphaFree w x := rfl

theorem alphaHomW_gen i :
    alphaHomW ρ w hw (QuotientGroup.mk (FreeGroup.of i)) = genClass w i := rfl

/-- The reading homomorphism of the model with values in the presentation group. -/
def readingPresW : Pi1 (orderCx (PresPos w)) (ptBase w) →* PresGroup ρ :=
  reading w (fun i => QuotientGroup.mk (FreeGroup.of i)) (by
    intro j
    have hlift : (FreeGroup.lift fun i : α => QuotientGroup.mk (FreeGroup.of i))
        = QuotientGroup.mk' (relSub ρ) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      simp
    show FreeGroup.lift _ (FreeGroup.mk (w j)) = 1
    rw [hlift, hw]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩)))

theorem readingPresW_alphaHomW x :
    readingPresW ρ w hw (alphaHomW ρ w hw x) = x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
      have key : ((readingPresW ρ w hw).comp (alphaHomW ρ w hw)).comp
          (QuotientGroup.mk' (relSub ρ)) = QuotientGroup.mk' (relSub ρ) := by
        aesop
      exact DFunLike.congr_fun key y

/-- **The presentation group embeds into the fundamental group of the model built on the
prescribed relator words.** -/
theorem alphaHomW_injective : Function.Injective (alphaHomW ρ w hw) :=
  Function.LeftInverse.injective (readingPresW_alphaHomW ρ w hw)

end

/-- The actual presentation reading homomorphism is surjective by its proved marked section. -/
theorem readingPresW_surjective : Function.Surjective (readingPresW ρ w hw) := fun x => ⟨alphaHomW ρ w hw x, readingPresW_alphaHomW ρ w hw x⟩

end

section
variable {α J : Type u} {G : Type v} [Group G] (w : J → List (α × Bool)) (gen : α → G)

/-- The actual cone trivialization at a letter midpoint has the signed prefix value. -/
theorem trivVal_cmid_of_get j k a
    (ha : (w j)[k]? = some a) :
    trivVal w gen j k CPos.cmid =
      (if a.2 then 1 else gen a.1) * (prefixVal w gen j k)⁻¹ := by
  unfold trivVal
  rw [aFun_cedgL_of_get w ha]
  cases a.2 <;> simp

/-- Inverting the actual midpoint trivialization yields the positive prefix or negative-letter Fox prefix. -/
theorem trivVal_cmid_inv_of_get j k a
    (ha : (w j)[k]? = some a) :
    (trivVal w gen j k CPos.cmid)⁻¹ =
      prefixVal w gen j k * (if a.2 then 1 else (gen a.1)⁻¹) := by
  rw [trivVal_cmid_of_get w gen j k a ha, mul_inv_rev, inv_inv]
  cases a.2 <;> simp

end

open Comb in
variable {α J : Type u} {G : Type v} [Group G] (w : J → List (α × Bool)) (gen : α → G)
  (hrel : ∀ j, wordVal gen (w j) = 1) (a : PresPos w) in
/-- The actual lifted cone midpoint reads as its apex reading times the signed word prefix. -/
theorem presUniversal_midpoint_reading j k b
    (hb : (w j)[k]? = some b) p q (hle : p ≤ q)
    (hp : uOrderEnd p = iCirc w (TCirc.pt w j k CPos.cmid))
    (hq : uOrderEnd q = apexOf w j) :
    (presCoc w gen hrel).readVertex a p =
      (presCoc w gen hrel).readVertex a q *
        (prefixVal w gen j k * (if b.2 then 1 else (gen b.1)⁻¹)) := by
  rw [(presCoc w gen hrel).readVertex_lower_of_le a p q hle, hp, hq]
  change (presCoc w gen hrel).readVertex a q * (trivVal w gen j k CPos.cmid)⁻¹ = _
  simp_all [trivVal_cmid_inv_of_get]

section
variable {α J : Type u}

/-- Nonempty attaching-word representatives, using a cancelling pair. -/
def presNonemptyWords ρ (a : α) (j : J) := presWords ρ j ++ [(a, true), (a, false)]

theorem presNonemptyWords_ne_nil ρ (a : α) (j : J) :
    presNonemptyWords ρ a j ≠ [] := by
  simp [presNonemptyWords]

theorem mk_presNonemptyWords ρ (a : α) (j : J) :
    FreeGroup.mk (presNonemptyWords ρ a j) = ρ j := by
  have hc : FreeGroup.mk [(a, true), (a, false)] = 1 := by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    exact mul_inv_cancel _
  rw [presNonemptyWords, ← FreeGroup.mul_mk, hc, mul_one, mk_presWords]

end

open Comb

section
variable {α J : Type u} (w : J → List (α × Bool))

/-- Valid attaching-circle positions are downward closed in the actual circle order. -/
theorem tCirc_valid_down {x y : TCirc w} (hxy : x ≤ y)
    (hy : y.2.1 < (w y.1).length) :
    x.1 = y.1 ∧ x.2.1 < (w y.1).length := by
  change x = y ∨ TCirc.lt w x y at hxy
  rcases hxy with rfl | hxy
  · exact ⟨rfl, hy⟩
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', htags⟩ := hxy
  subst j'
  refine ⟨rfl, ?_⟩
  rcases htags with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
  · exact hk ▸ hk'
  · exact hk ▸ hk'
  · exact hk ▸ hk'
  · rw [hk]
    exact Nat.mod_lt _ (by omega)

/-- The strict old interval below a relator apex consists exactly of its genuine
valid attaching-circle cells; no rose cell lies in that interval. -/
theorem presPos_le_apex_iff j p :
    p ≤ apexOf w j ↔ p = apexOf w j ∨
      ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    cases p with
    | inr j' => exact Or.inl (congrArg Sum.inr h)
    | inl p =>
      obtain ⟨r, ⟨k, t, hk, rfl⟩, hpr⟩ := h
      cases p with
      | inl r => exact hpr.elim
      | inr c =>
        have hc := tCirc_valid_down w hpr hk
        obtain ⟨j', k', t'⟩ := c
        change j' = j ∧ k' < (w j).length at hc
        obtain ⟨rfl, hc⟩ := hc
        exact Or.inr ⟨k', t', hc, rfl⟩
  · rintro (rfl | ⟨k, t, hk, rfl⟩)
    · exact le_refl _
    · exact iCirc_le_apexOf w t hk

theorem presPos_lt_apex_iff j p :
    p < apexOf w j ↔ ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    rcases (presPos_le_apex_iff w j p).mp h.le with he | he
    · simp_all
    · exact he
  · rintro ⟨k, t, hk, rfl⟩
    apply lt_of_le_of_ne (iCirc_le_apexOf w t hk)
    exact Sum.inl_ne_inr

theorem iCirc_strictMono : StrictMono (iCirc w) := by
  solve_by_elim

/-- The only strict circle edges are the four incidences for a valid letter position. -/
theorem tCirc_strict_edge_cases (e : StrictOrdEdge (TCirc w)) :
    ∃ j k, k < (w j).length ∧
      (e.1 = (TCirc.pt w j k CPos.cor, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgR) ∨
       e.1 = (TCirc.pt w j (TCirc.csucc w j k) CPos.cor, TCirc.pt w j k CPos.cedgR)) := by
  rcases e with ⟨⟨⟨j, k, s⟩, ⟨j', k', s'⟩⟩, h⟩
  have hn := ne_of_lt h
  have hl := h.le
  change (j, k, s) = (j', k', s') ∨ TCirc.lt w (j, k, s) (j', k', s') at hl
  rcases hl with he | hl
  · simp_all
  obtain ⟨hj, hk', htags⟩ := hl
  subst j'
  refine ⟨j, k', hk', ?_⟩
  rcases htags with ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩
  · subst s; subst s'; subst k
    exact Or.inl rfl
  · aesop
  · aesop
  · aesop

variable (j : J)

/-- Actual relator apices are maximal vertices in the actual presentation poset. -/
theorem presCone_apex_maximal p (h : apexOf w j ≤ p) : p = apexOf w j := by
  cases p with
  | inl p => exact h.elim
  | inr k => exact congrArg Sum.inr h.symm

/-- A strict actual incidence cannot have an apex as its lower endpoint. -/
theorem presCone_strictEdge_source_ne_apex (e : StrictOrdEdge (PresPos w)) :
    e.val.1 ≠ apexOf w j := by
  intro h
  have ht := presCone_apex_maximal w j e.val.2 (h ▸ e.property.le)
  exact e.property.ne (h.trans ht.symm)

/-- Every actual strict germ leaving an apex is a reversed incoming incidence. -/
theorem presCone_strictGerm_from_apex e
    (h : germSrc (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e = apexOf w j) :
    e.2 = false ∧ e.1.val.2 = apexOf w j := by
  rcases e with ⟨e, b⟩
  cases b with
  | false => exact ⟨rfl, h⟩
  | true => exact (presCone_strictEdge_source_ne_apex w j e h).elim

/-- Every actual strict germ entering an apex is a positive incoming incidence. -/
theorem presCone_strictGerm_to_apex e
    (h : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e = apexOf w j) :
    e.2 = true ∧ e.1.val.2 = apexOf w j := by
  rcases e with ⟨e, b⟩
  cases b with
  | false => exact (presCone_strictEdge_source_ne_apex w j e h).elim
  | true => exact ⟨rfl, h⟩

end

variable {α β γ J K L : Type u}

/-- Literal inclusions of labelled attaching words. This retains positions, including
the chosen subdivisions, and does not choose new word representatives. -/
structure PresWordEmbedding (w : J → List (α × Bool)) (v : K → List (β × Bool)) where
  gen : α ↪ β
  cell : J ↪ K
  word : ∀ j, v (cell j) = (w j).map (fun p => (gen p.1, p.2))

namespace PresWordEmbedding

variable {w : J → List (α × Bool)} {v : K → List (β × Bool)} (h : PresWordEmbedding w v)

def roseMap : Rose α ↪o Rose β where
  toFun
    | .base => .base
    | .mid a => .mid (h.gen a)
    | .edg a b => .edg (h.gen a) b
  inj' := by
    intro x y he <;> grind
  map_rel_iff' := by
    intro x y
    change Rose.le .. ↔ Rose.le x y
    cases x <;> cases y <;> simp [Rose.le, h.gen.injective.eq_iff, Function.Embedding.coeFn_mk]

def circleFun (c : TCirc w) : TCirc v := (h.cell c.1, c.2)

theorem word_length j : (v (h.cell j)).length = (w j).length := by
  simp [h.word]

theorem circleFun_injective : Function.Injective h.circleFun := by
  rintro ⟨j, k, t⟩ ⟨j', k', t'⟩ he
  exact Prod.ext (h.cell.injective (congrArg Prod.fst he)) (congrArg (Prod.snd : K × ℕ × CPos → ℕ × CPos) he)

theorem circleFun_le_iff c d : h.circleFun c ≤ h.circleFun d ↔ c ≤ d := by
  rcases c with ⟨j, k, t⟩
  rcases d with ⟨j', k', t'⟩
  change h.circleFun _ = h.circleFun _ ∨ TCirc.lt v .. ↔
    (j, k, t) = (j', k', t') ∨ TCirc.lt w ..
  grind [h.circleFun_injective.eq_iff, circleFun, TCirc.lt, TCirc.csucc, h.cell.injective.eq_iff, h.word_length]

def circleMap : TCirc w ↪o TCirc v where
  toFun := h.circleFun
  inj' := h.circleFun_injective
  map_rel_iff' := h.circleFun_le_iff ..

theorem attaching_map c : aFun v (h.circleFun c) = h.roseMap (aFun w c) := by
  rcases c with ⟨j, k, t⟩
  have he : (v (h.cell j))[k]? = ((w j)[k]?).map fun p => (h.gen p.1, p.2) := by
    simp [h.word]
  cases t <;> simp only [circleFun, aFun, he] <;>
    cases hg : (w j)[k]? <;> rfl

def posFun : PresPos w → PresPos v
  | .inl (.inl r) => iRose v (h.roseMap r)
  | .inl (.inr c) => iCirc v (h.circleFun c)
  | .inr j => apexOf v (h.cell j)

theorem circle_le_apex_iff c j :
    iCirc w c ≤ apexOf w j ↔ c.1 = j ∧ c.2.1 < (w j).length := by
  constructor
  · intro hc
    rcases (presPos_le_apex_iff w j _).mp hc with he | ⟨k, t, hk, he⟩
    · cases he
    · have he' : c = (j, k, t) := Sum.inr.inj (Sum.inl.inj he)
      simp_all
  · rintro ⟨hj, hk⟩
    rcases c with ⟨j', k, t⟩
    change j' = j at hj
    subst j'
    exact iCirc_le_apexOf w t hk

theorem rose_not_le_apex r j : ¬ iRose w r ≤ apexOf w j := by
  intro hr
  rcases (presPos_le_apex_iff w j _).mp hr with he | ⟨k, t, hk, he⟩ <;> cases he

theorem posFun_injective : Function.Injective h.posFun := by
  intro p q he
  cases p with
  | inr j =>
    cases q with
    | inr k => exact congrArg Sum.inr (h.cell.injective (Sum.inr.inj he))
    | inl q => cases q <;> cases he
  | inl p =>
    cases q with
    | inr k => cases p <;> cases he
    | inl q =>
      cases p with
      | inl r =>
        cases q with
        | inl s => exact congrArg (iRose w) (h.roseMap.injective (Sum.inl.inj (Sum.inl.inj he)))
        | inr c => cases he
      | inr c =>
        cases q with
        | inl r => cases he
        | inr d => exact congrArg (iCirc w) (h.circleFun_injective (Sum.inr.inj (Sum.inl.inj he)))

theorem posFun_le_iff p q : h.posFun p ≤ h.posFun q ↔ p ≤ q := by
  cases p with
  | inr j =>
    cases q with
    | inr k => exact h.cell.injective.eq_iff
    | inl q => cases q <;> rfl
  | inl p =>
    cases q with
    | inr j =>
      cases p with
      | inl r => exact iff_of_false (rose_not_le_apex _ _) (rose_not_le_apex _ _)
      | inr c =>
        change iCirc v (h.circleFun c) ≤ apexOf v (h.cell j) ↔ iCirc w c ≤ apexOf w j
        simp [circle_le_apex_iff, circleFun, h.cell.injective.eq_iff, h.word_length]
    | inl q =>
      cases p with
      | inl r =>
        cases q with
        | inl s => exact h.roseMap.le_iff_le
        | inr c => exact Iff.rfl
      | inr c =>
        cases q with
        | inl r =>
          change aFun v (h.circleFun c) ≤ h.roseMap r ↔ aFun w c ≤ r
          simp [h.attaching_map]
        | inr d => exact h.circleFun_le_iff c d

def posMap : PresPos w ↪o PresPos v where
  toFun := h.posFun
  inj' := h.posFun_injective
  map_rel_iff' := h.posFun_le_iff ..

end PresWordEmbedding

end FiniteChains.PresModel
