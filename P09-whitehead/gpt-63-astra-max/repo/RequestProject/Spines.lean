module

public import RequestProject.Cellulation
public import RequestProject.UniversalChains

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.Collapse

variable {T F : Type*} [DecidableEq T] (inc : F → Finset T)

/-! ### Collapsing the top cells: the spine argument of Lemma 3.2 (ii) -/
/-- Two distinct top cells are adjacent if they share a codimension one face. -/

def Adj t t' := t ≠ t' ∧ ∃ f, t ∈ inc f ∧ t' ∈ inc f

/-- The face `f` is *free* for the set `S` of remaining top cells if `t` is the only
remaining top cell containing it. -/
def IsFree S f t := inc f ∩ S = {t}

/-- `t` admits an elementary collapse in `S`: some face of `t` is free for `S`. -/
def HasFreeFace S t := ∃ f, IsFree inc S f t

/-- A sequence of elementary collapses removing exactly the top cells of `S`. -/
def IsCollapse : List T → Finset T → Prop
  | [], S => S = ∅
  | t :: l, S => t ∈ S ∧ HasFreeFace inc S t ∧ IsCollapse l (S.erase t)

/-- The invariant maintained by the spanning-tree argument: every nonempty subset of the
remaining cells which is closed under adjacency contains a cell with a free face. -/
def Collapsible S :=
  ∀ C : Finset T, C ⊆ S → C.Nonempty → (∀ c ∈ C, ∀ t ∈ S, Adj inc c t → t ∈ C) →
    ∃ c ∈ C, HasFreeFace inc S c

/-- Connectivity of the adjacency graph inside `S`. -/
def Connected (S : Finset T) :=
  ∀ t ∈ S, ∀ t' ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj inc a b) t t'

variable {inc}

/-- A nonempty collapsible set has a cell with a free face. -/
theorem exists_hasFreeFace {S : Finset T} (hS : Collapsible inc S) (hne : S.Nonempty) :
    ∃ t ∈ S, HasFreeFace inc S t :=
  hS S (Finset.Subset.refl S) hne fun _ _ _ ht _ => ht

/-- **Collapsibility is preserved by an elementary collapse.**  This is the step "the face
formerly shared with the parent is free once the parent has been removed": a subset that
becomes closed only after the removal of `t` contains a neighbour of `t`, and the shared
face is free for the smaller set. -/
theorem collapsible_erase (hcard : ∀ f, (inc f).card ≤ 2) {S : Finset T}
    (hS : Collapsible inc S) t : Collapsible inc (S.erase t) := by
  intro C hCS hne hclosed
  by_cases hadj : ∃ c ∈ C, Adj inc c t
  · -- the shared face becomes free
    obtain ⟨c, hcC, hne', f, htf, hcf⟩ := hadj
    refine ⟨c, hcC, f, ?_⟩
    have hsub : ({t, c}) ⊆ inc f := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard2 : ({t, c} : Finset T).card = 2 := by
      rw [Finset.card_pair]
      exact fun hh => hne' hh.symm
    have hfeq :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; exact hcard f)).symm
    have hcS := hCS hcC
    ext z
    simp only [hfeq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    constructor
    · rintro ⟨hz | hz, hzS⟩
      · exact absurd hz hzS.1
      · exact hz
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.mem_erase.1 hcS⟩
  · -- `C` was already closed in `S`, so the invariant applies directly
    push_neg at hadj
    have hCS' := hCS.trans (Finset.erase_subset ..)
    have hclosed' : ∀ c ∈ C, ∀ u ∈ S, Adj inc c u → u ∈ C := by
      intro c hc u huS hcu
      have hut : u ≠ t := by
        rintro rfl
        exact hadj c hc hcu
      exact hclosed c hc u (Finset.mem_erase.2 ⟨hut, huS⟩) hcu
    obtain ⟨c, hcC, f, hf⟩ := hS C hCS' hne hclosed'
    refine ⟨c, hcC, f, ?_⟩
    have hct := (Finset.mem_erase.1 (hCS hcC)).1
    ext z
    constructor
    · intro hz
      simp only [Finset.mem_inter, Finset.mem_erase] at hz
      have := Finset.mem_inter.2 ⟨hz.1, hz.2.2⟩
      rwa [hf] at this
    · intro hz
      simp only [Finset.mem_singleton] at hz
      subst hz
      have hzf : z ∈ inc f ∩ S := by rw [hf]; simp
      simp only [Finset.mem_inter] at hzf
      exact Finset.mem_inter.2 ⟨hzf.1, Finset.mem_erase.2 ⟨hct, hzf.2⟩⟩

/-- **All top cells of a collapsible set can be collapsed away.** -/
theorem exists_isCollapse (hcard : ∀ f, (inc f).card ≤ 2) :
    ∀ n S, S.card = n → Collapsible inc S → ∃ l : List T, IsCollapse inc l S
  | 0, S, hn, _ => ⟨[], Finset.card_eq_zero.1 hn⟩
  | n + 1, S, hn, hS => by
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨t, htS, hfree⟩ := exists_hasFreeFace hS hne
      have hcard' : (S.erase t).card = n := by
        simp_all
      obtain ⟨l, hl⟩ :=
        exists_isCollapse hcard n (S.erase t) hcard' (collapsible_erase hcard hS t)
      exact ⟨t :: l, htS, hfree, hl⟩

/-- A connected set of top cells one of which has a free face is collapsible. -/
theorem collapsible_of_connected {S : Finset T} (hconn : Connected inc S)
    {t₀ : T} (ht₀ : t₀ ∈ S) (hfree : HasFreeFace inc S t₀) : Collapsible inc S := by
  intro C hCS hne hclosed
  obtain ⟨c, hcC⟩ := hne
  have hcS := hCS hcC
  have key : ∀ x, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj inc a b) c x →
      x ∈ C := by
    intro x hx
    induction hx <;> grind
  exact ⟨t₀, key t₀ (hconn c hcS t₀ ht₀), hfree⟩

/-- **The collapse of Lemma 3.2 (ii).**  If every codimension one face lies in at most two
top cells, the adjacency graph of the top cells is connected, and one top cell has a free
face, then all top cells can be removed by elementary collapses. -/
theorem exists_isCollapse_of_connected (hcard : ∀ f, (inc f).card ≤ 2) {S : Finset T}
    (hconn : Connected inc S) {t₀ : T} (ht₀ : t₀ ∈ S) (hfree : HasFreeFace inc S t₀) :
    ∃ l : List T, IsCollapse inc l S :=
  exists_isCollapse hcard S.card S rfl (collapsible_of_connected hconn ht₀ hfree)

end FiniteChains.Collapse

namespace FiniteChains

open Finset

/-! ### Lemma 3.2 (ii) for the explicit model: the three-cubes of `C(L)` collapse away -/

instance : Fintype CubeCoord :=
  ⟨{CubeCoord.free, CubeCoord.pos, CubeCoord.neg}, fun x => by cases x <;> decide⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The three-cubes of `C(L)`: the top cells of the complex. -/
def topCubes (L : ASC V) :=
  univ.filter fun f => IsTri L (freeSet f)

@[simp] theorem mem_topCubes {L : ASC V} {f : Cube V} :
    f ∈ topCubes L ↔ IsTri L (freeSet f) := by
  simp [topCubes]

/-- The codimension one faces used in the collapse of `M`, and the three-cubes containing
each of them: a square `g` lies in its cofaces, and the cut face attached to the truncated
corner cube over a triangle `σ` lies in that cube alone. -/
def spineInc (L : ASC V) : Cube V ⊕ Finset V → Finset (Cube V)
  | Sum.inl g => if (freeSet g).card = 2 then cofaces L g else ∅
  | Sum.inr σ => if IsTri L σ then {posCube σ} else ∅

/-- **Every codimension one face lies in at most two three-cubes.**  For squares this is the
incidence count of Lemma 3.2 ("every square meets exactly two three-cubes, because every
edge of `L` meets two triangles"); a cut face lies in the single cube it truncates. -/
theorem spineInc_card_le_two {L : ASC V}
    (hedge : ∀ e : Finset V, e.card = 2 →
      ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2)
    f : (spineInc L f).card ≤ 2 := by
  cases f with
  | inl g =>
      by_cases hg : (freeSet g).card = 2
      · grind [spineInc, card_cofaces]
      · simp_all [spineInc]
  | inr σ =>
      grind [spineInc]

/-- A move keeps a cube among the three-cubes: it exchanges one free coordinate for
another, so the dimension is unchanged. -/
theorem mem_topCubes_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) : g ∈ topCubes L := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, hgL⟩ := h
  rw [mem_topCubes] at hf ⊢
  refine ⟨hgL, ?_⟩
  -- `freeSet g = insert c' ((freeSet f).erase c)`
  have hset : freeSet g = insert c' ((freeSet f).erase c) := by
    ext v
    simp only [mem_freeSet, Finset.mem_insert, Finset.mem_erase]
    grind
  have hc : c ∈ freeSet f := by simpa using hfc
  have hc' : c' ∉ (freeSet f).erase c := by
    simp_all
  rw [hset, Finset.card_insert_of_notMem hc', Finset.card_erase_of_mem hc, hf.2]

/-- **A move is an adjacency of the collapse**: the two cubes are distinct and share a
square. -/
theorem adj_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) (hg : g ∈ topCubes L) :
    Collapse.Adj (spineInc L) f g := by
  obtain ⟨s, ⟨j, hsj, hfs⟩, ⟨k, hsk, hgs⟩⟩ := h.shares_square
  have hfree : freeSet f = insert j (freeSet s) := by
    simp_all [freeSet_update_free]
  have hjs : j ∉ freeSet s := by simpa using hsj
  have hcard : (freeSet s).card = 2 := by
    have := (mem_topCubes.1 hf).2
    simp_all
  have hne : f ≠ g := by
    obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', -, -, -⟩ := h
    intro hfg
    simp_all
  refine ⟨hne, Sum.inl s, ?_, ?_⟩
  · simp only [spineInc, if_pos hcard]
    exact mem_cofaces.2 ⟨j, hsj, by rw [← hfree]; exact (mem_topCubes.1 hf).1, hfs⟩
  · simp only [spineInc, if_pos hcard]
    refine mem_cofaces.2 ⟨k, hsk, ?_, hgs⟩
    have : freeSet g = insert k (freeSet s) := by simp_all [freeSet_update_free]
    rw [← this]
    exact (mem_topCubes.1 hg).1

/-- **The adjacency graph of the three-cubes of `C(L)` is connected**, in the form required
by the collapse theorem. -/
theorem connected_topCubes {L : ASC V}
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) :
    Collapse.Connected (spineInc L) (topCubes L) := by
  intro f hf g hg
  have hpath :=
    reflTransGen_move hdual hcover (mem_topCubes.1 hf) (mem_topCubes.1 hg)
  -- transport the path to the relation restricted to the three-cubes
  have key : ∀ {a b : Cube V}, Relation.ReflTransGen (Move L) a b → a ∈ topCubes L →
      b ∈ topCubes L ∧ Relation.ReflTransGen
        (fun x y => x ∈ topCubes L ∧ y ∈ topCubes L ∧ Collapse.Adj (spineInc L) x y) a b := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
    | tail hxy hyz ih =>
        obtain ⟨hy, hpath'⟩ := ih
        have hz := mem_topCubes_of_move hyz hy
        exact ⟨hz, hpath'.tail ⟨hy, hz, adj_of_move hyz hy hz⟩⟩
  grind

/-- The cut face of the truncated corner cube over a triangle `σ` is free: that cube is the
only three-cube containing it. -/
theorem hasFreeFace_posCube {L : ASC V} {σ : Finset V} (hσ : IsTri L σ) :
    Collapse.HasFreeFace (spineInc L) (topCubes L) (posCube σ) := by
  refine ⟨Sum.inr σ, ?_⟩
  simp_all [mem_topCubes, freeSet_posCube, Collapse.IsFree, spineInc]

/-- **Lemma 3.2 (ii) in the explicit model.**  For a simplicial complex `L` each of whose
edges lies in at most two triangles, whose dual graph is connected and each of whose
vertices lies in a triangle, all three-cubes of the truncated complex
`M = C(L) ∖ (neighbourhood of the corner)` can be removed by elementary collapses: the
spanning-tree argument of the paper is carried out, and `M` collapses onto a
two-dimensional spine. -/
theorem exists_spine_collapse {L : ASC V}
    (hedge : ∀ e : Finset V, e.card = 2 →
      ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l : List (Cube V), Collapse.IsCollapse (spineInc L) l (topCubes L) := by
  refine Collapse.exists_isCollapse_of_connected (spineInc_card_le_two hedge)
    (connected_topCubes hdual hcover) ?_ (hasFreeFace_posCube hσ₀)
  simpa

/-! ### The incidence hypothesis from the closed surface condition -/

/-- If every edge of `L` lies in exactly two triangles, then the incidence hypothesis of the
collapse holds: an edge is enlarged to a triangle by at most two vertices.  (An `e` which is
not a face of `L` is enlarged by none.) -/
theorem hedge_of_edgeInTwoTriangles {L : ASC V} (h : ASC.EdgeInTwoTriangles L)
    e (he : e.card = 2) :
    ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2 := by
  by_cases hef : e ∈ L.faces
  · obtain ⟨v₁, v₂, -, -, -, huniq⟩ := h e hef he
    refine le_trans (Finset.card_le_card (?_ : _ ⊆ ({v₁, v₂} : Finset V))) (by
      grind)
    grind
  · have : ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 ?_
      intro j _ hcon
      exact hef (L.down_closed hcon (Finset.subset_insert ..))
    rw [this]
    simp

/-- **The collapse of Lemma 3.2 (ii) for a closed surface `L`.**  This is
`FiniteChains.exists_spine_collapse` with the incidence hypothesis replaced by the closed
surface condition itself. -/
theorem exists_spine_collapse_of_surface {L : ASC V} (hsurf : ASC.EdgeInTwoTriangles L)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l : List (Cube V), Collapse.IsCollapse (spineInc L) l (topCubes L) :=
  exists_spine_collapse (hedge_of_edgeInTwoTriangles hsurf) hdual hcover hσ₀

end FiniteChains

namespace FiniteChains.CollapseChain

variable {T F R : Type*} [Ring R]

/-! ### The chain map induced by a collapse -/

/-- The Whitehead retraction of an elementary collapse removing the top cell `t` across its
free face `f`: subtract the multiple of the boundary `d t` which kills the `f`-coordinate. -/
def retr (d : T → F → R) t f (x : F → R) :=
  fun g => x g - x f * Ring.inverse (d t f) * d t g

/-- The chain map of a sequence of elementary collapses: the composite of the retractions of
its steps, each step being recorded as the removed top cell together with the face it is
collapsed across. -/
def cmap (d : T → F → R) : List (T × F) → (F → R) → (F → R)
  | [], x => x
  | (t, f) :: l, x => cmap d l (retr d t f x)

/-- The hypotheses under which a list of (top cell, face) pairs is a sequence of elementary
collapses on the chain level: the face is a *unit* face of the cell it is collapsed across,
and it is *free*, i.e. no cell removed later meets it. -/
def IsChainCollapse (d : T → F → R) : List (T × F) → Prop
  | [] => True
  | (t, f) :: l => IsUnit (d t f) ∧ (∀ p ∈ l, d p.1 f = 0) ∧ IsChainCollapse d l

variable {d : T → F → R}

@[simp] theorem retr_zero t f : retr d t f 0 = 0 := by
  funext g; simp [retr]

theorem retr_add t f x y :
    retr d t f (x + y) = retr d t f x + retr d t f y := by
  funext g
  simp only [retr, Pi.add_apply, add_mul]
  abel

theorem retr_leftMul a t f x :
    retr d t f (fun g => a * x g) = fun g => a * retr d t f x g := by
  funext g
  simp [retr, mul_sub, mul_assoc]

@[simp] theorem cmap_zero l : cmap d l 0 = 0 := by
  induction l <;> simp_all [cmap]

theorem cmap_add l x y :
    cmap d l (x + y) = cmap d l x + cmap d l y := by
  induction l generalizing x y <;> simp_all [cmap, retr_add]

theorem cmap_leftMul l a x :
    cmap d l (fun g => a * x g) = fun g => a * cmap d l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      show cmap d l (retr d t f fun g => a * x g) = fun g => a * cmap d l (retr d t f x) g
      simp_all [retr_leftMul]

/-- The retraction of an elementary collapse kills the boundary of the cell it removes. -/
theorem retr_self {t : T} {f : F} (h : IsUnit (d t f)) : retr d t f (d t) = 0 := by
  funext g
  simp_all [retr, Ring.mul_inverse_cancel]

/-- The retraction of an elementary collapse fixes the boundary of a cell which does not
meet the face it is collapsed across. -/
theorem retr_of_notMem {t t' : T} {f : F} (h : d t' f = 0) : retr d t f (d t') = d t' := by
  funext g; simp_all [retr]

/-- **The chain map of a collapse kills the boundary of every collapsed cell.** -/
theorem cmap_bdry_eq_zero {l : List (T × F)} (hl : IsChainCollapse d l) :
    ∀ p ∈ l, cmap d l (d p.1) = 0 := by
  induction l with
  | nil => intro p hp; exact absurd hp List.not_mem_nil
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      obtain ⟨hunit, hfree, hrest⟩ := hl
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hrl
      · show cmap d l (retr d t f (d t)) = 0
        rw [retr_self hunit, cmap_zero]
      · show cmap d l (retr d t f (d r.1)) = 0
        rw [retr_of_notMem (hfree r hrl)]
        exact ih hrest r hrl

/-- The chain map of a collapse, applied to a combination of boundaries of top cells. -/
theorem cmap_sum l [DecidableEq T] s (c : T → R) :
    cmap d l (fun g => ∑ t ∈ s, c t * d t g) = fun g => ∑ t ∈ s, c t * cmap d l (d t) g := by
  induction s using Finset.induction with
  | empty =>
      have hz : (fun g => ∑ t ∈ (∅ : Finset T), c t * d t g) = (0 : F → R) := rfl
      simp_all
  | insert t s ht ih =>
      have hsplit : (fun g => ∑ u ∈ insert t s, c u * d u g)
          = (fun g => c t * d t g) + (fun g => ∑ u ∈ s, c u * d u g) := by
        aesop
      rw [hsplit, cmap_add, cmap_leftMul, ih]
      funext g <;> simp_all

/-- **The chain map of a collapse kills every combination of boundaries of collapsed
cells.** -/
theorem cmap_sum_eq_zero {l : List (T × F)} (hl : IsChainCollapse d l) [DecidableEq T]
    s (c : T → R) (hs : ∀ t ∈ s, ∃ f, (t, f) ∈ l) :
    cmap d l (fun g => ∑ t ∈ s, c t * d t g) = 0 := by
  rw [cmap_sum]
  funext g
  refine Finset.sum_eq_zero fun t htt => ?_
  obtain ⟨f, hf⟩ := hs t htt
  simp [cmap_bdry_eq_zero hl (t, f) hf]

/-- **The chain map of a collapse fixes the chains of the spine**: a chain which already
vanishes on every collapsed face is left unchanged. -/
theorem cmap_of_forall_eq_zero {l : List (T × F)} x (hx : ∀ p ∈ l, x p.2 = 0) :
    cmap d l x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
      obtain ⟨t, f⟩ := p
      have hf := hx (t, f) List.mem_cons_self
      have hretr : retr d t f x = x := by
        funext g; simp [retr, hf]
      show cmap d l (retr d t f x) = x
      rw [hretr]
      exact ih x fun q hq => hx q (List.mem_cons_of_mem _ hq)

/-- **A boundary collapses to the zero chain of the spine.**  If every top cell is collapsed
away, then the cellular chain obtained from a boundary is zero: this is the step "in a
two-complex a homologically zero two-cycle is the zero cellular chain". -/
theorem cmap_eq_zero_of_isBoundary {l : List (T × F)} (hl : IsChainCollapse d l)
    [DecidableEq T] {s : Finset T} {c : T → R} (hs : ∀ t ∈ s, ∃ f, (t, f) ∈ l)
    {x : F → R} (hx : ∀ g, x g = ∑ t ∈ s, c t * d t g) :
    cmap d l x = 0 := by
  have hxe := funext hx
  rw [hxe]
  exact cmap_sum_eq_zero hl s c hs

end FiniteChains.CollapseChain

namespace FiniteChains

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-! ### Lemma 3.3 (iii) in the form used by the capping argument: the cut surface is the zero chain of the spine -/

/-- The cellular boundary of the three-cube `t` in the truncated complex, as a coefficient
function on the codimension one faces used by the collapse (squares and cut cells). -/
def cubeBdry (t : Cube V) :=
  Sum.elim (fun g => bdry (fun f => if f = t then 1 else 0) g)
    fun τ => cutSign τ * (if posCube τ = t then 1 else 0)

theorem cubeBdry_inl (t g : Cube V) :
    cubeBdry t (Sum.inl g)
      = ∑ j ∈ univ.filter fun j => g j ≠ CubeCoord.free,
          incid g j * (if Function.update g j CubeCoord.free = t then 1 else 0) := rfl

theorem cubeBdry_inr t (τ : Finset V) :
    cubeBdry t (Sum.inr τ) = cutSign τ * (if posCube τ = t then 1 else 0) := rfl

omit [Fintype V] [LinearOrder V] in
/-- Freeing a coordinate of a square determines that coordinate: distinct coordinates give
distinct cubes above it. -/
theorem update_free_injective {g : Cube V} {j k : V} (hj : g j ≠ CubeCoord.free)
    (h : Function.update g j CubeCoord.free = Function.update g k CubeCoord.free) : j = k := by
  by_contra hjk
  have hval := congrFun h j
  simp_all

omit [DecidableEq V] in
/-- The incidence number of a cube with a codimension one face is a unit. -/
theorem incid_eq_unit {g : Cube V} {j : V} (hj : g j ≠ CubeCoord.free) :
    incid g j = 1 ∨ incid g j = -1 := by
  have hs : (g j).sgn = 1 ∨ (g j).sgn = -1 := by
    rcases h : g j with _ | _ | _
    · exact absurd h hj
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases Nat.even_or_odd ((freeSet g).filter fun i => i < j).card with he | ho
  · simp_all [incid, he.neg_one_pow]
  · rw [incid, ho.neg_one_pow]
    grind

/-- **The boundary of a three-cube on a square face is `±1` when the cube lies above that
face.** -/
theorem cubeBdry_inl_eq_unit {L : ASC V} {g t : Cube V} (ht : t ∈ cofaces L g) :
    cubeBdry t (Sum.inl g) = 1 ∨ cubeBdry t (Sum.inl g) = -1 := by
  obtain ⟨j, hj, -, rfl⟩ := mem_cofaces.1 ht
  have hmem : j ∈ univ.filter fun k => g k ≠ CubeCoord.free := by simp [hj]
  rw [cubeBdry_inl, Finset.sum_eq_single j]
  · simpa using incid_eq_unit hj
  · intro k hk hkj
    have hk' : g k ≠ CubeCoord.free := by simpa using hk
    rw [if_neg, mul_zero]
    intro hcon
    exact hkj (update_free_injective hk' hcon)
  · simp_all

/-- **A three-cube not lying above a square has zero boundary coefficient there.** -/
theorem cubeBdry_inl_eq_zero {L : ASC V} {g t : Cube V} (htop : t ∈ topCubes L)
    (ht : t ∉ cofaces L g) : cubeBdry t (Sum.inl g) = 0 := by
  rw [cubeBdry_inl]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : g j ≠ CubeCoord.free := by simpa using hj
  rw [if_neg, mul_zero]
  intro hcon
  refine ht (mem_cofaces.2 ⟨j, hj', ?_, hcon.symm⟩)
  have hfree : freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rw [← hfree, hcon]
  exact (mem_topCubes.1 htop).1

/-- **The boundary of the truncated corner cube over a triangle on its cut face is `-1`.** -/
theorem cubeBdry_inr_eq_neg_one {τ : Finset V} (hτ : τ.card = 3) :
    cubeBdry (posCube τ) (Sum.inr τ) = -1 := by
  simp_all [cubeBdry_inr, cutSign]

/-- A three-cube other than the truncated corner cube over `τ` has zero coefficient on the
cut face of `τ`. -/
theorem cubeBdry_inr_eq_zero {t : Cube V} {τ : Finset V} (h : t ≠ posCube τ) :
    cubeBdry t (Sum.inr τ) = 0 := by
  rw [cubeBdry_inr, if_neg (Ne.symm h), mul_zero]

/-! ### From a combinatorial collapse to a chain collapse -/

/-- A collapse removes every cell of the collapsed set. -/
theorem Collapse.mem_list_of_isCollapse {T F : Type*} [DecidableEq T] {inc : F → Finset T}
    {l : List T} {S : Finset T} (h : Collapse.IsCollapse inc l S) : ∀ t ∈ S, t ∈ l := by
  induction l generalizing S with
  | nil =>
      intro t ht
      rw [show S = ∅ from h] at ht
      assumption
  | cons u l ih =>
      obtain ⟨huS, -, hrest⟩ := h
      intro t ht
      by_cases htu : t = u
      · exact htu ▸ List.mem_cons_self
      · aesop

/-! ### The boundary of a three-chain, cell by cell -/

/-- The boundary of a three-chain of the truncated complex, written as the combination of the
boundaries of its three-cubes. -/
theorem bdryT_eq_sum {c : Cube V → ℤ} {S : Finset (Cube V)} (hc : ∀ t, c t ≠ 0 → t ∈ S)
    f :
    Sum.elim (bdryT (c, 0)).1 (bdryT (c, 0)).2 f = ∑ t ∈ S, c t * cubeBdry t f := by
  cases f with
  | inl g =>
      show bdry c g = _
      rw [bdry]
      have hswap : ∑ t ∈ S, c t * cubeBdry t (Sum.inl g)
          = ∑ j ∈ univ.filter fun j => g j ≠ CubeCoord.free,
              incid g j * c (Function.update g j CubeCoord.free) := by
        simp only [cubeBdry_inl, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ∀ t ∈ S, c t * (incid g j * if Function.update g j CubeCoord.free = t then 1
            else 0) = if t = Function.update g j CubeCoord.free then
              c t * incid g j else 0 := by
          intro t _
          by_cases htj : t = Function.update g j CubeCoord.free
          · subst htj; simp
          · rw [if_neg htj, if_neg fun hcon => htj hcon.symm, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        by_cases hmem : Function.update g j CubeCoord.free ∈ S
        · rw [if_pos hmem, mul_comm]
        · rw [if_neg hmem]
          have : c (Function.update g j CubeCoord.free) = 0 := by
            by_contra hcon
            exact hmem (hc _ hcon)
          rw [this, mul_zero]
      rw [hswap]
  | inr τ =>
      show cutSign τ * c (posCube τ) + simpBdry 0 τ = _
      have hz : simpBdry 0 τ = 0 := by simp [simpBdry]
      rw [hz, add_zero]
      have : ∀ t ∈ S, c t * cubeBdry t (Sum.inr τ)
          = if t = posCube τ then cutSign τ * c t else 0 := by
        intro t _
        rw [cubeBdry_inr]
        by_cases htp : t = posCube τ
        · subst htp; ring_nf; simp
        · rw [if_neg fun hcon => htp hcon.symm, if_neg htp, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl this,
        Finset.sum_ite_eq']
      by_cases hmem : posCube τ ∈ S
      · rw [if_pos hmem]
      · rw [if_neg hmem]
        have : c (posCube τ) = 0 := by
          by_contra hcon
          exact hmem (hc _ hcon)
        rw [this, mul_zero]

/-! ### Lemma 3.3 (iii) after the collapse -/

/-- **The cut surface collapses to the zero chain.**  Let `o` be the fundamental cycle of an
oriented triangulated closed surface `L`, so that the cut surface of the truncated complex
`M = C(L) ∖ (neighbourhood of the corner)` carries the cycle `-o` on its cut cells.  Then
after the collapse of all three-cubes of `M` — the collapse of Lemma 3.3 (ii) — the cellular
chain of the cut surface is zero.  This is Lemma 3.3 (iii) in the form used by the capping
argument of (B3): the image of `[Σ_q]` in the two-dimensional spine is the zero chain. -/
theorem cutSurface_cmap_eq_zero {L : ASC V} {o : Finset V → ℤ} (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ : Finset V, σ.card ≠ 3 → o σ = 0)
    (hfaces : ∀ σ : Finset V, σ ∉ L.faces → o σ = 0)
    {l : List (Cube V)} (hl : Collapse.IsCollapse (spineInc L) l (topCubes L))
    {lp : List (Cube V × (Cube V ⊕ Finset V))} (hmap : lp.map Prod.fst = l)
    (hchain : CollapseChain.IsChainCollapse cubeBdry lp) :
    CollapseChain.cmap cubeBdry lp (Sum.elim 0 fun τ => -o τ) = 0 := by
  have hc : ∀ t : Cube V, cubeChain o t ≠ 0 → t ∈ topCubes L := by
    intro t ht
    rw [mem_topCubes]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      exact ht (by simp [cubeChain, hfaces _ hcon])
    · by_contra hcon
      exact ht (by simp [cubeChain, hsupp _ hcon])
  have hx : ∀ f : Cube V ⊕ Finset V,
      Sum.elim (0 : Cube V → ℤ) (fun τ => -o τ) f
        = ∑ t ∈ topCubes L, cubeChain o t * cubeBdry t f := by
    intro f
    rw [← bdryT_eq_sum hc f, cutSurface_isBoundary hcyc hsupp]
    cases f with
    | inl g => rfl
    | inr τ => rfl
  have hsub : ∀ t ∈ topCubes L, ∃ f, (t, f) ∈ lp := by
    intro t ht
    have htl := Collapse.mem_list_of_isCollapse hl t ht
    rw [← hmap] at htl
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 htl
    exact ⟨p.2, by rw [← hp1]; exact hp⟩
  exact CollapseChain.cmap_eq_zero_of_isBoundary hchain hsub hx

end FiniteChains

namespace FiniteChains.Collapse

variable {T F : Type*} [DecidableEq T] (inc : F → Finset T)

/-! Chosen free faces of geometric collapses, retained alongside their chain retractions. -/

/-- Each pair records the actual free face at the time its top cell is removed. -/
def IsPairCollapse : List (T × F) → Finset T → Prop
  | [], S => S = ∅
  | (t, f) :: lp, S => t ∈ S ∧ IsFree inc S f t ∧ IsPairCollapse lp (S.erase t)

variable {inc}

/-- The actual top cells left after deleting a prefix of recorded cell pairs. -/
def remainingTops : Finset T → List (T × F) → Finset T
  | S, [] => S
  | S, p :: lp => remainingTops (S.erase p.1) lp

theorem mem_remainingTops S (lp : List (T × F)) t :
    t ∈ remainingTops S lp ↔ t ∈ S ∧ t ∉ lp.map Prod.fst := by
  induction lp generalizing S with
  | nil => simp [remainingTops]
  | cons p lp ih =>
    grind [remainingTops]

theorem IsPairCollapse.suffix {left right : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc (left ++ right) S) :
    IsPairCollapse inc right (remainingTops S left) := by
  induction left generalizing S with
  | nil => exact h
  | cons p left ih => exact ih h.2.2

theorem IsPairCollapse.top_mem {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {p : T × F} (hp : p ∈ lp) : p.1 ∈ S := by
  induction lp generalizing S with
  | nil => simp at hp
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact Finset.mem_of_mem_erase (ih h.2.2 hp)

theorem IsPairCollapse.map_fst {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) : IsCollapse inc (lp.map Prod.fst) S := by
  induction lp generalizing S with
  | nil => exact h
  | cons p lp ih => exact ⟨h.1, ⟨p.2, h.2.1⟩, ih h.2.2⟩

theorem IsPairCollapse.pair_inc {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {p : T × F} (hp : p ∈ lp) : p.1 ∈ inc p.2 := by
  induction lp generalizing S with
  | nil => simp at hp
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · have hm : p.1 ∈ inc p.2 ∩ S := by
        rw [h.2.1]
        exact Finset.mem_singleton_self _
      simp_all
    · exact ih h.2.2 hp

/-- No later top cell meets the face deleted by the first elementary collapse. -/
theorem IsPairCollapse.later_top_not_inc {t : T} {f : F} {lp : List (T × F)}
    {S : Finset T} (h : IsPairCollapse inc ((t, f) :: lp) S)
    {p : T × F} (hp : p ∈ lp) : p.1 ∉ inc f := by
  intro hi
  have hs := h.2.2.top_mem hp
  have hm := Finset.mem_inter.mpr ⟨hi, Finset.mem_of_mem_erase hs⟩
  rw [h.2.1] at hm
  simp_all

/-- Earlier deleted faces never occur on the boundary of any later top cell. -/
theorem IsPairCollapse.prefix_faces_avoid_suffix_tops {left right : List (T × F)}
    {S : Finset T} (h : IsPairCollapse inc (left ++ right) S)
    {p r : T × F} (hp : p ∈ left) (hr : r ∈ right) : r.1 ∉ inc p.2 := by
  induction left generalizing S with
  | nil => simp at hp
  | cons a left ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.later_top_not_inc (List.mem_append.mpr (Or.inr hr))
    · exact ih h.2.2 hp

theorem IsPairCollapse.covers {lp : List (T × F)} {S : Finset T}
    (h : IsPairCollapse inc lp S) {t : T} (ht : t ∈ S) : ∃ f, (t, f) ∈ lp := by
  have hm := mem_list_of_isCollapse h.map_fst t ht
  simp_all

/-- Choose the free faces without losing their geometric certificates. -/
theorem exists_pairCollapse {l : List T} {S : Finset T} (h : IsCollapse inc l S) :
    ∃ lp : List (T × F), lp.map Prod.fst = l ∧ IsPairCollapse inc lp S := by
  induction l generalizing S with
  | nil => exact ⟨[], rfl, h⟩
  | cons t l ih =>
    obtain ⟨ht, ⟨f, hf⟩, hr⟩ := h
    obtain ⟨lp, hm, hp⟩ := ih hr
    exact ⟨(t, f) :: lp, by simp [hm], ht, hf, hp⟩

/-- A genuine free-face collapse is also an oriented chain collapse whenever the
differential has unit incidences and vanishes outside actual face incidences. -/
theorem IsPairCollapse.chainCollapse {R : Type*} [Ring R]
    {d : T → F → R} {tops S : Finset T} {lp : List (T × F)}
    (hunit : ∀ t ∈ tops, ∀ f, t ∈ inc f → IsUnit (d t f))
    (hzero : ∀ t ∈ tops, ∀ f, t ∉ inc f → d t f = 0)
    (hS : S ⊆ tops) (h : IsPairCollapse inc lp S) : CollapseChain.IsChainCollapse d lp := by
  induction lp generalizing S with
  | nil => trivial
  | cons p lp ih =>
    have hpinc : p.1 ∈ inc p.2 := by
      have hm : p.1 ∈ inc p.2 ∩ S := by
        rw [h.2.1]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hm).1
    refine ⟨hunit p.1 (hS h.1) p.2 hpinc, ?_,
      ih (fun t ht => hS (Finset.mem_of_mem_erase ht)) h.2.2⟩
    intro q hq
    have hqS := h.2.2.top_mem hq
    apply hzero q.1 (hS (Finset.mem_of_mem_erase hqS)) p.2
    intro hqi
    have hqt : q.1 = p.1 := by
      have hm :=
        Finset.mem_inter.mpr ⟨hqi, Finset.mem_of_mem_erase hqS⟩
      rw [h.2.1] at hm
      exact Finset.mem_singleton.mp hm
    exact (Finset.mem_erase.mp hqS).1 hqt

end FiniteChains.Collapse

namespace FiniteChains

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Both geometric and chain certificates for the very same chosen cubical collapse. -/
theorem exists_geometric_chainCollapse {L : ASC V} {l : List (Cube V)}
    {S : Finset (Cube V)} (hS : S ⊆ topCubes L)
    (h : Collapse.IsCollapse (spineInc L) l S) :
    ∃ lp : List (Cube V × (Cube V ⊕ Finset V)), lp.map Prod.fst = l ∧
      Collapse.IsPairCollapse (spineInc L) lp S ∧
      CollapseChain.IsChainCollapse cubeBdry lp := by
  obtain ⟨lp, hm, hp⟩ := Collapse.exists_pairCollapse h
  refine ⟨lp, hm, hp, hp.chainCollapse ?_ ?_ hS⟩
  · intro t ht f htf
    cases f with
    | inl g =>
      by_cases hg : (freeSet g).card = 2
      · rw [spineInc, if_pos hg] at htf
        rcases cubeBdry_inl_eq_unit htf with h | h <;> rw [h] <;> simp
      · simp [spineInc, hg] at htf
    | inr σ =>
      by_cases hσ : IsTri L σ
      · rw [spineInc, if_pos hσ, Finset.mem_singleton] at htf
        subst t
        rw [cubeBdry_inr_eq_neg_one hσ.2]
        simp
      · simp [spineInc, hσ] at htf
  · intro t ht f htf
    cases f with
    | inl g =>
      apply cubeBdry_inl_eq_zero ht
      intro hg
      have hcard : (freeSet g).card = 2 := by
        obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hg
        have hfree : freeSet t = insert j (freeSet g) := by
          rw [he]
          exact freeSet_update_free g j
        have htop := (mem_topCubes.mp ht).2
        rw [hfree, Finset.card_insert_of_notMem (by simpa [mem_freeSet] using hj)] at htop
        omega
      exact htf (by simpa [spineInc, hcard] using hg)
    | inr σ =>
      apply cubeBdry_inr_eq_zero
      intro he
      have hσ : IsTri L σ := by simpa [he] using mem_topCubes.mp ht
      exact htf (by simp [spineInc, hσ, he])

/-! Positive corner cubes may always be collapsed across their own cut facets. -/

def preferCutFace (p : Cube V × (Cube V ⊕ Finset V)) :
    Cube V × (Cube V ⊕ Finset V) := if p.1 = posCube (freeSet p.1) then (p.1, Sum.inr (freeSet p.1)) else p

def preferCutFaces (lp : List (Cube V × (Cube V ⊕ Finset V))) :=
  lp.map preferCutFace

section

omit [LinearOrder V]

theorem preferCutFaces_positive_pair {lp : List (Cube V × (Cube V ⊕ Finset V))}
    {p : Cube V × (Cube V ⊕ Finset V)} (hp : p ∈ preferCutFaces lp)
    (hpos : p.1 = posCube (freeSet p.1)) : p.2 = Sum.inr (freeSet p.1) := by
  obtain ⟨r, _, he⟩ := List.mem_map.mp hp
  grind [preferCutFace, Collapse.IsPairCollapse]

theorem preferCutFaces_isPairCollapse {L : ASC V}
    {lp : List (Cube V × (Cube V ⊕ Finset V))} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    Collapse.IsPairCollapse (spineInc L) (preferCutFaces lp) S := by
  induction lp generalizing S with
  | nil => exact h
  | cons p lp ih =>
    have ht := mem_topCubes.mp (hS h.1)
    have hrest := ih (fun t ht => hS (Finset.mem_of_mem_erase ht)) h.2.2
    by_cases hp : p.1 = posCube (freeSet p.1)
    · simp only [preferCutFaces, List.map_cons, preferCutFace, if_pos hp]
      refine ⟨h.1, ?_, hrest⟩
      change spineInc L (Sum.inr (freeSet p.1)) ∩ S = {p.1}
      rw [spineInc, if_pos ht, ← hp]
      exact Finset.singleton_inter_of_mem h.1
    · simpa [Collapse.IsPairCollapse,preferCutFaces, List.map_cons, preferCutFace, if_neg hp] using
        And.intro h.1 (And.intro h.2.1 hrest)

end

/-- The oriented chain certificate is determined by the actual free-face incidences. -/
theorem spine_pair_chainCollapse {L : ASC V}
    {lp : List (Cube V × (Cube V ⊕ Finset V))} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    CollapseChain.IsChainCollapse cubeBdry lp := by
  apply h.chainCollapse ?_ ?_ hS
  · intro t ht f htf
    cases f with
    | inl g =>
      by_cases hg : (freeSet g).card = 2
      · rw [spineInc, if_pos hg] at htf
        rcases cubeBdry_inl_eq_unit htf with hh | hh <;> rw [hh] <;> simp
      · simp [spineInc, hg] at htf
    | inr σ =>
      by_cases hσ : IsTri L σ
      · rw [spineInc, if_pos hσ, Finset.mem_singleton] at htf
        subst t
        rw [cubeBdry_inr_eq_neg_one hσ.2]
        simp
      · simp [spineInc, hσ] at htf
  · intro t ht f htf
    cases f with
    | inl g =>
      apply cubeBdry_inl_eq_zero ht
      intro hg
      have hcard : (freeSet g).card = 2 := by
        obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hg
        have hfree : freeSet t = insert j (freeSet g) := by
          rw [he]
          exact freeSet_update_free g j
        have htop := (mem_topCubes.mp ht).2
        rw [hfree, Finset.card_insert_of_notMem (by simpa [mem_freeSet] using hj)] at htop
        omega
      exact htf (by simpa [spineInc, hcard] using hg)
    | inr σ =>
      apply cubeBdry_inr_eq_zero
      intro he
      have hσ : IsTri L σ := by simpa [he] using mem_topCubes.mp ht
      exact htf (by simp [spineInc, hσ, he])

theorem preferCutFaces_isChainCollapse {L : ASC V}
    {lp : List (Cube V × (Cube V ⊕ Finset V))} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    CollapseChain.IsChainCollapse cubeBdry (preferCutFaces lp) :=
  spine_pair_chainCollapse hS (preferCutFaces_isPairCollapse hS h)

end FiniteChains

namespace FiniteChains.Davis

open Cell ASC Relation
variable {κ ι : Type} {M : ℕ} [NeZero M] [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

section

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-! ### The dual graph of the surface of the block, and the collapse of Lemma 3.2 (ii) -/
/-! ### Two vertices of a triangle are joined by a side -/

/-- Two vertices of a triangle lie on a common side. -/
theorem faceEdges_SCell hd : FaceEdges (surfaceRank_SCell hc hd) := by
  intro v w f hv hw hf h₁ h₂ _
  change Cell.rk _ = 0 at hv hw
  obtain ⟨a, b, c, x, y, z, H, hf', hx, hy, hz⟩ := triangleSides hc hd hf
  by_contra! h
  have := h x
  have := h y
  have := h z
  grind

end

variable (hd : PolygonData vc ec)

section

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-! ### The triangles of the surface are connected through shared edges -/

/-- The two triangles of the collar at the position `p` share the edge `gdi p`. -/
theorem faceAdj_tr1_tr2 p :
    FaceAdj (surfaceRank_SCell hc hd) (tr1 p) (tr2 p) :=
  ⟨gdi p, rfl, (gdi_lt_iff hc).2 (Or.inl rfl), (gdi_lt_iff hc).2 (Or.inr rfl)⟩

/-- The inner triangle of the collar and the triangle of the fan at `p` share the edge `ced p`. -/
theorem faceAdj_tr2_inn p :
    FaceAdj (surfaceRank_SCell hc hd) (tr2 p) (inn p) :=
  ⟨ced p, rfl, (ced_lt_iff hc).2 (Or.inl rfl), (ced_lt_iff hc).2 (Or.inr rfl)⟩

/-- Consecutive triangles of the fan share a radius. -/
theorem faceAdj_inn_inn p :
    FaceAdj (surfaceRank_SCell hc hd) (inn p) (inn (p + 1)) :=
  ⟨rad (p + 1), rfl, (rad_lt_iff hc).2 (Or.inr (by rw [fpred_succ])),
    (rad_lt_iff hc).2 (Or.inl rfl)⟩

/-- Face adjacency is symmetric. -/
theorem faceAdj_symm {f f' : SCell vc ec hc} (h : FaceAdj (surfaceRank_SCell hc hd) f f') :
    FaceAdj (surfaceRank_SCell hc hd) f' f := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, he, h2, h1⟩

/-- Every triangle of the fan is reached from the one at the position `0`. -/
theorem conn_inn_zero p :
    ReflTransGen (FaceAdj (surfaceRank_SCell hc hd)) (inn 0) (inn p) := by
  have key : ∀ k : ℕ, ∀ r : Fin M, r.val = k →
      ReflTransGen (FaceAdj (surfaceRank_SCell hc hd)) (inn 0) (inn r) := by
    intro k
    induction k with
    | zero =>
        grind
    | succ n ih =>
        intro r hr
        have hval : (fpred r).val = n := by
          rw [fpred_val, if_neg (by omega)]
          omega
        have hstep : FaceAdj (surfaceRank_SCell hc hd) (inn (fpred r)) (inn r) := by
          have := faceAdj_inn_inn hc hd (fpred r)
          rwa [fpred_add_one] at this
        exact (ih (fpred r) hval).tail hstep
  exact key p.val p rfl

/-- Every triangle of the surface is reached from the triangle `inn 0` of the fan. -/
theorem conn_from_inn_zero f (hf : Cell.rk f = 2) :
    ReflTransGen (FaceAdj (surfaceRank_SCell hc hd)) (inn 0) f := by
  cases f with
  | tr1 p =>
      exact ((conn_inn_zero hc hd p).tail
        (faceAdj_symm hc hd (faceAdj_tr2_inn hc hd p))).tail
        (faceAdj_symm hc hd (faceAdj_tr1_tr2 hc hd p))
  | tr2 p =>
      exact (conn_inn_zero hc hd p).tail (faceAdj_symm hc hd (faceAdj_tr2_inn hc hd p))
  | inn p => exact conn_inn_zero hc hd p
  | _ => simp_all [Cell.rk]

/-- **The triangles of the surface are connected through shared edges.** -/
theorem facesConnected_SCell hd : FacesConnected (surfaceRank_SCell hc hd) := by
  intro f f' hf hf'
  have hsymm : Symmetric (FaceAdj (surfaceRank_SCell hc hd)) :=
    fun _ _ h => faceAdj_symm hc hd h
  letI : Std.Symm (FaceAdj (surfaceRank_SCell hc hd)) := ⟨fun _ _ h => hsymm h⟩
  exact (ReflTransGen.stdSymm.symm _ _ (conn_from_inn_zero hc hd f hf)).trans
    (conn_from_inn_zero hc hd f' hf')

end

section

omit [Fintype κ] [Fintype ι]

/-! ### The dual graph of the triangulation, and the collapse -/

/-- **The dual graph of the triangulation of the surface is connected.** -/
theorem dual_connected_SCell (hd : PolygonData vc ec) :
    ∀ σ σ' : Finset (SCell vc ec hc), IsTri (orderComplex (SCell vc ec hc)) σ →
      IsTri (orderComplex (SCell vc ec hc)) σ' →
      ReflTransGen (TriAdj (orderComplex (SCell vc ec hc))) σ σ' :=
  (surfaceRank_SCell hc hd).dual_connected (faceEdges_SCell hc hd) (facesConnected_SCell hc hd)

/-- Every cell of the surface is a vertex of a triangle of the triangulation. -/
theorem cover_SCell (hd : PolygonData vc ec) v :
    ∃ σ, IsTri (orderComplex (SCell vc ec hc)) σ ∧ v ∈ σ := by
  obtain ⟨s, hs, hcard, hv⟩ := (surfaceRank_SCell hc hd).vertexInTriangle v
  exact ⟨s, ⟨hs, hcard⟩, hv⟩

/-- The flag `ctr < rad 0 < inn 0` is a triangle of the triangulation. -/
theorem isTri_base_SCell :
    IsTri (orderComplex (SCell vc ec hc)) ({ctr, rad 0, inn 0}) :=
  isTri_of_flag ((lt_rad_iff hc).2 (Or.inl rfl)) ((rad_lt_iff hc).2 (Or.inl rfl))

end

/-- **Lemma 3.2 (ii) for the surface of the block.**  All three-cubes of the truncated cube
complex over the triangulation of the closed surface `SCell vc ec hc` are removed by elementary
collapses, leaving a two-dimensional spine. -/
theorem exists_spine_collapse_SCell (hd : PolygonData vc ec) :
    ∃ l : List (Cube (SCell vc ec hc)),
      Collapse.IsCollapse (spineInc (orderComplex (SCell vc ec hc))) l
        (topCubes (orderComplex (SCell vc ec hc))) :=
  exists_spine_collapse_of_surface (edgeInTwoTriangles_SCell hc hd) (dual_connected_SCell hc hd)
    (cover_SCell hc hd) (isTri_base_SCell hc)

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

/-! ### Lemma 3.2 (ii) for the block of genus `q` -/

open Cell ASC Relation in
variable (q : ℕ) [NeZero q] in
/-- **Lemma 3.2 (ii) for the block of genus `q`.**  All three-cubes of the truncated cube complex
over the triangulation of the closed surface of genus `q` are removed by elementary collapses,
leaving a two-dimensional spine. -/
theorem genus_spine_collapse :
    ∃ l : List (Cube (SCell (gvc q) (gec q) (gc q))),
      Collapse.IsCollapse (spineInc (orderComplex (SCell (gvc q) (gec q) (gc q)))) l
        (topCubes (orderComplex (SCell (gvc q) (gec q) (gc q)))) :=
  exists_spine_collapse_SCell (gc q) (genus_polygonData q)

section

open ASC
variable (q : ℕ) [NeZero q]

/-! Integral chain collapse of the actual genus block, chosen independently of a cycle. -/

abbrev GenusVertex := SCell (gvc q) (gec q) (gc q)

instance genusVertexLinearOrder : LinearOrder (GenusVertex q) := LinearOrder.lift' toLinearExtension
    (fun _ _ h => h)

/-- The actual sequence of oriented cellular cancellation pairs. -/
theorem exists_genus_geometric_chainCollapse :
    ∃ lp : List (Cube (GenusVertex q) ×
        (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))),
      Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) lp
        (topCubes (orderComplex (GenusVertex q))) ∧
      CollapseChain.IsChainCollapse cubeBdry lp ∧
      ∀ o : Finset (GenusVertex q) → ℤ,
        simpBdry o = 0 →
        (∀ σ, σ.card ≠ 3 → o σ = 0) →
        (∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) →
        CollapseChain.cmap cubeBdry lp
          (Sum.elim 0 fun τ => -o τ) = 0 := by
  obtain ⟨l, hl⟩ := genus_spine_collapse q
  obtain ⟨lp, hm, hp, hc⟩ := exists_geometric_chainCollapse (Finset.Subset.refl _) hl
  exact ⟨lp, hp, hc, fun o hcyc hsupp hfaces =>
    cutSurface_cmap_eq_zero hcyc hsupp hfaces hl hm hc⟩

/-- Choose cut facets for all positive corner cubes while retaining both certificates and
the proved vanishing of the cut-surface cycle. -/
theorem exists_genus_cut_geometric_chainCollapse :
    ∃ lp : List (Cube (GenusVertex q) ×
        (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))),
      Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) lp
        (topCubes (orderComplex (GenusVertex q))) ∧
      CollapseChain.IsChainCollapse cubeBdry lp ∧
      (∀ o : Finset (GenusVertex q) → ℤ,
        simpBdry o = 0 →
        (∀ σ, σ.card ≠ 3 → o σ = 0) →
        (∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) →
        CollapseChain.cmap cubeBdry lp
          (Sum.elim 0 fun τ => -o τ) = 0) ∧
      ∀ p ∈ lp, p.1 = posCube (freeSet p.1) → p.2 = Sum.inr (freeSet p.1) := by
  obtain ⟨lp, hp, _⟩ := exists_genus_geometric_chainCollapse q
  have hn := preferCutFaces_isPairCollapse (Finset.Subset.refl _) hp
  have hc := preferCutFaces_isChainCollapse (Finset.Subset.refl _) hp
  refine ⟨preferCutFaces lp, hn, hc, ?_, ?_⟩
  · intro o hcyc hsupp hfaces
    exact cutSurface_cmap_eq_zero hcyc hsupp hfaces hn.map_fst rfl hc
  · intro p hp hpos
    exact preferCutFaces_positive_pair hp hpos

/-- The actual sequence retains geometric and oriented certificates and uses the cut facet
of every positive corner cube. -/
def genusChainCollapse := Classical.choose (exists_genus_cut_geometric_chainCollapse q)

theorem genusChainCollapse_isPairCollapse :
    Collapse.IsPairCollapse (spineInc (orderComplex (GenusVertex q))) (genusChainCollapse q)
      (topCubes (orderComplex (GenusVertex q))) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).1

theorem genusChainCollapse_isChainCollapse :
    CollapseChain.IsChainCollapse cubeBdry (genusChainCollapse q) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.1

theorem genusChainCollapse_cutSurface_eq_zero
    o (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ, σ.card ≠ 3 → o σ = 0)
    (hfaces : ∀ σ, σ ∉ (orderComplex (GenusVertex q)).faces → o σ = 0) :
    CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (Sum.elim 0 fun τ => -o τ) = 0 :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.2.1 o hcyc hsupp hfaces

theorem genusChainCollapse_positive_pair
    p
    (hp : p ∈ genusChainCollapse q) (hpos : p.1 = posCube (freeSet p.1)) :
    p.2 = Sum.inr (freeSet p.1) :=
  (Classical.choose_spec (exists_genus_cut_geometric_chainCollapse q)).2.2.2 p hp hpos

theorem genusChainCollapse_old_face_nonpositive
    t g
    (hp : (t, Sum.inl g) ∈ genusChainCollapse q) : t ≠ posCube (freeSet t) := by
  intro ht
  have hh := genusChainCollapse_positive_pair q (t, Sum.inl g) hp ht
  cases hh

/-- Every cut triangle is removed by its own positive corner cube. -/
theorem genusChainCollapse_removes_cut_triangle σ
    (hσ : IsTri (orderComplex (GenusVertex q)) σ) :
    Sum.inr σ ∈ (genusChainCollapse q).map Prod.snd := by
  have ht : posCube σ ∈ topCubes (orderComplex (GenusVertex q)) := by
    apply mem_topCubes.mpr
    simpa using hσ
  obtain ⟨f, hf⟩ := (genusChainCollapse_isPairCollapse q).covers ht
  have he : f = Sum.inr σ := by
    simpa using genusChainCollapse_positive_pair q (posCube σ, f) hf (by simp)
  subst f
  exact List.mem_map.mpr ⟨(posCube σ, Sum.inr σ), hf, rfl⟩

end

section

open RACG Mirror ASC
variable (q : ℕ) [NeZero q]

/-! Surviving cells of the actual chosen truncated genus-block collapse. -/

abbrev GenusTruncatedCell := TruncatedCell (cmpRel (GenusVertex q))

def genusSpineCellSet : Set (GenusTruncatedCell q) :=
  {c | truncatedCellDimension c ≤ 2 ∧
    truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd}

/-- The cells of the actual spine, retaining their face order. -/
def GenusSpineCell := {c : GenusTruncatedCell q // c ∈ genusSpineCellSet q}

instance : PartialOrder (GenusSpineCell q) := Subtype.partialOrder _

instance : Finite (GenusSpineCell q) :=
  Finite.of_injective (fun c : GenusSpineCell q => truncatedFaceIndex c.1)
    fun _ _ h => Subtype.ext (truncatedFaceIndex_injective h)

theorem genus_removedFace_dimension (c : GenusTruncatedCell q)
    (hc : truncatedFaceIndex c ∈ (genusChainCollapse q).map Prod.snd) :
    truncatedCellDimension c = 2 := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hc
  have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
  rw [he] at hi
  cases c with
  | inl c =>
    have hd : (freeSet (qCubeToCoordinate c.1)).card = 2 := by
      by_contra hn
      rw [freeSet_qCubeToCoordinate] at hn
      simp [truncatedFaceIndex, spineInc, hn] at hi
    simpa [truncatedCellDimension] using hd
  | inr σ =>
    have hs : IsTri (orderComplex (GenusVertex q)) σ.1 := by
      by_contra hn
      simp [truncatedFaceIndex, spineInc, hn] at hi
    change σ.1.card - 1 = 2
    rw [hs.2]

/-- Every vertex and edge survives, since all chosen faces have dimension two. -/
theorem genusSpineCellSet_of_dimension_lt_two c
    (hc : truncatedCellDimension c < 2) : c ∈ genusSpineCellSet q := by
  refine ⟨Nat.le_of_lt hc, ?_⟩
  intro hm
  have hd := genus_removedFace_dimension q c hm
  omega

theorem genusSpineCell_dimension_le_two (c : GenusSpineCell q) :
    truncatedCellDimension c.1 ≤ 2 := c.2.1

theorem genus_simplex_mem_faces {σ : Finset (GenusVertex q)}
    (hσ : IsSimplex (cmpRel (GenusVertex q)) σ) :
    σ ∈ (orderComplex (GenusVertex q)).faces := fun a ha b hb _ => (isSimplex_cmpRel_iff.mp hσ) a ha b hb

theorem genus_oldCell_removed_iff_dimension_three
    c :
    qCubeToCoordinate c.1 ∈ (genusChainCollapse q).map Prod.fst ↔
      truncatedCellDimension (Sum.inl c : GenusTruncatedCell q) = 3 := by
  constructor
  · intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have ht := (genusChainCollapse_isPairCollapse q).top_mem hp
    rw [he] at ht
    simpa [truncatedCellDimension] using (mem_topCubes.mp ht).2
  · intro hd
    have ht : qCubeToCoordinate c.1 ∈ topCubes (orderComplex (GenusVertex q)) := by
      apply mem_topCubes.mpr
      rw [freeSet_qCubeToCoordinate]
      exact ⟨genus_simplex_mem_faces q c.1.isSimplex, hd⟩
    obtain ⟨f, hf⟩ := (genusChainCollapse_isPairCollapse q).covers ht
    exact List.mem_map.mpr ⟨(qCubeToCoordinate c.1, f), hf, rfl⟩

theorem genusTruncatedCell_dimension_le_three (c : GenusTruncatedCell q) :
    truncatedCellDimension c ≤ 3 := by
  cases c with
  | inl c => exact genus_chain_card_le_three q (genus_simplex_mem_faces q c.1.isSimplex)
  | inr σ =>
    have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
    change σ.1.card - 1 ≤ 3
    omega

theorem genus_cutCell_dimension_le_two σ :
    truncatedCellDimension (Sum.inr σ : GenusTruncatedCell q) ≤ 2 := by
  have hs := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
  change σ.1.card - 1 ≤ 2
  omega

/-- Exact survival criterion: remove precisely the chosen top cells and their chosen faces. -/
theorem genusSpineCellSet_iff_survives c :
    c ∈ genusSpineCellSet q ↔
      truncatedFaceIndex c ∉ (genusChainCollapse q).map Prod.snd ∧
      (match c with
        | .inl d => qCubeToCoordinate d.1 ∉ (genusChainCollapse q).map Prod.fst
        | .inr _ => True) := by
  cases c with
  | inl c =>
    have hmax := genusTruncatedCell_dimension_le_three q (Sum.inl c)
    dsimp only
    rw [genus_oldCell_removed_iff_dimension_three]
    constructor
    · intro h
      exact ⟨h.2, by have := h.1; omega⟩
    · rintro ⟨hf, ht⟩
      exact ⟨by omega, hf⟩
  | inr σ =>
    constructor
    · intro h
      exact ⟨h.2, trivial⟩
    · rintro ⟨hf, _⟩
      exact ⟨genus_cutCell_dimension_le_two q σ, hf⟩

theorem genusSpineCellDimension_strictMono :
    StrictMono fun c : GenusSpineCell q => truncatedCellDimension c.1 := by
  intro c d hcd
  apply truncatedCellDimension_strictMono
  exact hcd

/-- The genuine finite simplicial two-complex associated with the surviving cells. -/
def genusSpineCx := Comb.strictOrderCx (GenusSpineCell q)

instance : Finite (genusSpineCx q).E :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).E)

instance : Finite (genusSpineCx q).F :=
  inferInstanceAs (Finite (Comb.strictOrderCx (GenusSpineCell q)).F)

def genusSpineCellToOld (c : GenusSpineCell q) :=
  truncatedCellRetraction c.1

theorem genusSpineCellToOld_monotone : Monotone (genusSpineCellToOld q) :=
  fun _ _ h => truncatedCellRetraction_monotone h

/-- The comparison to the older cube-poset block is constructed from the actual cells. -/
def genusSpineToOld :=
  Comb.Hom.comp (Comb.orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q))
    (Comb.strictOrderIncl (GenusSpineCell q))

/-- The full cut one-skeleton survives. This supplies the cells of the canonical markings. -/
def genusSpineCutCell (σ : NeSpx (cmpRel (GenusVertex q))) (hσ : σ.1.card ≤ 2) :
    GenusSpineCell q :=
  ⟨Sum.inr ⟨σ.1, σ.2⟩, genusSpineCellSet_of_dimension_lt_two q _ (by
    change σ.1.card - 1 < 2
    omega)⟩

end

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Canonical surface-generator paths in the actual surviving finite spine. -/

def spineCutSingleton x :=
  genusSpineCutCell q (spx1 x) (by simp [spx1_val])

def spineCutPair {x y : GenusVertex q} (h : x ≤ y) :=
  genusSpineCutCell q (spx2 h) (by
    grind [spx2_val])

theorem spineCutSingleton_le_pair_left {x y : GenusVertex q} (h : x ≤ y) :
    spineCutSingleton q x ≤ spineCutPair q h := spx1_le_spx2_left h

theorem spineCutSingleton_le_pair_right {x y : GenusVertex q} (h : x ≤ y) :
    spineCutSingleton q y ≤ spineCutPair q h := spx1_le_spx2_right h

/-- Cross the surviving cut edge, normalizing away any degenerate germs. -/
def spineEdgeHop {x y : GenusVertex q} (h : x ≤ y) :=
  normalizeOrdPath [ordPos (spineCutSingleton_le_pair_left q h),
    ordNeg (spineCutSingleton_le_pair_right q h)]

theorem isPath_spineEdgeHop {x y : GenusVertex q} (h : x ≤ y) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineEdgeHop q h)
      (spineCutSingleton q x) (spineCutSingleton q y) := by
  apply normalizeOrdPath_isPath
  exact ⟨rfl, rfl, rfl⟩

/-- The actual spine crossing reads the same marked path in the older block model. -/
theorem spineEdgeHop_toOld_htpy {x y : GenusVertex q} (h : x ≤ y) :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (spx1 x)) (posQCube (spx1 y))
      (mapPath (genusSpineToOld q) (spineEdgeHop q h))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (edgeHop h)) := by
  let p :=
    [ordPos (spineCutSingleton_le_pair_left q h), ordNeg (spineCutSingleton_le_pair_right q h)]
  have hp : IsPath (orderCx (GenusSpineCell q)).src (orderCx (GenusSpineCell q)).tgt p
      (spineCutSingleton q x) (spineCutSingleton q y) := ⟨rfl, rfl, rfl⟩
  let g := orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
  have hh := mapPath_htpy g (normalizeOrdPath_htpy hp)
  convert hh using 1 <;> simp [p, g, genusSpineToOld, spineEdgeHop, mapPath, Hom.comp,
    spineCutSingleton, spineCutPair, genusSpineCellToOld, genusSpineCutCell,
    truncatedCellRetraction, surfCx, edgeHop, hop, orderCxMap, spx1, spx2, Function.comp_def, ordPos, ordNeg]

/-- A polygon boundary edge, in the genuine simplicial spine. -/
def spineBdEdge p :=
  spineEdgeHop q (cV_le_cE (gc q) p) ++
    revPath (spineEdgeHop q (cV1_le_cE (gc q) p))

theorem isPath_spineBdEdge p :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineBdEdge q p)
      (spineCutSingleton q (cV (gc q) p)) (spineCutSingleton q (cV (gc q) (p + 1))) :=
  (isPath_spineEdgeHop q _).append (isPath_revPath (isPath_spineEdgeHop q _))

theorem marking_mapPath_rev {X Y : Complex2} (f : Hom X Y)
    p : mapPath f (revPath p) = revPath (mapPath f p) := by
  simp [mapPath, revPath, revGerm]

theorem spineBdEdge_toOld_htpy p :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) p))) (posQCube (spx1 (cV (gc q) (p + 1))))
      (mapPath (genusSpineToOld q) (spineBdEdge q p))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (bdEdge (gc q) p)) := by
  have h1 := spineEdgeHop_toOld_htpy q (cV_le_cE (gc q) p)
  have h2 := spineEdgeHop_toOld_htpy q (cV1_le_cE (gc q) p)
  have hp1 := h1.symm.isPath (isPath_mapPath (surfCx _) (isPath_edgeHop (cV_le_cE (gc q) p)))
  have hp2 := h2.symm.isPath (isPath_mapPath (surfCx _) (isPath_edgeHop (cV1_le_cE (gc q) p)))
  have hh := Htpy.append_congr hp1 (isPath_revPath hp2) h1 (htpy_revPath hp2 h2)
  simpa only [spineBdEdge, bdEdge, mapPath_append, ← revPath_edgeHop, marking_mapPath_rev] using hh

def spineSidePath m :=
  spineBdEdge q (cyc (8 * q) m) ++ spineBdEdge q (cyc (8 * q) (m + 1))

theorem spineSidePath_toOld_htpy m :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) m))))
      (posQCube (spx1 (cV (gc q) (cyc (8 * q) (m + 1 + 1)))))
      (mapPath (genusSpineToOld q) (spineSidePath q m))
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gPath q m)) := by
  have h1 := spineBdEdge_toOld_htpy q (cyc (8 * q) m)
  have h2 := spineBdEdge_toOld_htpy q (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h1 h2
  have hp1 := h1.symm.isPath (by
    have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc (8 * q) m))
    rw [← cyc_succ] at hp
    exact hp)
  have hp2 := h2.symm.isPath (by
    have hp := isPath_mapPath (surfCx _) (isPath_bdEdge (gc q) (cyc (8 * q) (m + 1)))
    rw [← cyc_succ] at hp
    exact hp)
  simpa only [spineSidePath, gPath, pPath, mapPath_append] using
    Htpy.append_congr hp1 hp2 h1 h2

def spineBase : (genusSpineCx q).V :=
  spineCutSingleton q (cV (gc q) (cyc (8 * q) 0))

theorem isPath_spineSidePath {m : ℕ} (hm : m % 2 = 0) :
    IsPath (genusSpineCx q).src (genusSpineCx q).tgt (spineSidePath q m)
      (spineBase q) (spineBase q) := by
  have h1 := isPath_spineBdEdge q (cyc (8 * q) m)
  rw [← cyc_succ] at h1
  have h2 := isPath_spineBdEdge q (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

/-- The canonical `2q` marked loops, constructed on surviving cells. -/
def spineMarkedLoop (x : Fin q × Bool) : Loop (genusSpineCx q) (spineBase q) :=
  ⟨spineSidePath q (8 * x.1.val + if x.2 then 2 else 0),
    isPath_spineSidePath q (by grind)⟩

theorem spineMarkedLoop_toOld_htpy x :
    Htpy (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)) (posQCube (gBase q))
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) := by
  let m := 8 * x.1.val + if x.2 then 2 else 0
  have hm : m % 2 = 0 := gIdx_even (x.1.val, x.2)
  have hh := spineSidePath_toOld_htpy q m
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at hh
  simp_all [spineMarkedLoop, gSig, Nat.mod_eq_of_lt, gBase, m]

/-- The actual spine marking maps to precisely the previously verified block marking. -/
theorem spineMarkedLoop_toOld_class x :
    pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) =
      Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2)),
        isPath_mapPath (surfCx _) (isPath_gSig q (x.1.val, x.2))⟩ := Quotient.sound (spineMarkedLoop_toOld_htpy q x)

end

section

open Comb
variable (q : ℕ) [NeZero q]

/-! The genuine connected component carrying the canonical spine marking. -/

def markedSpineCx := component (genusSpineCx q) (spineBase q)

def markedSpineBase : (markedSpineCx q).V :=
  ⟨spineBase q, reach_self ..⟩

instance : Finite (markedSpineCx q).E := by
  unfold markedSpineCx
  infer_instance

instance : Finite (markedSpineCx q).F := by
  unfold markedSpineCx
  infer_instance

theorem markedSpineCx_isConnected : IsConnected (markedSpineCx q) :=
  component_isConnected (spineBase q)

def markedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineBase q) :=
  ⟨liftGerms (genusSpineCx q) (spineBase q) (spineMarkedLoop q x).1,
    isPath_liftGerms (reach_self ..) (reach_self ..) (spineMarkedLoop q x).2⟩

theorem markedSpineLoop_inclusion x :
    mapPath (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineLoop q x).1 =
      (spineMarkedLoop q x).1 := map_cForget_liftGerms
    (reach_of_mem_path (spineMarkedLoop q x).2 (reach_self _ _))

theorem markedSpineLoop_inclusion_class x :
    pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (Pi1.mk (markedSpineLoop q x)) = Pi1.mk (spineMarkedLoop q x) := by
  apply congrArg Pi1.mk
  apply Subtype.ext
  exact markedSpineLoop_inclusion q x

theorem markedSpine_exists_tree :
    ∃ T : SpanningTree (markedSpineCx q), T.root = markedSpineBase q :=
  SpanningTree.exists_of_isConnected (markedSpineCx_isConnected q) (markedSpineBase q)

/-- Passing to the actual component loses no based homotopies. -/
theorem markedSpine_inclusion_pi1_injective :
    Function.Injective
      (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)) := by
  erw [injective_iff_map_eq_one]
  rintro ⟨p⟩ hp
  have h : Htpy (genusSpineCx q) (spineBase q) (spineBase q)
      (mapPath (componentIncl (genusSpineCx q) (spineBase q)) p.1) [] :=
    Quotient.exact hp
  have hl := htpy_liftGerms (reach_self (genusSpineCx q) (spineBase q))
    (reach_self (genusSpineCx q) (spineBase q)) h
  erw [mapPath_componentIncl, liftGerms_map_cForget] at hl
  exact Quotient.sound hl

theorem markedSpine_inclusion_pi1_surjective :
    Function.Surjective
      (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)) := by
  rintro ⟨p⟩
  let lp : Loop (markedSpineCx q) (markedSpineBase q) :=
    ⟨liftGerms (genusSpineCx q) (spineBase q) p.1,
      isPath_liftGerms (reach_self ..) (reach_self ..) p.2⟩
  refine ⟨Pi1.mk lp, ?_⟩
  apply congrArg Pi1.mk
  apply Subtype.ext
  exact map_cForget_liftGerms (reach_of_mem_path p.2 (reach_self ..))

/-- The marked component has precisely the fundamental group of the full spine at its base. -/
def markedSpinePi1Equiv :=
  MulEquiv.ofBijective
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q))
    ⟨markedSpine_inclusion_pi1_injective q, markedSpine_inclusion_pi1_surjective q⟩

end

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Factor the marked spine comparison through the genuine truncated face poset. -/

def genusSpineToTruncated :=
  Hom.comp (orderCxMap (fun c : GenusSpineCell q => c.val) monotone_subtypeVal)
    (strictOrderIncl (GenusSpineCell q))

theorem genusSpineToOld_factor :
    genusSpineToOld q = Hom.comp truncatedRetractionHom (genusSpineToTruncated q) := rfl

theorem genusSpine_pi1_factor z :
    pi1Map (genusSpineToOld q) (spineBase q) z =
      pi1Map truncatedRetractionHom ((genusSpineToTruncated q).onV (spineBase q))
        (pi1Map (genusSpineToTruncated q) (spineBase q) z) := by
  rcases z with ⟨p⟩
  apply congrArg Pi1.mk
  apply Subtype.ext <;> simp_all [genusSpineToOld_factor, mapPath, Hom.comp]

/-- The remaining injectivity obligation is precisely the inclusion of the surviving spine
into the truncated complex, since truncation itself has already been proved harmless. -/
theorem genusSpine_pi1_injective_iff :
    Function.Injective (pi1Map (genusSpineToOld q) (spineBase q)) ↔
      Function.Injective (pi1Map (genusSpineToTruncated q) (spineBase q)) := by
  constructor
  · intro h x y hxy
    apply h
    simp_all [genusSpine_pi1_factor]
  · intro h x y hxy
    apply h
    apply truncatedRetraction_pi1_injective_at
      ((genusSpineToTruncated q).onV (spineBase q))
    simp_all [genusSpine_pi1_factor]

/-! The full surviving spine is connected. -/

def spineSignVertex (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0) : GenusSpineCell q :=
  ⟨Sum.inl (vtxCube ξ hξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, vtxCube])⟩

def spineSignEdge (v : GenusVertex q) (ξ : GenusVertex q → ZMod 2) : GenusSpineCell q :=
  ⟨Sum.inl (oneCube v ξ), genusSpineCellSet_of_dimension_lt_two q _ (by
    simp [truncatedCellDimension, oneCube])⟩

theorem spineReach_refl a :
    Reach (orderCx (GenusSpineCell q)) a a := reach_self ..

theorem spineReach_trans {a b c : GenusSpineCell q}
    (h : Reach (orderCx (GenusSpineCell q)) a b)
    (h' : Reach (orderCx (GenusSpineCell q)) b c) :
    Reach (orderCx (GenusSpineCell q)) a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨r, hr⟩ := h'
  exact ⟨p ++ r, hp.append hr⟩

theorem spineReach_le {a b : GenusSpineCell q} (h : a ≤ b) :
    Reach (orderCx (GenusSpineCell q)) a b := ⟨[ordPos h], isPath_ordPos h⟩

theorem spineReach_ge {a b : GenusSpineCell q} (h : b ≤ a) :
    Reach (orderCx (GenusSpineCell q)) a b := ⟨[ordNeg h], isPath_ordNeg h⟩

theorem spineSignVertex_flip ξ hξ
    v b h' :
    Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
      (spineSignVertex q (Function.update ξ v b) h') :=
  spineReach_trans q
    (spineReach_le q (b := spineSignEdge q v ξ) (vtxCube_le_oneCube hξ v))
    (spineReach_ge q (vtxCube_update_le_oneCube v b h'))

/-- Sign changes stay inside the actual surviving one-skeleton. -/
theorem spineSignVertex_to_unit v₀ :
    ∀ n ξ hξ,
      ξ v₀ = 1 → (sgnSupport ξ).card = n →
      Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
        (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ξ hξ hv₀ hcard
    by_cases hsupp : ∀ w, ξ w ≠ 0 → w = v₀
    · have hxi : ξ = unitSgn v₀ := by
        funext w
        by_cases hw : w = v₀
        · subst w
          simp [unitSgn, hv₀]
        · have hz : ξ w = 0 := by
            by_contra hne
            exact hw (hsupp w hne)
          simp [unitSgn, hw, hz]
      subst ξ
      exact spineReach_refl q _
    · push_neg at hsupp
      obtain ⟨w, hw, hwv⟩ := hsupp
      let ξ' := Function.update ξ w 0
      have hξ'v₀ : ξ' v₀ = 1 := by
        simp only [ξ', Function.update_apply, if_neg (Ne.symm hwv), hv₀]
      have hξ'ne : ξ' ≠ 0 := by
        intro h
        simpa [hξ'v₀] using congrFun h v₀
      have hsub : sgnSupport ξ' ⊂ sgnSupport ξ := by
        constructor
        · intro x hx
          rw [mem_sgnSupport] at hx ⊢
          by_cases hxw : x = w
          · subst x
            simp [ξ'] at hx
          · simpa only [ξ', Function.update_apply, if_neg hxw] using hx
        · intro hle
          have hh := hle (mem_sgnSupport.2 hw)
          rw [mem_sgnSupport] at hh
          simp [ξ'] at hh
      have hlt : (sgnSupport ξ').card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact spineReach_trans q (spineSignVertex_flip q ξ hξ w 0 hξ'ne)
        (ih _ hlt ξ' hξ'ne hξ'v₀ rfl)

theorem spineSignVertex_connected v₀
    ξ hξ :
    Reach (orderCx (GenusSpineCell q)) (spineSignVertex q ξ hξ)
      (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
  let ξ' := Function.update ξ v₀ 1
  have hv₀ : ξ' v₀ = 1 := by simp [ξ']
  have hξ' : ξ' ≠ 0 := by
    intro h <;> simp_all
  exact spineReach_trans q (spineSignVertex_flip q ξ hξ v₀ 1 hξ')
    (spineSignVertex_to_unit q v₀ _ ξ' hξ' hv₀ rfl)

/-- Every surviving cell reaches a retained sign vertex by genuine comparabilities. -/
theorem spineCell_to_signVertex c :
    ∃ (ξ : GenusVertex q → ZMod 2) (hξ : ξ ≠ 0),
      Reach (orderCx (GenusSpineCell q)) c (spineSignVertex q ξ hξ) := by
  obtain ⟨c, hc⟩ := c
  cases c with
  | inl c =>
      by_cases hs : c.1.spx = ∅
      · have hne := fun h => c.2 ⟨hs, h⟩
        refine ⟨c.1.sgn, hne, ?_⟩
        have he : c = vtxCube c.1.sgn hne := by
          apply Subtype.ext
          exact QCube.ext' hs fun _ _ => rfl
        have hv : (⟨Sum.inl c, hc⟩ : GenusSpineCell q) = spineSignVertex q c.1.sgn hne :=
          Subtype.ext (congrArg Sum.inl he)
        rw [hv]
        exact spineReach_refl q _
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hne : Function.update c.1.sgn v 1 ≠ 0 := by
          intro h
          simpa using congrFun h v
        refine ⟨Function.update c.1.sgn v 1, hne, spineReach_ge q ?_⟩
        change (vtxCube (Function.update c.1.sgn v 1) hne).1 ≤ c.1
        refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
        have hwv : w ≠ v := fun h => hw (h ▸ hv)
        simp [vtxCube, hwv]
  | inr σ =>
      obtain ⟨v, hv⟩ := σ.2.1
      let s := spineCutSingleton q v
      let e := spineSignEdge q v 0
      have hsc : s ≤ ⟨Sum.inr σ, hc⟩ := by
        change ({v}) ⊆ σ.1
        exact Finset.singleton_subset_iff.mpr hv
      have hse : s ≤ e := by
        change ({v} : Finset (GenusVertex q)) ⊆ {v} ∧
          Function.update (0 : GenusVertex q → ZMod 2) v 0 = 0
        exact ⟨Finset.Subset.refl _, by funext w; simp⟩
      have hve : spineSignVertex q (unitSgn v) (unitSgn_ne_zero v) ≤ e := by
        change (vtxCube (unitSgn v) (unitSgn_ne_zero v)).1 ≤ (oneCube v 0).1
        refine ⟨Finset.empty_subset _, fun w hw => ?_⟩
        have hwv : w ≠ v := fun h => hw (by rw [h]; exact Finset.mem_singleton_self v)
        simp [vtxCube, oneCube, unitSgn, hwv]
      exact ⟨unitSgn v, unitSgn_ne_zero v,
        spineReach_trans q (spineReach_ge q hsc)
          (spineReach_trans q (spineReach_le q hse) (spineReach_ge q hve))⟩

theorem genusSpine_orderCx_isConnected : IsConnected (orderCx (GenusSpineCell q)) := by
  let v₀ := cV (gc q) (cyc (8 * q) 0)
  have hbase c : Reach (orderCx (GenusSpineCell q)) c
      (spineSignVertex q (unitSgn v₀) (unitSgn_ne_zero v₀)) := by
    obtain ⟨ξ, hξ, hc⟩ := spineCell_to_signVertex q c
    exact spineReach_trans q hc (spineSignVertex_connected q v₀ ξ hξ)
  intro a b
  obtain ⟨p, hp⟩ := hbase a
  obtain ⟨r, hr⟩ := hbase b
  exact ⟨p ++ revPath r, hp.append (isPath_revPath hr)⟩

theorem genusSpineCx_isConnected : IsConnected (genusSpineCx q) :=
  strictOrderCx_isConnected (genusSpine_orderCx_isConnected q)

theorem markedSpine_component_onF_surjective :
    Function.Surjective (componentIncl (genusSpineCx q) (spineBase q)).onF := fun t => ⟨⟨t, genusSpineCx_isConnected q (spineBase q) ((genusSpineCx q).base t)⟩, rfl⟩

end

open RACG Mirror Comb Cell
variable (q : ℕ) [NeZero q]

/-! Exact boundary incidences and cocycle values of the genuine marked loops. -/

def markedBoundaryPos (x : Fin q × Bool) (b : Bool) : Fin (8 * q) :=
  ⟨8 * x.1.val + (if x.2 then 2 else 0) + (if b then 1 else 0), by
    grind⟩

section

omit [NeZero q]

theorem markedBoundaryPos_div x b :
    (markedBoundaryPos q x b).val / 2 / 4 = x.1.val := by
  grind [markedBoundaryPos, Bool.false_eq_true]

theorem markedBoundaryPos_mod x b :
    (markedBoundaryPos q x b).val / 2 % 4 = if x.2 then 1 else 0 := by
  grind [markedBoundaryPos, Bool.false_eq_true]

theorem markedBoundaryPos_par x b :
    (markedBoundaryPos q x b).val % 2 = if b then 1 else 0 := by
  grind [markedBoundaryPos, Bool.false_eq_true]

theorem gvc_markedBoundaryPos_false x :
    gvc q (markedBoundaryPos q x false) = none := by
  simp [gvc, markedBoundaryPos_par]

theorem gvc_markedBoundaryPos_true x :
    gvc q (markedBoundaryPos q x true) = some x := by
  rw [gvc, markedBoundaryPos_par]
  simp only [↓reduceIte, Nat.one_ne_zero]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    exact markedBoundaryPos_div q x true
  · rw [markedBoundaryPos_mod]
    cases x.2 <;> rfl

theorem gec_markedBoundaryPos x b :
    gec q (markedBoundaryPos q x b) = (x.1, x.2, b) := by
  apply Prod.ext
  · apply Fin.ext
    exact markedBoundaryPos_div q x b
  · change (decide ((markedBoundaryPos q x b).val / 2 % 4 % 2 = 1),
      xor (decide ((markedBoundaryPos q x b).val % 2 = 1))
        (decide (2 ≤ (markedBoundaryPos q x b).val / 2 % 4))) = (x.2, b)
    rw [markedBoundaryPos_mod, markedBoundaryPos_par]
    cases x.2 <;> simp

end

theorem markedBoundaryPos_succ x :
    markedBoundaryPos q x false + 1 = markedBoundaryPos q x true := by
  apply Fin.ext
  rw [fin_succ_val]
  have ht := (markedBoundaryPos q x true).isLt
  exact Nat.mod_eq_of_lt ht

theorem gvc_markedBoundaryPos_end x :
    gvc q (markedBoundaryPos q x true + 1) = none := by
  rw [gvc, if_pos]
  rw [fin_succ_val]
  have ht : (markedBoundaryPos q x true).val + 1 < 8 * q := by
    grind [markedBoundaryPos, Bool.false_eq_true]
  rw [Nat.mod_eq_of_lt ht]
  have hpar : (markedBoundaryPos q x true).val % 2 = 1 := markedBoundaryPos_par q x true
  omega

omit [NeZero q] in
theorem gvc_endpoint p :
    gvc q p = none ∨ gvc q p = some ((gec q p).1, (gec q p).2.1) := by
  unfold gvc
  split_ifs with hp
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gvc_succ_endpoint p :
    gvc q (p + 1) = none ∨ gvc q (p + 1) = some ((gec q p).1, (gec q p).2.1) := by
  have ht := p.isLt
  have hv := fin_succ_val p
  by_cases he : (p + 1).val % 2 = 0
  · exact Or.inl (by rw [gvc, if_pos he])
  · have hs : (p + 1).val = p.val + 1 := by
      rw [hv]
      apply Nat.mod_eq_of_lt
      by_contra hn
      have hn' : p.val + 1 = 8 * q := by omega
      rw [hv, hn', Nat.mod_self] at he
      exact he rfl
    have hp : p.val % 2 = 0 := by omega
    apply Or.inr
    rw [gvc, if_neg he]
    apply congrArg some
    apply Prod.ext
    · apply Fin.ext
      change (p + 1).val / 2 / 4 = p.val / 2 / 4
      omega
    · change decide ((p + 1).val / 2 % 4 % 2 = 1) = decide (p.val / 2 % 4 % 2 = 1)
      have hhalf : (p + 1).val / 2 = p.val / 2 := by omega
      rw [hhalf]

theorem gSig_boundary_path x :
    gSig q (x.1.val, x.2) =
      bdEdge (gc q) (markedBoundaryPos q x false) ++ bdEdge (gc q) (markedBoundaryPos q x true) := by
  rw [gSig, Nat.mod_eq_of_lt x.1.isLt]
  change pPath (gc q) (8 * x.1.val + (if x.2 then 2 else 0)) = _
  rw [pPath_eq]
  have h₀ : cyc (8 * q) (8 * x.1.val + (if x.2 then 2 else 0)) =
      markedBoundaryPos q x false := by
    apply Fin.ext
    have ht := (markedBoundaryPos q x false).isLt
    simpa only [cyc, markedBoundaryPos, Bool.false_eq_true, ↓reduceIte, add_zero] using
      Nat.mod_eq_of_lt ht
  have h₁ : cyc (8 * q) (8 * x.1.val + (if x.2 then 2 else 0) + 1) =
      markedBoundaryPos q x true := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (markedBoundaryPos q x true).isLt
  rw [h₀, h₁]

section
variable {G : Type v} [Group G] (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G)

theorem read_bdEdge p :
    c.readPath (bdEdge (gc q) p) =
      (barycentricCocycle c).val (cV (gc q) p) (cE (gc q) p) *
        ((barycentricCocycle c).val (cV (gc q) (p + 1)) (cE (gc q) p))⁻¹ := by
  rw [bdEdge, OrdCocycle.readPath_append, ← revPath_edgeHop, OrdCocycle.readPath_revPath,
    barycentricCocycle_val,
    barycentricCocycle_val]

def boundaryMarkValue (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) x :=
  d.val (.vtx none) (.bed (x.1, x.2, false)) *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, false)))⁻¹ *
    (d.val (.vtx (some x)) (.bed (x.1, x.2, true)) *
      (d.val (.vtx none) (.bed (x.1, x.2, true)))⁻¹)

theorem read_gSig_boundaryMarkValue x :
    c.readPath (gSig q (x.1.val, x.2)) = boundaryMarkValue q (barycentricCocycle c) x := by
  rw [gSig_boundary_path, OrdCocycle.readPath_append, read_bdEdge, read_bdEdge,
    markedBoundaryPos_succ]
  simp [cV, cE, gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true, gvc_markedBoundaryPos_end, gec_markedBoundaryPos, boundaryMarkValue, toS]

end

/-! Distinguished first-edge detection for the actual geometric marking loops. -/

abbrev MarkingSurfaceCell := SCell (gvc q) (gec q) (gc q)

abbrev MarkingSurfaceEdge := (orderCx (NeSpx (cmpRel (MarkingSurfaceCell q)))).E

def markingBaseCell : MarkingSurfaceCell q := .vtx none

def markingMidCell (i : Fin q × Bool) : MarkingSurfaceCell q := .vtx (some i)

def markingBedCell (i : Fin q × Bool) (b : Bool) : MarkingSurfaceCell q :=
  .bed (i.1, i.2, b)

theorem markingBaseLe i b :
    markingBaseCell q ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa only [cV, cE, gvc_markedBoundaryPos_false, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa only [cV, cE, gvc_markedBoundaryPos_end, gec_markedBoundaryPos,
      markingBaseCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i true)

theorem markingMidLe i b :
    markingMidCell q i ≤ markingBedCell q i b := by
  cases b with
  | false =>
    simpa only [markedBoundaryPos_succ, cV, cE, gvc_markedBoundaryPos_true,
      gec_markedBoundaryPos, markingMidCell, markingBedCell, toS] using
      cV1_le_cE (gc q) (markedBoundaryPos q i false)
  | true =>
    simpa only [cV, cE, gvc_markedBoundaryPos_true, gec_markedBoundaryPos,
      markingMidCell, markingBedCell, toS] using
      cV_le_cE (gc q) (markedBoundaryPos q i true)

def markingBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBaseCell q), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_left (markingBaseLe q i b)⟩

def markingBedBaseFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingBaseLe q i b)),
    spx1_le_spx2_right (markingBaseLe q i b)⟩

def markingMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingMidCell q i), spx2 (markingMidLe q i b)),
    spx1_le_spx2_left (markingMidLe q i b)⟩

def markingBedMidFlag (i : Fin q × Bool) (b : Bool) : MarkingSurfaceEdge q :=
  ⟨(spx1 (markingBedCell q i b), spx2 (markingMidLe q i b)),
    spx1_le_spx2_right (markingMidLe q i b)⟩

/-- The edge detecting the marking `i`, traversed positively at its start. -/
def markingFirstEdge i := markingBaseFlag q i false

def markingTail i :=
  [(markingBedBaseFlag q i false, false),
    (markingBedMidFlag q i false, true),
    (markingMidFlag q i false, false),
    (markingMidFlag q i true, true),
    (markingBedMidFlag q i true, false),
    (markingBedBaseFlag q i true, true),
    (markingBaseFlag q i true, false)]

/-- This is an equality of the original geometric paths, before passing to
path chains or projecting any cover sheets. -/
theorem gSig_first_edge i :
    gSig q (i.1.val, i.2) = (markingFirstEdge q i, true) :: markingTail q i := by
  rw [gSig_boundary_path]
  simp only [bdEdge, edgeHop, edgeHopRev, hop, List.cons_append, List.nil_append,
    ordPos, ordNeg, markedBoundaryPos_succ, cV, cE,
    gvc_markedBoundaryPos_false, gvc_markedBoundaryPos_true,
    gvc_markedBoundaryPos_end, gec_markedBoundaryPos]
  rfl

theorem markingBaseFlag_eq_iff i j b c :
    markingBaseFlag q i b = markingBaseFlag q j c ↔ i = j ∧ b = c := by
  constructor
  · intro h
    have ht := congrArg (fun e : MarkingSurfaceEdge q => e.1.2.1) h
    change ({markingBaseCell q, markingBedCell q i b}) =
      {markingBaseCell q, markingBedCell q j c} at ht
    have hm : markingBedCell q i b ∈
        ({markingBaseCell q, markingBedCell q j c} : Finset (MarkingSurfaceCell q)) := by
      rw [← ht]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · cases hm
    · have he := Cell.bed.inj hm
      grind
  · simp_all

theorem markingFirstEdge_injective : Function.Injective (markingFirstEdge q) := fun i j h => ((markingBaseFlag_eq_iff q i j false false).mp h).1

theorem markingFirstEdge_ne_base_true i j :
    markingFirstEdge q i ≠ markingBaseFlag q j true := by
  intro h
  have hf := ((markingBaseFlag_eq_iff q i j false true).mp h).2
  cases hf

theorem markingFirstEdge_ne_mid i j b :
    markingFirstEdge q i ≠ markingMidFlag q j b := by
  intro h
  have hs := congrArg (fun e : MarkingSurfaceEdge q => e.1.1.1) h
  change ({markingBaseCell q}) = {markingMidCell q j} at hs
  have he := Finset.singleton_inj.mp hs
  cases he

theorem markingFirstEdge_ne_bed_base i j b :
    markingFirstEdge q i ≠ markingBedBaseFlag q j b := by
  intro h
  have hs := congrArg (fun e : MarkingSurfaceEdge q => e.1.1.1) h
  change ({markingBaseCell q}) = {markingBedCell q j b} at hs
  have he := Finset.singleton_inj.mp hs
  cases he

theorem markingFirstEdge_ne_bed_mid i j b :
    markingFirstEdge q i ≠ markingBedMidFlag q j b := by
  intro h
  have hs := congrArg (fun e : MarkingSurfaceEdge q => e.1.1.1) h
  change ({markingBaseCell q}) = {markingBedCell q j b} at hs
  have he := Finset.singleton_inj.mp hs
  cases he

/-- No marking's tail uses any distinguished edge, in either orientation. -/
theorem markingTail_avoids_firstEdge i j
    a (ha : a ∈ markingTail q j) :
    a.1 ≠ markingFirstEdge q i := by
  simp only [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (markingFirstEdge_ne_bed_base q i j false).symm
  · exact (markingFirstEdge_ne_bed_mid q i j false).symm
  · exact (markingFirstEdge_ne_mid q i j false).symm
  · exact (markingFirstEdge_ne_mid q i j true).symm
  · exact (markingFirstEdge_ne_bed_mid q i j true).symm
  · exact (markingFirstEdge_ne_bed_base q i j true).symm
  · exact (markingFirstEdge_ne_base_true q i j).symm

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis

open RACG Mirror Comb PresModel BlockFamily
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {α J : Type u}
  (w : J → List (α × Bool)) (att : NeSpx A →o PresPos w) (σ₀ : NeSpx A)
  (cb : List ((orderCx (PresPos w)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))

/-! ### The block over a model built on prescribed relator words -/

/-- The cellular map of the inclusion of the base copy in the quotient. -/
abbrev qInclCxW :=
  orderCxMap (qNew (att := att)) qNew_monotone

/-- The base point of the quotient. -/
abbrev qBasePtW : (orderCx (Qpos A (PresPos w) att)).V :=
  qNew (att := att) (ptBase w)

/-- The cut surface, mapped into the quotient through the block. -/
abbrev surfQW : (NeSpx A) → Qpos A (PresPos w) att :=
  fun σ => qOldIncl (att := att) (posQCube σ)

omit [Fintype V] in
theorem surfQW_monotone : Monotone (surfQW w att) :=
  qOldIncl_monotone.comp posQCube_monotone

/-- The cut surface, mapped into the quotient through the copy of the base. -/
abbrev surfBaseW : (NeSpx A) → Qpos A (PresPos w) att :=
  fun σ => qNew (att σ)

omit [Fintype V] in
theorem surfBaseW_monotone : Monotone (surfBaseW w att) :=
  qNew_monotone.comp att.monotone

/-- The path from the base point of the copy of the base to the block. -/
def cylPathW :=
  mapPath (qInclCxW w att) cb ++ [ordPos (qNew_att_le_qOldIncl σ₀)]

omit [Fintype V] in
theorem isPath_cylPathW (hcb : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
    cb (ptBase w) (att σ₀)) :
    IsPath (orderCx (Qpos A (PresPos w) att)).src (orderCx (Qpos A (PresPos w) att)).tgt
      (cylPathW w att σ₀ cb) (qBasePtW w att) (surfQW w att σ₀) :=
  isPath_append_iff.mpr ⟨_, isPath_mapPath (qInclCxW w att) hcb, isPath_ordPos _⟩

/-- The path from the base point of the copy of the base to the root of the spanning tree. -/
def rootPathW :=
  cylPathW w att σ₀ cb ++
    revPath (mapPath (blockCx A (PresPos w) att) (T.treePath (posQCube σ₀)))

omit [Fintype V] in
theorem isPath_rootPathW (hcb : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
    cb (ptBase w) (att σ₀)) :
    IsPath (orderCx (Qpos A (PresPos w) att)).src (orderCx (Qpos A (PresPos w) att)).tgt
      (rootPathW w att σ₀ cb T) (qBasePtW w att)
      (qOldIncl (att := att) T.root) :=
  (isPath_cylPathW w att σ₀ cb hcb).append
    (isPath_revPath (isPath_mapPath _ (T.treePath_isPath (posQCube σ₀))))

/-- **The geometric loops of the block.** -/
def blockToQW hcb :=
  (pi1Conj (isPath_rootPathW w att σ₀ cb T hcb)).comp
    (pi1Map (blockCx A (PresPos w) att) T.root)

omit [Fintype V] in
/-- **The cylinder computation.** -/
theorem blockToQW_surfLoop
    hcb
    {p : List ((orderCx (NeSpx A)).E × Bool)}
    hp :
    blockToQW w att σ₀ cb T hcb (SpanningTree.loopOf T (isPath_mapPath (surfCx A) hp))
      = pi1Map (qInclCxW w att) (ptBase w)
          (pi1Conj hcb (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p,
            isPath_mapPath _ hp⟩)) := by
  have htp : IsPath (orderCx (QOld A)).src (orderCx (QOld A)).tgt (T.treePath (posQCube σ₀))
      T.root (posQCube σ₀) := T.treePath_isPath _
  have hmtp := isPath_mapPath (blockCx A (PresPos w) att) htp
  have hcyl := isPath_cylPathW w att σ₀ cb hcb
  set X : Pi1 (orderCx (QOld A)) (posQCube σ₀) :=
    Pi1.mk ⟨mapPath (surfCx A) p, isPath_mapPath (surfCx A) hp⟩ with hX
  set Y : Pi1 (orderCx (PresPos w)) (att σ₀) :=
    Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p, isPath_mapPath _ hp⟩ with hY
  set Z : Pi1 (orderCx (Qpos A (PresPos w) att)) (surfBaseW w att σ₀) :=
    Pi1.mk ⟨mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p,
      isPath_mapPath _ hp⟩ with hZ
  have hcancel : Htpy (orderCx (Qpos A (PresPos w) att)) (qBasePtW w att) (surfQW w att σ₀)
      (rootPathW w att σ₀ cb T ++ mapPath (blockCx A (PresPos w) att)
        (T.treePath (posQCube σ₀))) (cylPathW w att σ₀ cb) := by
    have h := (htpy_revPath_append hmtp).congr_append hcyl (isPath_nil' (P := Qpos A (PresPos w) att) (surfQW w att σ₀))
    simpa [rootPathW, List.append_assoc] using h
  have hback : Htpy (orderCx (Qpos A (PresPos w) att)) (qBasePtW w att) (surfBaseW w att σ₀)
      (cylPathW w att σ₀ cb ++ [ordNeg (qNew_att_le_qOldIncl σ₀)])
      (mapPath (qInclCxW w att) cb) := by
    have h := (htpy_ordPos_ordNeg (qNew_att_le_qOldIncl σ₀)).congr_append
      (isPath_mapPath (qInclCxW w att) hcb) (isPath_nil' (P := Qpos A (PresPos w) att) (surfBaseW w att σ₀))
    simpa [cylPathW, List.append_assoc] using h
  have hnat := htpy_loop_mapPath_le (surfBaseW_monotone w att) (surfQW_monotone w att)
    (fun σ => qNew_att_le_qOldIncl σ) hp
  have hE : pi1Map (blockCx A (PresPos w) att) (posQCube σ₀) X
      = pi1Conj (isPath_ordNeg (qNew_att_le_qOldIncl σ₀)) Z := by
    refine Quotient.sound ?_
    show Htpy (orderCx (Qpos A (PresPos w) att)) (surfQW w att σ₀) (surfQW w att σ₀)
      (mapPath (blockCx A (PresPos w) att) (mapPath (surfCx A) p))
      ([ordNeg (qNew_att_le_qOldIncl σ₀)] ++
        mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p ++
        [ordPos (qNew_att_le_qOldIncl σ₀)])
    have hlist : mapPath (blockCx A (PresPos w) att) (mapPath (surfCx A) p)
        = mapPath (orderCxMap (surfQW w att) (surfQW_monotone w att)) p := by
      simp [mapPath, blockCx, surfCx, orderCxMap, List.map_map, Function.comp_def]
    rw [hlist]
    exact hnat
  have hH : Z = pi1Map (qInclCxW w att) (att σ₀) Y := by
    refine Quotient.sound ?_
    show Htpy (orderCx (Qpos A (PresPos w) att)) (surfBaseW w att σ₀) (surfBaseW w att σ₀)
      (mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p)
      (mapPath (qInclCxW w att) (mapPath (orderCxMap att att.monotone) p))
    have hlist : mapPath (qInclCxW w att) (mapPath (orderCxMap att att.monotone) p)
        = mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p := by
      simp [mapPath, orderCxMap, List.map_map, Function.comp_def]
    rw [hlist]
    exact Htpy.refl _
  calc blockToQW w att σ₀ cb T hcb (SpanningTree.loopOf T (isPath_mapPath (surfCx A) hp))
      = pi1Conj (isPath_rootPathW w att σ₀ cb T hcb)
          (pi1Map (blockCx A (PresPos w) att) T.root (pi1Conj htp X)) := rfl
    _ = pi1Conj (isPath_rootPathW w att σ₀ cb T hcb)
          (pi1Conj hmtp (pi1Map (blockCx A (PresPos w) att) (posQCube σ₀) X)) :=
        congrArg _ (pi1Map_pi1Conj (blockCx A (PresPos w) att) htp X)
    _ = pi1Conj ((isPath_rootPathW w att σ₀ cb T hcb).append hmtp)
          (pi1Map (blockCx A (PresPos w) att) (posQCube σ₀) X) :=
        pi1Conj_pi1Conj _ hmtp _
    _ = pi1Conj hcyl (pi1Map (blockCx A (PresPos w) att) (posQCube σ₀) X) :=
        pi1Conj_congr _ hcyl hcancel _
    _ = pi1Conj hcyl (pi1Conj (isPath_ordNeg (qNew_att_le_qOldIncl σ₀)) Z) :=
        congrArg _ hE
    _ = pi1Conj (hcyl.append (isPath_ordNeg (qNew_att_le_qOldIncl σ₀))) Z :=
        pi1Conj_pi1Conj ..
    _ = pi1Conj (isPath_mapPath (qInclCxW w att) hcb) Z :=
        pi1Conj_congr _ (isPath_mapPath (qInclCxW w att) hcb) hback _
    _ = pi1Conj (isPath_mapPath (qInclCxW w att) hcb)
          (pi1Map (qInclCxW w att) (att σ₀) Y) := congrArg _ hH
    _ = pi1Map (qInclCxW w att) (ptBase w) (pi1Conj hcb Y) :=
        (pi1Map_pi1Conj (qInclCxW w att) hcb Y).symm

end FiniteChains.Davis
