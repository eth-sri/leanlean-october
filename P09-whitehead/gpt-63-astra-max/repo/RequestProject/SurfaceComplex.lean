module

public import RequestProject.Chambers

@[expose] public section

noncomputable section

universe u v w
open scoped Classical

namespace FiniteChains.Davis

open RACG Mirror Comb

section
variable {X : Complex2.{u}}

/-! ### The nerve of a partial order: the comparability graph and its flag complex -/
/-! ### A cancellation rule for homotopies -/

/-- Two paths with the same endpoints are homotopic as soon as the loop obtained by following
the first and coming back along the second is null-homotopic. -/
theorem htpy_of_loop_nil {a b : X.V} {p q : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q a b)
    (h : Htpy X a a (p ++ revPath q) []) : Htpy X a b p q := by
  have hrq := isPath_revPath hq
  have h1 : Htpy X a b (p ++ (revPath q ++ q)) q := by
    have hh := h.congr_append (r := ([] : List (X.E × Bool))) rfl hq
    simpa using hh
  have h2 :=
    Htpy.append_congr hp (isPath_append_iff.mpr ⟨a, hrq, hq⟩) (Htpy.refl p)
      (htpy_revPath_append hq)
  have h3 := h2.symm.trans h1
  simpa using h3

/-- Appending a fixed path on the right of a homotopy. -/
theorem htpy_append_right {a b c : X.V} {p q r : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) (hr : IsPath X.src X.tgt r b c) (h : Htpy X a b p q) :
    Htpy X a c (p ++ r) (q ++ r) :=
  Htpy.append_congr hp hr h (Htpy.refl r)

/-- Appending a fixed path on the left of a homotopy. -/
theorem htpy_append_left {a b c : X.V} {p q r : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r a b) (hp : IsPath X.src X.tgt p b c) (h : Htpy X b c p q) :
    Htpy X a c (r ++ p) (r ++ q) :=
  Htpy.append_congr hr hp (Htpy.refl r) h

end

section
variable {P : Type u} [PartialOrder P] [DecidableEq P]

/-- **The comparability graph of a partial order**: two distinct comparable cells are joined. -/
def cmpRel P [PartialOrder P] : CommRel P where
  rel x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  rel_symm := by
    grind
  rel_irrefl := by
    simp

/-- **The simplices of the comparability graph are the chains.** -/
theorem isSimplex_cmpRel_iff {σ : Finset P} :
    IsSimplex (cmpRel P) σ ↔ ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · simp_all
    · exact (h x hx y hy hxy).2
  · intro h x hx y hy hxy
    exact ⟨hxy, h x hx y hy⟩

/-- The chain with one element: a vertex of the barycentric subdivision. -/
def spx1 (x : P) : NeSpx (cmpRel P) :=
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, isSimplex_singleton x⟩

omit [DecidableEq P] in
@[simp] theorem spx1_val (x : P) : (spx1 x).1 = {x} := rfl

/-- The chain with (at most) two elements: an edge of the barycentric subdivision. -/
def spx2 {x y : P} (h : x ≤ y) : NeSpx (cmpRel P) :=
  ⟨{x, y}, ⟨x, by simp⟩, by
    refine isSimplex_cmpRel_iff.2 ?_
    simp_all⟩

@[simp] theorem spx2_val {x y : P} (h : x ≤ y) : (spx2 h).1 = {x, y} := rfl

theorem spx1_le_spx2_left {x y : P} (h : x ≤ y) : spx1 x ≤ spx2 h := by
  intro a ha <;> simp_all

theorem spx1_le_spx2_right {x y : P} (h : x ≤ y) : spx1 y ≤ spx2 h := by
  intro a ha <;> simp_all

/-! ### Paths crossing a chain -/

/-- The two-edge path of the order complex of the chains which goes from the face `a` of the
chain `c` up to `c` and down to its face `b`. -/
def hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :=
  [ordPos ha, ordNeg hb]

omit [DecidableEq P] in
theorem isPath_hop {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (hop ha hb) a b :=
  ⟨rfl, rfl, rfl⟩

/-- The two-edge path which crosses the edge `{x, y}` of the subdivision from `x` to `y`. -/
def edgeHop {x y : P} (h : x ≤ y) :=
  hop (spx1_le_spx2_left h) (spx1_le_spx2_right h)

theorem isPath_edgeHop {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHop h)
      (spx1 x) (spx1 y) :=
  isPath_hop ..

/-- The same edge crossed from `y` to `x`. -/
def edgeHopRev {x y : P} (h : x ≤ y) :=
  hop (spx1_le_spx2_right h) (spx1_le_spx2_left h)

theorem isPath_edgeHopRev {x y : P} (h : x ≤ y) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt (edgeHopRev h)
      (spx1 y) (spx1 x) :=
  isPath_hop ..

theorem revPath_edgeHop {x y : P} (h : x ≤ y) : revPath (edgeHop h) = edgeHopRev h := rfl

theorem revPath_edgeHopRev {x y : P} (h : x ≤ y) : revPath (edgeHopRev h) = edgeHop h := rfl

/-! ### The star of a cell -/

/-- The chains all of whose elements are faces of the cell `t`: the closed star of `t` in the
barycentric subdivision. -/
def StarCh t (σ : NeSpx (cmpRel P)) := ∀ x ∈ σ.1, x ≤ t

omit [DecidableEq P] in
theorem starCh_spx1 {t x : P} (h : x ≤ t) : StarCh t (spx1 x) := by
  intro a ha <;> simp_all

theorem starCh_spx2 {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    StarCh t (spx2 hxy) := by
  intro a ha
  grind [spx2_val]

/-- The chain obtained by adding the cell `t` to a chain of its star. -/
def insCh (t : P) σ (hσ : StarCh t σ) : NeSpx (cmpRel P) :=
  ⟨insert t σ.1, ⟨t, Finset.mem_insert_self ..⟩, by
    refine isSimplex_cmpRel_iff.2 ?_
    intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · aesop
    · rcases hb with rfl | hb
      · exact Or.inl (hσ a ha)
      · exact isSimplex_cmpRel_iff.1 σ.2.2 a ha b hb⟩

/-- **The filling tool.**  A loop of the subdivision all of whose chains consist of faces of one
fixed cell `t` is null-homotopic: the closed star of a cell is a cone. -/
theorem htpy_nil_of_star t {v : NeSpx (cmpRel P)} (hv : StarCh t v)
    {l : List ((orderCx (NeSpx (cmpRel P))).E × Bool)}
    (hp : IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt l v v)
    (hl : PathIn (StarCh t) l) :
    Htpy (orderCx (NeSpx (cmpRel P))) v v l [] := by
  refine htpy_nil_of_pathIn_cone (fun σ => insCh t σ.1 σ.2) ?_ ?_ (spx1 t) ?_ hv hp hl
  · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ (h : σ.1 ⊆ τ.1)
    exact Finset.insert_subset_insert _ h
  · rintro ⟨σ, hσ⟩
    exact Finset.subset_insert t σ.1
  · rintro ⟨σ, hσ⟩ a ha
    simp only [spx1_val, Finset.mem_singleton] at ha
    subst ha
    exact Finset.mem_insert_self ..

omit [DecidableEq P] in
/-- A two-edge path inside the star of `t`. -/
theorem pathIn_hop {t : P} {a b c : NeSpx (cmpRel P)} (ha : a ≤ c) (hb : b ≤ c)
    (hc : StarCh t c) : PathIn (StarCh t) (hop ha hb) := by
  have hA := fun x hx => hc x (ha hx)
  have hB := fun x hx => hc x (hb hx)
  intro e he
  simp only [hop, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  exacts [⟨hA, hc⟩, ⟨hB, hc⟩]

/-- The path crossing an edge of the subdivision stays in the star of any cell dominating the
two endpoints. -/
theorem pathIn_edgeHop {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    PathIn (StarCh t) (edgeHop hxy) :=
  pathIn_hop _ _ (starCh_spx2 hxy hx hy)

theorem pathIn_edgeHopRev {t x y : P} (hxy : x ≤ y) (hx : x ≤ t) (hy : y ≤ t) :
    PathIn (StarCh t) (edgeHopRev hxy) :=
  pathIn_hop _ _ (starCh_spx2 hxy hx hy)

omit [DecidableEq P] in
theorem pathIn_append' {A : NeSpx (cmpRel P) → Prop} {l l' : List ((orderCx (NeSpx (cmpRel P))).E × Bool)}
    (h : PathIn A l) (h' : PathIn A l') : PathIn A (l ++ l') := by
  intro e he
  rcases List.mem_append.1 he with hh | hh
  exacts [h e hh, h' e hh]

/-! ### The largest element of a chain -/

theorem exists_greatest_chain {σ : Finset P} (hne : σ.Nonempty)
    (hch : ∀ x ∈ σ, ∀ y ∈ σ, x ≤ y ∨ y ≤ x) : ∃ m, m ∈ σ ∧ ∀ x ∈ σ, x ≤ m := by
  induction σ using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty <;> grind

/-- **The largest cell of a nonempty chain.** -/
def chainMax (σ : NeSpx (cmpRel P)) :=
  Classical.choose (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))

theorem chainMax_mem (σ : NeSpx (cmpRel P)) : chainMax σ ∈ σ.1 :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).1

theorem le_chainMax σ {x : P} (hx : x ∈ σ.1) : x ≤ chainMax σ :=
  (Classical.choose_spec (exists_greatest_chain σ.2.1 (isSimplex_cmpRel_iff.1 σ.2.2))).2 x hx

theorem chainMax_monotone : Monotone (chainMax (P := P)) := fun σ τ h => le_chainMax τ (h (chainMax_mem σ))

@[simp] theorem chainMax_spx1 (x : P) : chainMax (spx1 x) = x := by
  simpa using chainMax_mem (spx1 x)

@[simp] theorem chainMax_spx2 {x y : P} (h : x ≤ y) : chainMax (spx2 h) = y := by
  have hmem := chainMax_mem (spx2 h)
  have hy : y ≤ chainMax (spx2 h) := le_chainMax (spx2 h) (by simp)
  grind [spx2_val]

/-- **The attaching map induced by a monotone labelling of the cells.** -/
def nerveAtt {X : Type v} [Preorder X] (g : P →o X) : NeSpx (cmpRel P) →o X :=
  ⟨fun σ => g (chainMax σ), g.monotone.comp chainMax_monotone⟩

@[simp] theorem nerveAtt_spx1 {X : Type v} [Preorder X] (g : P →o X) x :
    nerveAtt g (spx1 x) = g x := by simp [nerveAtt]

@[simp] theorem nerveAtt_spx2 {X : Type v} [Preorder X] (g : P →o X) {x y : P} (h : x ≤ y) :
    nerveAtt g (spx2 h) = g y := by simp [nerveAtt]

end

/-! ### The face poset of a polygon with identified boundary -/

/-- The cells of the polygon with identified boundary. -/
inductive Cell (κ ι : Type u) (M : ℕ) : Type u
  /-- A vertex of the identified boundary. -/
  | vtx (v : κ) : Cell κ ι M
  /-- An edge of the identified boundary. -/
  | bed (e : ι) : Cell κ ι M
  /-- A vertex of the collar. -/
  | cvx (p : Fin M) : Cell κ ι M
  /-- An edge of the collar. -/
  | ced (p : Fin M) : Cell κ ι M
  /-- The edge joining the boundary vertex at `p` to the collar vertex at `p`. -/
  | dia (p : Fin M) : Cell κ ι M
  /-- The edge joining the boundary vertex at `p` to the collar vertex at `p+1`. -/
  | gdi (p : Fin M) : Cell κ ι M
  /-- The triangle on the boundary edge at `p` and the collar vertex at `p+1`. -/
  | tr1 (p : Fin M) : Cell κ ι M
  /-- The triangle on the collar edge at `p` and the boundary vertex at `p`. -/
  | tr2 (p : Fin M) : Cell κ ι M
  /-- The centre of the polygon. -/
  | ctr : Cell κ ι M
  /-- The radius from the centre to the collar vertex at `p`. -/
  | rad (p : Fin M) : Cell κ ι M
  /-- The triangle of the fan on the collar edge at `p`. -/
  | inn (p : Fin M) : Cell κ ι M
  deriving DecidableEq

end FiniteChains.Davis

namespace FiniteChains.Davis.Cell

open RACG Mirror Comb
variable {κ ι : Type u} {M : ℕ}

/-- The dimension of a cell. -/
def rk : Cell κ ι M → ℕ
  | vtx _ => 0
  | bed _ => 1
  | cvx _ => 0
  | ced _ => 1
  | dia _ => 1
  | gdi _ => 1
  | tr1 _ => 2
  | tr2 _ => 2
  | ctr => 0
  | rad _ => 1
  | inn _ => 2

instance [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] :
    Fintype (Cell κ ι M) where
  elems :=
    (Finset.univ.image vtx) ∪ (Finset.univ.image bed) ∪ (Finset.univ.image cvx) ∪
      (Finset.univ.image ced) ∪ (Finset.univ.image dia) ∪ (Finset.univ.image gdi) ∪
      (Finset.univ.image tr1) ∪ (Finset.univ.image tr2) ∪ {ctr} ∪
      (Finset.univ.image rad) ∪ (Finset.univ.image inn)
  complete := by
    intro x
    cases x <;> simp

end FiniteChains.Davis.Cell

namespace FiniteChains.Davis

section

open RACG Mirror Comb
variable {κ ι : Type u} {M : ℕ} [NeZero M]
open Cell

/-- **The strict face order of the polygon with identified boundary.** -/
def plt (vc : Fin M → κ) (ec : Fin M → ι) : Cell κ ι M → Cell κ ι M → Prop
  | vtx v, bed e => ∃ i, ec i = e ∧ (vc i = v ∨ vc (i + 1) = v)
  | vtx v, dia p => vc p = v
  | vtx v, gdi p => vc p = v
  | cvx q, ced r => q = r ∨ q = r + 1
  | cvx q, dia r => q = r
  | cvx q, gdi r => q = r + 1
  | cvx q, rad r => q = r
  | ctr, rad _ => True
  | bed e, tr1 p => e = ec p
  | ced r, tr2 p => r = p
  | ced r, inn p => r = p
  | dia r, tr1 p => r = p + 1
  | dia r, tr2 p => r = p
  | gdi r, tr1 p => r = p
  | gdi r, tr2 p => r = p
  | rad r, inn p => r = p ∨ r = p + 1
  | vtx v, tr1 p => vc p = v ∨ vc (p + 1) = v
  | vtx v, tr2 p => vc p = v
  | cvx q, tr1 p => q = p + 1
  | cvx q, tr2 p => q = p ∨ q = p + 1
  | cvx q, inn p => q = p ∨ q = p + 1
  | ctr, inn _ => True
  | _, _ => False

variable {vc : Fin M → κ} {ec : Fin M → ι}

theorem rk_lt_of_plt {x y : Cell κ ι M} (h : plt vc ec x y) : x.rk < y.rk := by
  cases x <;> cases y <;> simp_all [plt, rk]

theorem plt_irrefl x : ¬ plt vc ec x x := fun h => absurd (rk_lt_of_plt h) (by omega)

omit [NeZero M] in
theorem rk_le_two (x : Cell κ ι M) : x.rk ≤ 2 := by cases x <;> simp [rk]

theorem plt_asymm {x y : Cell κ ι M} (h : plt vc ec x y) : ¬ plt vc ec y x := by
  intro h'
  have := rk_lt_of_plt h
  have := rk_lt_of_plt h'
  omega

/-- **The compatibility of the identification of the boundary with the identification of its
endpoints**: two positions of the polygon carrying the same edge of the surface carry, in one of
the two orders, the same pair of endpoints. -/
def Compat (vc : Fin M → κ) (ec : Fin M → ι) :=
  ∀ i j : Fin M, ec i = ec j →
    (vc i = vc j ∧ vc (i + 1) = vc (j + 1)) ∨ (vc i = vc (j + 1) ∧ vc (i + 1) = vc j)

set_option maxHeartbeats 500000 in
theorem plt_trans (hc : Compat vc ec) {x y z : Cell κ ι M} (hxy : plt vc ec x y)
    (hyz : plt vc ec y z) : plt vc ec x z := by
  have hy : y.rk = 1 := by
    have := rk_lt_of_plt hxy
    have := rk_lt_of_plt hyz
    have := rk_le_two z
    omega
  unfold Compat at hc
  cases y <;> simp [rk] at hy
  all_goals cases x <;> simp [plt] at hxy
  all_goals cases z <;> simp [plt] at hyz ⊢ <;> grind

/-! ### The face poset -/

/-- **The face poset of the polygon with identified boundary.** -/
def SCell (_vc : Fin M → κ) (_ec : Fin M → ι) (_hc : Compat vc ec) := Cell κ ι M

variable (vc ec) in
/-- The order of the face poset: equality or a strict face. -/
def sle (_hc : Compat vc ec) (x y : Cell κ ι M) := x = y ∨ plt vc ec x y

instance instPartialOrderSCell (hc : Compat vc ec) : PartialOrder (SCell vc ec hc) where
  le x y := sle vc ec hc x y
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    rcases hbc with rfl | h2
    · exact Or.inr h1
    exact Or.inr (plt_trans hc h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    rcases hba with rfl | h2
    · rfl
    exact absurd h2 (plt_asymm h1)

instance instDecidableEqSCell [DecidableEq κ] [DecidableEq ι] (hc : Compat vc ec) :
    DecidableEq (SCell vc ec hc) := inferInstanceAs (DecidableEq (Cell κ ι M))

instance instFintypeSCell [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hc : Compat vc ec) : Fintype (SCell vc ec hc) := inferInstanceAs (Fintype (Cell κ ι M))

variable (vc ec)

/-- A cell of the poset, from a cell of the polygon. -/
def toS (hc : Compat vc ec) (x : Cell κ ι M) : SCell vc ec hc := x

variable {vc ec} in
theorem le_of_plt hc {x y : Cell κ ι M} (h : plt vc ec x y) :
    toS vc ec hc x ≤ toS vc ec hc y := Or.inr h

end

section

open RACG Mirror Comb Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι] {vc : Fin M → κ}
  {ec : Fin M → ι}

/-! ### The cells of the surface poset, their incidences and the paths of the subdivision -/

/-- The barycentric subdivision of the triangulation of the surface, as a two-complex: the order
complex of the poset of nonempty chains of cells. -/
abbrev sdCx (hc : Compat vc ec) :=
  orderCx (NeSpx (cmpRel (SCell vc ec hc)))

/-! ### The cells -/

/-- The boundary vertex at the position `p`. -/
def cV hc p := toS vc ec hc (vtx (vc p))

/-- The boundary edge at the position `p`. -/
def cE hc p := toS vc ec hc (bed (ec p))

/-- The collar vertex at the position `p`. -/
def cW hc p := toS vc ec hc (cvx p)

/-- The collar edge at the position `p`. -/
def cF hc p := toS vc ec hc (ced p)

/-- The edge from the boundary vertex at `p` to the collar vertex at `p`. -/
def cD hc p := toS vc ec hc (dia p)

/-- The edge from the boundary vertex at `p` to the collar vertex at `p+1`. -/
def cG hc p := toS vc ec hc (gdi p)

/-- The outer triangle at the position `p`. -/
def cT1 hc p := toS vc ec hc (tr1 p)

/-- The inner triangle of the collar at the position `p`. -/
def cT2 hc p := toS vc ec hc (tr2 p)

/-- The centre of the polygon. -/
def cC hc := toS vc ec hc ctr

/-- The radius at the position `p`. -/
def cR hc p := toS vc ec hc (rad p)

/-- The triangle of the fan at the position `p`. -/
def cI hc p := toS vc ec hc (inn p)

variable (hc : Compat vc ec)

section

omit [DecidableEq κ] [DecidableEq ι]

/-! ### The incidences -/

theorem cV_le_cE p : cV hc p ≤ cE hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc p)) (bed (ec p)) from ⟨p, rfl, Or.inl rfl⟩)

theorem cV1_le_cE p : cV hc (p + 1) ≤ cE hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc (p + 1))) (bed (ec p)) from ⟨p, rfl, Or.inr rfl⟩)

theorem cV_le_cD p : cV hc p ≤ cD hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc p)) (dia p) from rfl)

theorem cW_le_cD p : cW hc p ≤ cD hc p :=
  le_of_plt hc (show plt vc ec (cvx p) (dia p) from rfl)

theorem cV_le_cG p : cV hc p ≤ cG hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc p)) (gdi p) from rfl)

theorem cW1_le_cG p : cW hc (p + 1) ≤ cG hc p :=
  le_of_plt hc (show plt vc ec (cvx (p + 1)) (gdi p) from rfl)

theorem cW_le_cF p : cW hc p ≤ cF hc p :=
  le_of_plt hc (show plt vc ec (cvx p) (ced p) from Or.inl rfl)

theorem cW1_le_cF p : cW hc (p + 1) ≤ cF hc p :=
  le_of_plt hc (show plt vc ec (cvx (p + 1)) (ced p) from Or.inr rfl)

theorem cC_le_cR p : cC hc ≤ cR hc p :=
  le_of_plt hc (show plt vc ec ctr (rad p) from trivial)

theorem cW_le_cR p : cW hc p ≤ cR hc p :=
  le_of_plt hc (show plt vc ec (cvx p) (rad p) from rfl)

/-! ### The faces of the three triangles -/

theorem cE_le_cT1 p : cE hc p ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (bed (ec p)) (tr1 p) from rfl)

theorem cD1_le_cT1 p : cD hc (p + 1) ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (dia (p + 1)) (tr1 p) from rfl)

theorem cG_le_cT1 p : cG hc p ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (gdi p) (tr1 p) from rfl)

theorem cV_le_cT1 p : cV hc p ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc p)) (tr1 p) from Or.inl rfl)

theorem cV1_le_cT1 p : cV hc (p + 1) ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc (p + 1))) (tr1 p) from Or.inr rfl)

theorem cW1_le_cT1 p : cW hc (p + 1) ≤ cT1 hc p :=
  le_of_plt hc (show plt vc ec (cvx (p + 1)) (tr1 p) from rfl)

theorem cD_le_cT2 p : cD hc p ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (dia p) (tr2 p) from rfl)

theorem cF_le_cT2 p : cF hc p ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (ced p) (tr2 p) from rfl)

theorem cG_le_cT2 p : cG hc p ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (gdi p) (tr2 p) from rfl)

theorem cV_le_cT2 p : cV hc p ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (vtx (vc p)) (tr2 p) from rfl)

theorem cW_le_cT2 p : cW hc p ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (cvx p) (tr2 p) from Or.inl rfl)

theorem cW1_le_cT2 p : cW hc (p + 1) ≤ cT2 hc p :=
  le_of_plt hc (show plt vc ec (cvx (p + 1)) (tr2 p) from Or.inr rfl)

theorem cR_le_cI p : cR hc p ≤ cI hc p :=
  le_of_plt hc (show plt vc ec (rad p) (inn p) from Or.inl rfl)

theorem cR1_le_cI p : cR hc (p + 1) ≤ cI hc p :=
  le_of_plt hc (show plt vc ec (rad (p + 1)) (inn p) from Or.inr rfl)

theorem cF_le_cI p : cF hc p ≤ cI hc p :=
  le_of_plt hc (show plt vc ec (ced p) (inn p) from rfl)

theorem cC_le_cI p : cC hc ≤ cI hc p :=
  le_of_plt hc (show plt vc ec ctr (inn p) from trivial)

theorem cW_le_cI p : cW hc p ≤ cI hc p :=
  le_of_plt hc (show plt vc ec (cvx p) (inn p) from Or.inl rfl)

theorem cW1_le_cI p : cW hc (p + 1) ≤ cI hc p :=
  le_of_plt hc (show plt vc ec (cvx (p + 1)) (inn p) from Or.inr rfl)

end

/-! ### The paths -/

/-- The boundary edge at `p`, crossed from the vertex at `p` to the vertex at `p+1`. -/
def bdEdge p :=
  edgeHop (cV_le_cE hc p) ++ edgeHopRev (cV1_le_cE hc p)

/-- From the collar vertex at `p` to the boundary vertex at `p`. -/
def delta p :=
  edgeHop (cW_le_cD hc p) ++ edgeHopRev (cV_le_cD hc p)

/-- Along the collar, from `p` to `p+1`. -/
def gam p :=
  edgeHop (cW_le_cF hc p) ++ edgeHopRev (cW1_le_cF hc p)

/-- The diagonal, from the boundary vertex at `p` to the collar vertex at `p+1`. -/
def gg p :=
  edgeHop (cV_le_cG hc p) ++ edgeHopRev (cW1_le_cG hc p)

/-- From the centre to the collar vertex at `p`. -/
def alph p :=
  edgeHop (cC_le_cR hc p) ++ edgeHopRev (cW_le_cR hc p)

/-- From the centre to the boundary vertex at `p`. -/
def ray p :=
  alph hc p ++ delta hc p

theorem isPath_bdEdge p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (bdEdge hc p)
      (spx1 (cV hc p)) (spx1 (cV hc (p + 1))) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

theorem isPath_delta p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (delta hc p)
      (spx1 (cW hc p)) (spx1 (cV hc p)) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

theorem isPath_gam p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (gam hc p)
      (spx1 (cW hc p)) (spx1 (cW hc (p + 1))) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

theorem isPath_gg p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (gg hc p)
      (spx1 (cV hc p)) (spx1 (cW hc (p + 1))) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

theorem isPath_alph p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (alph hc p)
      (spx1 (cC hc)) (spx1 (cW hc p)) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

theorem isPath_ray p :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (ray hc p)
      (spx1 (cC hc)) (spx1 (cV hc p)) :=
  (isPath_alph hc p).append (isPath_delta hc p)

/-! ### The paths inside the stars of the three triangles -/

theorem pathIn_bdEdge_T1 p :
    PathIn (StarCh (cT1 hc p)) (bdEdge hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cV_le_cT1 hc p) (cE_le_cT1 hc p))
    (pathIn_edgeHopRev _ (cV1_le_cT1 hc p) (cE_le_cT1 hc p))

theorem pathIn_gg_T1 p : PathIn (StarCh (cT1 hc p)) (gg hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cV_le_cT1 hc p) (cG_le_cT1 hc p))
    (pathIn_edgeHopRev _ (cW1_le_cT1 hc p) (cG_le_cT1 hc p))

theorem pathIn_delta1_T1 p : PathIn (StarCh (cT1 hc p)) (delta hc (p + 1)) :=
  pathIn_append' (pathIn_edgeHop _ (cW1_le_cT1 hc p) (cD1_le_cT1 hc p))
    (pathIn_edgeHopRev _ (cV1_le_cT1 hc p) (cD1_le_cT1 hc p))

theorem pathIn_delta_T2 p : PathIn (StarCh (cT2 hc p)) (delta hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cW_le_cT2 hc p) (cD_le_cT2 hc p))
    (pathIn_edgeHopRev _ (cV_le_cT2 hc p) (cD_le_cT2 hc p))

theorem pathIn_gam_T2 p : PathIn (StarCh (cT2 hc p)) (gam hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cW_le_cT2 hc p) (cF_le_cT2 hc p))
    (pathIn_edgeHopRev _ (cW1_le_cT2 hc p) (cF_le_cT2 hc p))

theorem pathIn_gg_T2 p : PathIn (StarCh (cT2 hc p)) (gg hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cV_le_cT2 hc p) (cG_le_cT2 hc p))
    (pathIn_edgeHopRev _ (cW1_le_cT2 hc p) (cG_le_cT2 hc p))

theorem pathIn_alph_I p : PathIn (StarCh (cI hc p)) (alph hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cC_le_cI hc p) (cR_le_cI hc p))
    (pathIn_edgeHopRev _ (cW_le_cI hc p) (cR_le_cI hc p))

theorem pathIn_alph1_I p : PathIn (StarCh (cI hc p)) (alph hc (p + 1)) :=
  pathIn_append' (pathIn_edgeHop _ (cC_le_cI hc p) (cR1_le_cI hc p))
    (pathIn_edgeHopRev _ (cW1_le_cI hc p) (cR1_le_cI hc p))

theorem pathIn_gam_I p : PathIn (StarCh (cI hc p)) (gam hc p) :=
  pathIn_append' (pathIn_edgeHop _ (cW_le_cI hc p) (cF_le_cI hc p))
    (pathIn_edgeHopRev _ (cW1_le_cI hc p) (cF_le_cI hc p))

/-! ### The polygon is filled: the boundary loop of the surface bounds -/
/-! ### The three elementary homotopies -/

/-- **Crossing the boundary edge at `p`** is homotopic to going to the collar vertex at `p+1`
along the diagonal and coming back to the boundary: the homotopy is the triangle `tr1 p`. -/
theorem htpy_bdEdge p :
    Htpy (sdCx hc) (spx1 (cV hc p)) (spx1 (cV hc (p + 1)))
      (bdEdge hc p) (gg hc p ++ delta hc (p + 1)) := by
  refine htpy_of_loop_nil (isPath_bdEdge hc p)
    ((isPath_gg hc p).append (isPath_delta hc (p + 1))) ?_
  refine htpy_nil_of_star (cT1 hc p) (starCh_spx1 (cV_le_cT1 hc p)) ?_ ?_
  · exact (isPath_bdEdge hc p).append
      (isPath_revPath ((isPath_gg hc p).append (isPath_delta hc (p + 1))))
  · exact pathIn_append' (pathIn_bdEdge_T1 hc p)
      (pathIn_revPath (pathIn_append' (pathIn_gg_T1 hc p) (pathIn_delta1_T1 hc p)))

/-- **The diagonal is homotopic to the path through the collar**: the homotopy is the triangle
`tr2 p`. -/
theorem htpy_gg p :
    Htpy (sdCx hc) (spx1 (cV hc p)) (spx1 (cW hc (p + 1)))
      (revPath (delta hc p) ++ gam hc p) (gg hc p) := by
  refine htpy_of_loop_nil ((isPath_revPath (isPath_delta hc p)).append (isPath_gam hc p))
    (isPath_gg hc p) ?_
  refine htpy_nil_of_star (cT2 hc p) (starCh_spx1 (cV_le_cT2 hc p)) ?_ ?_
  · exact ((isPath_revPath (isPath_delta hc p)).append (isPath_gam hc p)).append
      (isPath_revPath (isPath_gg hc p))
  · exact pathIn_append'
      (pathIn_append' (pathIn_revPath (pathIn_delta_T2 hc p)) (pathIn_gam_T2 hc p))
      (pathIn_revPath (pathIn_gg_T2 hc p))

/-- **The fan contracts the collar**: the ray to the collar vertex at `p` followed by the collar
edge is homotopic to the ray to the collar vertex at `p+1`; the homotopy is the triangle
`inn p`. -/
theorem htpy_alph p :
    Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cW hc (p + 1)))
      (alph hc p ++ gam hc p) (alph hc (p + 1)) := by
  refine htpy_of_loop_nil ((isPath_alph hc p).append (isPath_gam hc p))
    (isPath_alph hc (p + 1)) ?_
  refine htpy_nil_of_star (cI hc p) (starCh_spx1 (cC_le_cI hc p)) ?_ ?_
  · exact ((isPath_alph hc p).append (isPath_gam hc p)).append
      (isPath_revPath (isPath_alph hc (p + 1)))
  · exact pathIn_append' (pathIn_append' (pathIn_alph_I hc p) (pathIn_gam_I hc p))
      (pathIn_revPath (pathIn_alph1_I hc p))

/-! ### The rays sweep the polygon -/

/-- **One step of the sweep**: the ray to the boundary vertex at `p`, followed by the boundary
edge at `p`, is homotopic to the ray to the boundary vertex at `p+1`. -/
theorem htpy_ray_step p :
    Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (ray hc p ++ bdEdge hc p) (ray hc (p + 1)) := by
  have hA := htpy_bdEdge hc p
  have hB := htpy_gg hc p
  have hC := htpy_alph hc p
  -- the collar edge replaces the diagonal
  have hD : Htpy (sdCx hc) (spx1 (cW hc p)) (spx1 (cW hc (p + 1)))
      (delta hc p ++ gg hc p) (gam hc p) := by
    have h1 :=
      htpy_append_left (isPath_delta hc p) (isPath_gg hc p) hB.symm
    have h3 :=
      htpy_append_right ((isPath_delta hc p).append (isPath_revPath (isPath_delta hc p)))
        (isPath_gam hc p) (htpy_append_revPath (isPath_delta hc p))
    refine h1.trans ?_
    assumption
  have e1 := htpy_append_left (isPath_ray hc p) (isPath_bdEdge hc p) hA
  have e2 : Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (alph hc p ++ (delta hc p ++ (gg hc p ++ delta hc (p + 1))))
      (alph hc p ++ (gam hc p ++ delta hc (p + 1))) := by
    have inner :=
      htpy_append_right ((isPath_delta hc p).append (isPath_gg hc p))
        (isPath_delta hc (p + 1)) hD
    exact htpy_append_left (isPath_alph hc p) (((isPath_delta hc p).append (isPath_gg hc p)).append (isPath_delta hc (p + 1))) inner
  have e3 := htpy_append_right ((isPath_alph hc p).append (isPath_gam hc p)) (isPath_delta hc (p + 1)) hC
  exact e1.trans (e2.trans e3)

/-! ### The boundary loop -/

/-- The position `n` of the boundary, read cyclically. -/
def cyc M [NeZero M] (n : ℕ) : Fin M := ⟨n % M, Nat.mod_lt _ (NeZero.pos M)⟩

theorem cyc_succ n : cyc M (n + 1) = cyc M n + 1 := by
  apply Fin.ext
  show (n + 1) % M = (n % M + 1 % M) % M
  rw [← Nat.add_mod]

theorem cyc_self : cyc M M = cyc M 0 := by
  apply Fin.ext
  show M % M = 0 % M
  simp

/-- **The boundary path**: the first `n` edges of the boundary of the polygon. -/
def bdPath : ℕ → List ((sdCx hc).E × Bool)
  | 0 => []
  | n + 1 => bdPath n ++ bdEdge hc (cyc M n)

theorem isPath_bdPath n :
    IsPath (sdCx hc).src (sdCx hc).tgt (bdPath hc n)
      (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := ih.append (isPath_bdEdge hc (cyc M n))
      rw [← cyc_succ] at h
      exact h

/-- **The boundary path is swept by the rays.** -/
theorem htpy_bdPath n :
    Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M n)))
      (bdPath hc n) (revPath (ray hc (cyc M 0)) ++ ray hc (cyc M n)) := by
  induction n with
  | zero => exact (htpy_revPath_append (isPath_ray hc (cyc M 0))).symm
  | succ n ih =>
      have h1 :=
        htpy_append_right (isPath_bdPath hc n) (isPath_bdEdge hc (cyc M n)) ih
      have h2 :=
        htpy_append_left (isPath_revPath (isPath_ray hc (cyc M 0)))
          ((isPath_ray hc (cyc M n)).append (isPath_bdEdge hc (cyc M n)))
          (htpy_ray_step hc (cyc M n))
      have h3 : Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M n + 1)))
          (bdPath hc (n + 1)) (revPath (ray hc (cyc M 0)) ++ ray hc (cyc M n + 1)) := by
        refine (show Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M n + 1)))
            (bdPath hc (n + 1))
            (revPath (ray hc (cyc M 0)) ++ (ray hc (cyc M n) ++ bdEdge hc (cyc M n)))
          from by assumption).trans h2
      simp_all [cyc_succ]

/-- **The boundary of the polygon bounds**: the loop which goes once around the boundary of the
polygon, based at the vertex of the position `0`, is null-homotopic in the barycentric
subdivision of the triangulation of the surface. -/
theorem htpy_bdLoop_nil :
    Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M 0))) (bdPath hc M) [] := by
  have h := htpy_bdPath hc M
  rw [cyc_self] at h
  exact h.trans (htpy_revPath_append (isPath_ray hc (cyc M 0)))

end

section

open RACG Mirror Comb
variable {P : Type u} [PartialOrder P] [DecidableEq P] {G : Type v} [Group G]
  (c : OrdCocycle (NeSpx (cmpRel P)) G)

/-! Recover a nonabelian cocycle on a face poset from its actual subdivision. -/

theorem edgeHop_comp_htpy {a b d : P} (hab : a ≤ b) (hbd : b ≤ d) :
    Htpy (orderCx (NeSpx (cmpRel P))) (spx1 a) (spx1 d)
      (edgeHop hab ++ edgeHop hbd) (edgeHop (hab.trans hbd)) := by
  apply htpy_of_loop_nil ((isPath_edgeHop hab).append (isPath_edgeHop hbd))
    (isPath_edgeHop (hab.trans hbd))
  apply htpy_nil_of_star d (starCh_spx1 (hab.trans hbd))
  · exact ((isPath_edgeHop hab).append (isPath_edgeHop hbd)).append
      (isPath_revPath (isPath_edgeHop (hab.trans hbd)))
  · exact pathIn_append
      (pathIn_append (pathIn_edgeHop hab (hab.trans hbd) hbd)
        (pathIn_edgeHop hbd hbd le_rfl))
      (pathIn_revPath (pathIn_edgeHop (hab.trans hbd) (hab.trans hbd) le_rfl))

def barycentricCocycle : OrdCocycle P G where
  val a b := if h : a ≤ b then c.readPath (edgeHop h) else 1
  comp hab hbd := by
    simp only [dif_pos hab, dif_pos hbd, dif_pos (hab.trans hbd)]
    exact (c.readPath_append ..).symm.trans (c.readPath_htpy (edgeHop_comp_htpy hab hbd))

theorem barycentricCocycle_val {a b : P} (h : a ≤ b) :
    (barycentricCocycle c).val a b = c.readPath (edgeHop h) := by
  simp_all [barycentricCocycle]

theorem edgeHop_read_via {a b : P} (hab : a ≤ b) σ
    (ha : a ∈ σ.1) (hb : b ∈ σ.1) :
    c.readPath (edgeHop hab) = c.val (spx1 a) σ * (c.val (spx1 b) σ)⁻¹ := by
  have hσ : spx2 hab ≤ σ := by
    intro x hx
    grind [spx2_val]
  rw [← c.comp (spx1_le_spx2_left hab) hσ,
    ← c.comp (spx1_le_spx2_right hab) hσ]
  simp [edgeHop, hop, OrdCocycle.readPath_cons, OrdCocycle.readPath_nil, OrdCocycle.readGerm_ordPos, OrdCocycle.readGerm_ordNeg, mul_one]

variable {Ω : Type w} [MulAction G Ω]

def barycentricSection (s : P → Ω) (σ : NeSpx (cmpRel P)) :=
  (c.val (spx1 (chainMax σ)) σ)⁻¹ • s (chainMax σ)

/-- A flat section on the original face poset gives a flat section on the
actual subdivision, not merely an agreement on selected generators. -/
theorem barycentricSection_flat (s : P → Ω)
    (hs : (barycentricCocycle c).IsFlatSection s) :
    c.IsFlatSection (barycentricSection c s) := by
  intro σ τ hστ
  have hm : spx1 (chainMax σ) ≤ σ := by
    intro x hx
    simp only [spx1_val, Finset.mem_singleton] at hx
    subst x
    exact chainMax_mem σ
  have hread := hs (chainMax_monotone hστ)
  rw [barycentricCocycle_val c (chainMax_monotone hστ),
    edgeHop_read_via c (chainMax_monotone hστ) τ
      (hστ (chainMax_mem σ)) (chainMax_mem τ)] at hread
  unfold barycentricSection
  rw [← c.comp hm hστ, mul_smul] at hread
  have he := congrArg (fun z => (c.val (spx1 (chainMax σ)) σ)⁻¹ • z) hread
  simpa only [mul_smul, inv_smul_smul] using he

theorem barycentricSection_spx1 (s : P → Ω) a :
    barycentricSection c s (spx1 a) = s a := by
  simp [barycentricSection]

end

section

open RACG Mirror Comb PresModel
variable {α : Type u}

/-! ### A concrete attaching map: the cycle that spells a prescribed word -/
/-! ### The cycle graph -/
/-! ### The labels -/

/-- The label of the vertex at the position `p` of the cycle: even positions are corners of the
word and carry the base vertex of the rose, odd positions are midpoints of letters and carry the
midpoint of the loop of the corresponding generator. -/
def vertLab (l : List (α × Bool)) p :=
  if p % 2 = 0 then Rose.base
  else
    match l[p / 2]? with
    | some q => Rose.mid q.1
    | none => Rose.base

/-- The label of the edge joining the positions `p` and `p+1` of the cycle: the first half of the
letter `p/2` for even `p`, its second half for odd `p`, the halves being taken in the order
prescribed by the sign of the letter. -/
def edgeLab (l : List (α × Bool)) p :=
  match l[p / 2]? with
  | some q => Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2)
  | none => Rose.base

@[simp] theorem vertLab_of_even {l : List (α × Bool)} {p : ℕ} (hp : p % 2 = 0) :
    vertLab l p = Rose.base := if_pos hp

theorem vertLab_of_odd {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hp : p % 2 = 1)
    (hq : l[p / 2]? = some q) : vertLab l p = Rose.mid q.1 := by
  simp_all [vertLab]

theorem edgeLab_eq {l : List (α × Bool)} {p : ℕ} {q : α × Bool} (hq : l[p / 2]? = some q) :
    edgeLab l p = Rose.edg q.1 (if p % 2 = 0 then !q.2 else q.2) := by
  simp_all [edgeLab]

theorem getElem?_half {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    ∃ q, l[p / 2]? = some q :=
  ⟨l[p / 2]'(by omega), List.getElem?_eq_getElem (by omega)⟩

/-- The vertex at a position lies under the edge that starts at it. -/
theorem vertLab_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    vertLab l p ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp
  rcases Nat.even_or_odd p with he | ho
  · have h0 := Nat.even_iff.1 he
    simp_all [vertLab_of_even, edgeLab_eq]
  · have h1 := Nat.odd_iff.1 ho
    simp_all [vertLab_of_odd, edgeLab_eq]

/-- The vertex at the next position lies under the same edge. -/
theorem vertLab_succ_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p + 1 < 2 * l.length) :
    vertLab l (p + 1) ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half (Nat.lt_of_succ_lt hp)
  rcases Nat.even_or_odd p with he | ho
  · have h0 := Nat.even_iff.1 he
    have hhalf : (p + 1) / 2 = p / 2 := by omega
    rw [vertLab_of_odd (q := q) (by omega) (by rw [hhalf]; exact hq), edgeLab_eq hq,
      if_pos h0]
    exact Rose.mid_le_edg ..
  · have h1 := Nat.odd_iff.1 ho
    rw [vertLab_of_even (by omega), edgeLab_eq hq]
    exact Rose.base_le_edg ..

/-- Every edge of the cycle carries a one-cell of the rose, so the base vertex lies under it. -/
theorem base_le_edgeLab {l : List (α × Bool)} {p : ℕ} (hp : p < 2 * l.length) :
    Rose.base ≤ edgeLab l p := by
  obtain ⟨q, hq⟩ := getElem?_half hp
  simp_all [edgeLab_eq]

end

section

open RACG Mirror Comb Cell

section
variable {X : Complex2.{u}} {a : X.V}

/-! ### Reversed sides of the polygon, and the classes of its boundary loops -/
/-! ### Classes of loops -/

theorem pi1_mk_append {p q : List (X.E × Bool)} hp
    hq hpq :
    Pi1.mk (⟨p ++ q, hpq⟩ : Loop X a) = Pi1.mk ⟨p, hp⟩ * Pi1.mk ⟨q, hq⟩ := rfl

theorem pi1_mk_rev {p : List (X.E × Bool)} hp
    hr :
    Pi1.mk (⟨revPath p, hr⟩ : Loop X a) = (Pi1.mk ⟨p, hp⟩)⁻¹ := rfl

theorem pi1_mk_congr {p p' : List (X.E × Bool)} hp
    hp' (e : p = p') :
    Pi1.mk (⟨p, hp⟩ : Loop X a) = Pi1.mk ⟨p', hp'⟩ := by
  subst e; rfl

theorem pi1_mk_eq_one {p : List (X.E × Bool)} hp
    (h : Htpy X a a p []) : Pi1.mk (⟨p, hp⟩ : Loop X a) = 1 :=
  Quotient.sound h

end

/-- A product of commutators only depends on the values of its function at the elements of the
pairs which occur in the list. -/
theorem commWord_congr_on {ι : Type*} {G : Type*} [Group G] {f g : ι → G}
    {ps : List (ι × ι)} (h : ∀ p ∈ ps, f p.1 = g p.1 ∧ f p.2 = g p.2) :
    commWord f ps = commWord g ps := by
  induction ps <;> simp_all [commWord_cons]

section
variable {P : Type u} [PartialOrder P] [DecidableEq P]

/-! ### Congruences for the crossings -/

theorem edgeHop_congr {x y x' y' : P} (h : x ≤ y) (h' : x' ≤ y') (ex : x = x') (ey : y = y') :
    edgeHop h = edgeHop h' := by
  simp_all

theorem edgeHopRev_congr {x y x' y' : P} (h : x ≤ y) (h' : x' ≤ y') (ex : x = x')
    (ey : y = y') : edgeHopRev h = edgeHopRev h' := by
  simp_all

end

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι] {vc : Fin M → κ}
  {ec : Fin M → ι} (hc : Compat vc ec)

/-- **A side glued to another one with reversed orientation gives the reversed crossing.** -/
theorem bdEdge_rev {p p' : Fin M} (he : ec p' = ec p) (hv : vc p' = vc (p + 1))
    (hv' : vc (p' + 1) = vc p) : bdEdge hc p' = revPath (bdEdge hc p) := by
  have hE : cE hc p' = cE hc p := congrArg (fun k => toS vc ec hc (bed k)) he
  have hV : cV hc p' = cV hc (p + 1) := congrArg (fun k => toS vc ec hc (vtx k)) hv
  have hV' : cV hc (p' + 1) = cV hc p := congrArg (fun k => toS vc ec hc (vtx k)) hv'
  simp_all [bdEdge, revPath_append, revPath_edgeHop, revPath_edgeHopRev]

/-! ### The boundary path cut into sides -/

/-- The crossing of the two positions `m` and `m+1`, i.e. of a whole side of the polygon. -/
def pPath m :=
  bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1))

theorem pPath_eq m :
    pPath hc m = bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1)) := rfl

theorem bdPath_succ m : bdPath hc (m + 1) = bdPath hc m ++ bdEdge hc (cyc M m) := rfl

theorem bdPath_add_two m : bdPath hc (m + 2) = bdPath hc m ++ pPath hc m := by
  simp [bdPath_succ, pPath_eq]

end

open RACG Mirror Comb PresModel Cell
variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J} {κ ι : Type u} {M : ℕ} [NeZero M]
  [DecidableEq κ] [DecidableEq ι] {vc : Fin M → κ} {ec : Fin M → ι} {vlab : κ → Rose α}
  {elb : ι → Rose α}

/-! ### The marking of the polygon: the cellular map into the model of the presentation complex -/
/-! ### The position arithmetic -/

theorem fin_succ_val (p : Fin M) : (p + 1).val = (p.val + 1) % M := by
  grind

section
variable (w j₀)

/-! ### The circle of the relator -/

/-- The point of the attaching circle of the relator `j₀` carried by the collar vertex at the
position `p`. -/
def cVtx (p : Fin M) :=
  TCirc.pt w j₀ (p.val / 2) (if p.val % 2 = 0 then CPos.cor else CPos.cmid)

/-- The point of the attaching circle of the relator `j₀` carried by the collar edge at the
position `p`. -/
def cEdg (p : Fin M) :=
  TCirc.pt w j₀ (p.val / 2) (if p.val % 2 = 0 then CPos.cedgL else CPos.cedgR)

end

variable (hM : M = 2 * (w j₀).length)
include hM

section

omit [NeZero M]

theorem half_lt (p : Fin M) : p.val / 2 < (w j₀).length := by
  omega

theorem aFun_cVtx (p : Fin M) : aFun w (cVtx w j₀ p) = vertLab (w j₀) p.val := by
  obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by omega)
  grind [cVtx, aFun_pt_cor, vertLab_of_even, aFun_pt_cmid_of_get, vertLab_of_odd]

theorem aFun_cEdg (p : Fin M) : aFun w (cEdg w j₀ p) = edgeLab (w j₀) p.val := by
  obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by omega)
  grind [cEdg, aFun_pt_cedgL_of_get, edgeLab_eq, aFun_pt_cedgR_of_get]

theorem cVtx_le_cEdg (p : Fin M) : cVtx w j₀ p ≤ cEdg w j₀ p := by
  by_cases h : p.val % 2 = 0
  · simpa [cVtx, cEdg, if_pos h] using TCirc.cor_le_cedgL w (half_lt hM p)
  · simpa [cVtx, cEdg, if_neg h] using TCirc.cmid_le_cedgR w (half_lt hM p)

end

theorem cVtx_succ_le_cEdg (p : Fin M) : cVtx w j₀ (p + 1) ≤ cEdg w j₀ p := by
  have hlt := p.isLt
  have hsucc := fin_succ_val p
  by_cases h : p.val % 2 = 0
  · -- the next position is the midpoint of the same letter
    have hlt1 : p.val + 1 < M := by omega
    have hval : (p + 1).val = p.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
    have hodd : (p + 1).val % 2 ≠ 0 := by omega
    have hhalf : (p + 1).val / 2 = p.val / 2 := by omega
    rw [cVtx, cEdg, if_neg hodd, if_pos h, hhalf]
    exact TCirc.cmid_le_cedgL w (half_lt hM p)
  · -- the next position is the corner in front of the next letter
    rw [cVtx, cEdg, if_neg h]
    rcases Nat.lt_or_ge (p.val + 1) M with hlt1 | hge
    · have hval : (p + 1).val = p.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
      have heven : (p + 1).val % 2 = 0 := by omega
      have hhalf : (p + 1).val / 2 = p.val / 2 + 1 := by omega
      have hcs : TCirc.csucc w j₀ (p.val / 2) = p.val / 2 + 1 := by
        rw [TCirc.csucc, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos heven, hhalf, ← hcs]
      exact TCirc.cor_csucc_le_cedgR w (half_lt hM p)
    · have hval : (p + 1).val = 0 := by
        rw [hsucc, show p.val + 1 = M by omega, Nat.mod_self]
      have heven : (p + 1).val % 2 = 0 := by rw [hval]
      have hhalf : (p + 1).val / 2 = 0 := by rw [hval]
      have hcs : TCirc.csucc w j₀ (p.val / 2) = 0 := by
        rw [TCirc.csucc, show p.val / 2 + 1 = (w j₀).length by omega, Nat.mod_self]
      rw [if_pos heven, hhalf, ← hcs]
      exact TCirc.cor_csucc_le_cedgR w (half_lt hM p)

/-! ### The labels of the boundary -/

omit [NeZero M] in
theorem vertLab_le_edgeLab' (p : Fin M) :
    vertLab (w j₀) p.val ≤ edgeLab (w j₀) p.val :=
  vertLab_le_edgeLab (by omega)

theorem vertLab_succ_le_edgeLab' (p : Fin M) :
    vertLab (w j₀) (p + 1).val ≤ edgeLab (w j₀) p.val := by
  have hlt := p.isLt
  have hsucc := fin_succ_val p
  rcases Nat.lt_or_ge (p.val + 1) M with hlt1 | hge
  · have hval : (p + 1).val = p.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
    rw [hval]
    exact vertLab_succ_le_edgeLab (by omega)
  · have hval : (p + 1).val = 0 := by
      rw [hsucc, show p.val + 1 = M by omega, Nat.mod_self]
    rw [hval, vertLab_of_even rfl]
    exact base_le_edgeLab (by omega)

/-! ### The marking -/

variable (w j₀ vc ec vlab elb) in
/-- **The marking of the cells of the surface** by the cells of the model of the presentation
complex. -/
def gLab : Cell κ ι M → PresPos w
  | vtx v => iRose w (vlab v)
  | bed e => iRose w (elb e)
  | cvx p => iCirc w (cVtx w j₀ p)
  | ced p => iCirc w (cEdg w j₀ p)
  | dia p => iRose w (vlab (vc p))
  | gdi p => iRose w (elb (ec p))
  | tr1 p => iRose w (elb (ec p))
  | tr2 p => iRose w (elb (ec p))
  | ctr => apexOf w j₀
  | rad _ => apexOf w j₀
  | inn _ => apexOf w j₀

variable (hvlab : ∀ p : Fin M, vlab (vc p) = vertLab (w j₀) p.val)
  (helb : ∀ p : Fin M, elb (ec p) = edgeLab (w j₀) p.val)
include hvlab helb

section

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab helb

/-! ### The marking is monotone -/

theorem iCirc_cVtx_le_apex (p : Fin M) : iCirc w (cVtx w j₀ p) ≤ apexOf w j₀ :=
  iCirc_le_apexOf w _ (half_lt hM p)

theorem iCirc_cEdg_le_apex (p : Fin M) : iCirc w (cEdg w j₀ p) ≤ apexOf w j₀ :=
  iCirc_le_apexOf w _ (half_lt hM p)

end

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] helb in
theorem iCirc_cVtx_le_dia p :
    iCirc w (cVtx w j₀ p) ≤ iRose w (vlab (vc p)) := by
  rw [hvlab, ← aFun_cVtx hM p]
  exact iCirc_le_iRose_aFun w _

section

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab

theorem iCirc_cEdg_le_bed p :
    iCirc w (cEdg w j₀ p) ≤ iRose w (elb (ec p)) := by
  rw [helb, ← aFun_cEdg hM p]
  exact iCirc_le_iRose_aFun w _

theorem iCirc_cVtx_le_bed p :
    iCirc w (cVtx w j₀ p) ≤ iRose w (elb (ec p)) := by
  refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
  rw [aFun_cVtx hM p, helb]
  exact vertLab_le_edgeLab' hM p

end

omit [DecidableEq κ] [DecidableEq ι] hvlab in
theorem iCirc_cVtx_succ_le_bed p :
    iCirc w (cVtx w j₀ (p + 1)) ≤ iRose w (elb (ec p)) := by
  refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
  rw [aFun_cVtx hM (p + 1), helb]
  exact vertLab_succ_le_edgeLab' hM p

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] in
theorem vlab_le_elb p : iRose w (vlab (vc p)) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  simpa [hvlab, helb] using vertLab_le_edgeLab' hM p

section

omit [DecidableEq κ] [DecidableEq ι]

theorem vlab_succ_le_elb p :
    iRose w (vlab (vc (p + 1))) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  simpa [hvlab, helb] using vertLab_succ_le_edgeLab' hM p

set_option maxHeartbeats 500000 in
/-- **The marking is monotone on strict faces.** -/
theorem gLab_le_of_plt {x y : Cell κ ι M} (h : plt vc ec x y) :
    gLab w j₀ vc ec vlab elb x ≤ gLab w j₀ vc ec vlab elb y := by
  have h₀ := vlab_le_elb hM hvlab helb
  have h₁ := vlab_succ_le_elb hM hvlab helb
  have h₂ := iCirc_cVtx_le_dia hM hvlab
  have h₃ := iCirc_cVtx_le_bed hM helb
  have h₄ := iCirc_cVtx_succ_le_bed hM helb
  have h₅ := iCirc_cEdg_le_bed hM helb
  have h₆ := iCirc_cVtx_le_apex hM
  have h₇ := iCirc_cEdg_le_apex hM
  have h₈ q := iCirc_monotone w (cVtx_le_cEdg hM q)
  have h₉ q := iCirc_monotone w (cVtx_succ_le_cEdg hM q)
  cases x <;> cases y <;> simp [plt] at h
  all_goals simp only [gLab] <;> grind

end

variable (hc : Compat vc ec)

/-- **The marking as a monotone map of the face poset of the surface.** -/
def gHom : SCell vc ec hc →o PresPos w where
  toFun x := gLab w j₀ vc ec vlab elb x
  monotone' := by
    rintro x y (rfl | h)
    · exact le_refl _
    · exact gLab_le_of_plt hM hvlab helb h

/-- **The attaching map of the surface block**: the marking, read on the chains of the
barycentric subdivision. -/
def surfAtt :=
  nerveAtt (gHom hM hvlab helb hc)

end FiniteChains.Davis
