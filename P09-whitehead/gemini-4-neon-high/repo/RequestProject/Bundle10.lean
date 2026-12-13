module

public import RequestProject.Bundle09
public import RequestProject.Bundle01
public import RequestProject.Bundle03

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace FiniteChains
namespace Davis

open RACG Comb PresModel


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

section SpineW

variable {α J : Type u} (w : J → List (α × Bool)) (att : NeSpx A →o PresPos w) (σ₀ : NeSpx A)
  (cb : List ((orderCx (PresPos w)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))

/-- The cellular map of the inclusion of the base copy in the quotient. -/
abbrev qInclCxW : Hom (orderCx (PresPos w)) (orderCx (Qpos A (PresPos w) att)) :=
  orderCxMap (qNew (A := A) (X := PresPos w) (att := att)) qNew_monotone

/-- The base point of the quotient. -/
abbrev qBasePtW : (orderCx (Qpos A (PresPos w) att)).V :=
  qNew (A := A) (att := att) (ptBase w)

/-- The cut surface, mapped into the quotient through the block. -/
abbrev surfQW : (NeSpx A) → Qpos A (PresPos w) att :=
  fun σ => qOldIncl (X := PresPos w) (att := att) (posQCube σ)

theorem surfQW_monotone : Monotone (surfQW w att) :=
  qOldIncl_monotone.comp posQCube_monotone

/-- The cut surface, mapped into the quotient through the copy of the base. -/
abbrev surfBaseW : (NeSpx A) → Qpos A (PresPos w) att :=
  fun σ => qNew (att σ)

theorem surfBaseW_monotone : Monotone (surfBaseW w att) :=
  qNew_monotone.comp att.monotone

/-- The path from the base point of the copy of the base to the block. -/
def cylPathW : List ((orderCx (Qpos A (PresPos w) att)).E × Bool) :=
  mapPath (qInclCxW w att) cb ++ [ordPos (qNew_att_le_qOldIncl (att := att) σ₀)]

theorem isPath_cylPathW (hcb : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
    cb (ptBase w) (att σ₀)) :
    IsPath (orderCx (Qpos A (PresPos w) att)).src (orderCx (Qpos A (PresPos w) att)).tgt
      (cylPathW w att σ₀ cb) (qBasePtW w att) (surfQW w att σ₀) :=
  isPath_append_iff.mpr ⟨_, isPath_mapPath (qInclCxW w att) hcb, isPath_ordPos _⟩

/-- The path from the base point of the copy of the base to the root of the spanning tree. -/
def rootPathW : List ((orderCx (Qpos A (PresPos w) att)).E × Bool) :=
  cylPathW w att σ₀ cb ++
    revPath (mapPath (blockCx A (PresPos w) att) (T.treePath (posQCube σ₀)))

theorem isPath_rootPathW (hcb : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
    cb (ptBase w) (att σ₀)) :
    IsPath (orderCx (Qpos A (PresPos w) att)).src (orderCx (Qpos A (PresPos w) att)).tgt
      (rootPathW w att σ₀ cb T) (qBasePtW w att)
      (qOldIncl (X := PresPos w) (att := att) T.root) :=
  (isPath_cylPathW w att σ₀ cb hcb).append
    (isPath_revPath (isPath_mapPath _ (T.treePath_isPath (posQCube σ₀))))

/-- **The geometric loops of the block.** -/
def blockToQW (hcb : IsPath (orderCx (PresPos w)).src
    (orderCx (PresPos w)).tgt cb (ptBase w) (att σ₀)) :
    Pi1 (orderCx (QOld A)) T.root →*
      Pi1 (orderCx (Qpos A (PresPos w) att)) (qBasePtW w att) :=
  (pi1Conj (isPath_rootPathW w att σ₀ cb T hcb)).comp
    (pi1Map (blockCx A (PresPos w) att) T.root)

/-- **The cylinder computation.** -/
theorem blockToQW_surfLoop
    hcb
    {p}
    hp :
    blockToQW w att σ₀ cb T hcb (SpanningTree.loopOf T (isPath_mapPath (surfCx A) hp))
      = pi1Map (qInclCxW w att) (ptBase w)
          (pi1Conj hcb (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p,
            isPath_mapPath _ hp⟩)) := by
  classical
  let bc := blockCx A (PresPos w) att
  let qi := qInclCxW w att
  let le0 := qNew_att_le_qOldIncl (att := att) σ₀
  have htp := T.treePath_isPath (posQCube σ₀)
  have hmtp := isPath_mapPath bc htp
  have hcyl := isPath_cylPathW w att σ₀ cb hcb
  set X := Pi1.mk ⟨mapPath (surfCx A) p, isPath_mapPath (surfCx A) hp⟩
  set Y := Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p, isPath_mapPath _ hp⟩
  set Z := Pi1.mk ⟨mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p, isPath_mapPath _ hp⟩
  have hcancel : Htpy (orderCx (Qpos A (PresPos w) att)) (qBasePtW w att) (surfQW w att σ₀)
      (rootPathW w att σ₀ cb T ++ mapPath bc (T.treePath (posQCube σ₀))) (cylPathW w att σ₀ cb) := by
    simpa [rootPathW, List.append_assoc] using
      (htpy_revPath_append hmtp).congr_append hcyl (isPath_nil' (surfQW w att σ₀))
  have hback : Htpy (orderCx (Qpos A (PresPos w) att)) (qBasePtW w att) (surfBaseW w att σ₀)
      (cylPathW w att σ₀ cb ++ [ordNeg le0]) (mapPath qi cb) := by
    simpa [cylPathW, List.append_assoc, qi, le0] using
      (htpy_ordPos_ordNeg le0).congr_append (isPath_mapPath qi hcb) (isPath_nil' (surfBaseW w att σ₀))
  have hE : pi1Map bc (posQCube σ₀) X = pi1Conj (isPath_ordNeg le0) Z := Quotient.sound <| by
    have hl : mapPath bc (mapPath (surfCx A) p) = mapPath (orderCxMap (surfQW w att) (surfQW_monotone w att)) p := by
      simp [bc, mapPath, blockCx, surfCx, orderCxMap, List.map_map, Function.comp_def]
    show Htpy (orderCx (Qpos A (PresPos w) att)) (surfQW w att σ₀) (surfQW w att σ₀)
      (mapPath bc (mapPath (surfCx A) p)) _
    rw [hl]; exact htpy_loop_mapPath_le (surfBaseW_monotone w att) (surfQW_monotone w att)
      (fun σ => qNew_att_le_qOldIncl (att := att) σ) hp
  have hH : Z = pi1Map qi (att σ₀) Y := Quotient.sound <| by
    have hl : mapPath qi (mapPath (orderCxMap att att.monotone) p) =
        mapPath (orderCxMap (surfBaseW w att) (surfBaseW_monotone w att)) p := by
      simp [qi, mapPath, orderCxMap, List.map_map, Function.comp_def]
    show Htpy (orderCx (Qpos A (PresPos w) att)) (surfBaseW w att σ₀) (surfBaseW w att σ₀)
      _ (mapPath qi (mapPath (orderCxMap att att.monotone) p))
    rw [hl]; exact Htpy.refl _
  show pi1Conj (isPath_rootPathW w att σ₀ cb T hcb) (pi1Map bc T.root (pi1Conj htp X)) = _
  rw [pi1Map_pi1Conj]
  exact (pi1Conj_pi1Conj _ hmtp _).trans <| (pi1Conj_congr _ hcyl hcancel _).trans <|
    (congrArg _ hE).trans <| (pi1Conj_pi1Conj _ _ _).trans <|
    (pi1Conj_congr _ (isPath_mapPath qi hcb) hback _).trans <|
    (congrArg _ hH).trans (pi1Map_pi1Conj qi hcb Y).symm

end SpineW

open Mirror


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

namespace Cell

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
  complete x := by cases x <;> simp

end Cell

section Order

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

theorem rk_lt_of_plt {x y} (h : plt vc ec x y) : x.rk < y.rk := by
  cases x <;> cases y <;> simp_all [plt, rk]

theorem plt_irrefl x : ¬ plt vc ec x x := fun h => absurd (rk_lt_of_plt h) (by omega)

theorem rk_le_two (x : Cell κ ι M) : x.rk ≤ 2 := by cases x <;> simp [rk]


/-- **The compatibility of the identification of the boundary with the identification of its
endpoints**: two positions of the polygon carrying the same edge of the surface carry, in one of
the two orders, the same pair of endpoints. -/
def Compat (vc : Fin M → κ) (ec : Fin M → ι) : Prop :=
  ∀ i j : Fin M, ec i = ec j →
    (vc i = vc j ∧ vc (i + 1) = vc (j + 1)) ∨ (vc i = vc (j + 1) ∧ vc (i + 1) = vc j)

theorem plt_trans (hc : Compat vc ec) {x y z} (hxy : plt vc ec x y)
    (hyz : plt vc ec y z) : plt vc ec x z := by
  cases x <;> cases y <;> cases z <;> simp_all [plt]
  obtain ⟨i, hi, h⟩ := hxy; rcases hc i _ hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind

/-! ### The face poset -/

/-- **The face poset of the polygon with identified boundary.** -/
def SCell (_vc : Fin M → κ) (_ec : Fin M → ι) (_hc : Compat vc ec) : Type u := Cell κ ι M

variable (vc ec) in
/-- The order of the face poset: equality or a strict face. -/
def sle (_hc : Compat vc ec) (x y : Cell κ ι M) : Prop := x = y ∨ plt vc ec x y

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
    exact absurd h2 ((fun h => by
        intro h'
        have := rk_lt_of_plt h
        have := rk_lt_of_plt h'
        omega) h1)

instance instDecidableEqSCell [DecidableEq κ] [DecidableEq ι] (hc : Compat vc ec) :
    DecidableEq (SCell vc ec hc) := inferInstanceAs (DecidableEq (Cell κ ι M))

instance instFintypeSCell [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hc : Compat vc ec) : Fintype (SCell vc ec hc) := inferInstanceAs (Fintype (Cell κ ι M))

variable (vc ec)

/-- A cell of the poset, from a cell of the polygon. -/
def toS (hc : Compat vc ec) (x : Cell κ ι M) : SCell vc ec hc := x

variable {vc ec}

theorem le_of_plt hc {x y} (h : plt vc ec x y) :
    toS vc ec hc x ≤ toS vc ec hc y := Or.inr h

end Order

end Davis

namespace Davis

open Mirror Comb Cell


section Cells

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι}

/-- The barycentric subdivision of the triangulation of the surface, as a two-complex: the order
complex of the poset of nonempty chains of cells. -/
abbrev sdCx (hc : Compat vc ec) : Complex2.{u} :=
  orderCx (NeSpx (cmpRel (SCell vc ec hc)))

/-! ### The cells -/

/-- The boundary vertex at the position `p`. -/
def cV (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (vtx (vc p))

/-- The boundary edge at the position `p`. -/
def cE (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (bed (ec p))

/-- The collar vertex at the position `p`. -/
def cW (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (cvx p)

/-- The collar edge at the position `p`. -/
def cF (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (ced p)

/-- The edge from the boundary vertex at `p` to the collar vertex at `p`. -/
def cD (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (dia p)

/-- The edge from the boundary vertex at `p` to the collar vertex at `p+1`. -/
def cG (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (gdi p)

/-- The outer triangle at the position `p`. -/
def cT1 (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (tr1 p)

/-- The inner triangle of the collar at the position `p`. -/
def cT2 (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (tr2 p)

/-- The centre of the polygon. -/
def cC (hc : Compat vc ec) : SCell vc ec hc := toS vc ec hc ctr

/-- The radius at the position `p`. -/
def cR (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (rad p)

/-- The triangle of the fan at the position `p`. -/
def cI (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (inn p)

variable (hc : Compat vc ec)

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

/-! ### The paths -/

/-- The boundary edge at `p`, crossed from the vertex at `p` to the vertex at `p+1`. -/
def bdEdge (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cV_le_cE hc p) ++ edgeHopRev (cV1_le_cE hc p)

/-- From the collar vertex at `p` to the boundary vertex at `p`. -/
def delta (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cW_le_cD hc p) ++ edgeHopRev (cV_le_cD hc p)

/-- Along the collar, from `p` to `p+1`. -/
def gam (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cW_le_cF hc p) ++ edgeHopRev (cW1_le_cF hc p)

/-- The diagonal, from the boundary vertex at `p` to the collar vertex at `p+1`. -/
def gg (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cV_le_cG hc p) ++ edgeHopRev (cW1_le_cG hc p)

/-- From the centre to the collar vertex at `p`. -/
def alph (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cC_le_cR hc p) ++ edgeHopRev (cW_le_cR hc p)

/-- From the centre to the boundary vertex at `p`. -/
def ray (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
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

end Cells

end Davis

namespace Davis

open Mirror Comb


section Filling

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-! ### The three elementary homotopies -/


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
  · grind [pathIn_append', pathIn_revPath, pathIn_delta_T2, pathIn_gam_T2, pathIn_gg_T2]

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
  · grind [pathIn_append', pathIn_alph_I, pathIn_gam_I, pathIn_revPath, pathIn_alph1_I]

/-! ### The rays sweep the polygon -/

/-- **One step of the sweep**: the ray to the boundary vertex at `p`, followed by the boundary
edge at `p`, is homotopic to the ray to the boundary vertex at `p+1`. -/
theorem htpy_ray_step p :
    Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (ray hc p ++ bdEdge hc p) (ray hc (p + 1)) := by
  have hA := (fun hc p => by
      refine htpy_of_loop_nil (isPath_bdEdge hc p)
        ((isPath_gg hc p).append (isPath_delta hc (p + 1))) ?_
      refine htpy_nil_of_star (cT1 hc p) (starCh_spx1 (cV_le_cT1 hc p)) ?_ ?_
      · exact (isPath_bdEdge hc p).append
          (isPath_revPath ((isPath_gg hc p).append (isPath_delta hc (p + 1))))
      · grind [pathIn_append', pathIn_bdEdge_T1, pathIn_revPath, pathIn_gg_T1, pathIn_delta1_T1]) hc p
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
    simpa [List.append_assoc] using h3
  have e1 : Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (ray hc p ++ bdEdge hc p)
      (alph hc p ++ (delta hc p ++ (gg hc p ++ delta hc (p + 1)))) := by
    simpa [ray, List.append_assoc] using
      htpy_append_left (isPath_ray hc p) (isPath_bdEdge hc p) hA
  have e2 : Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (alph hc p ++ (delta hc p ++ (gg hc p ++ delta hc (p + 1))))
      (alph hc p ++ (gam hc p ++ delta hc (p + 1))) := by
    have inner :=
      htpy_append_right ((isPath_delta hc p).append (isPath_gg hc p))
        (isPath_delta hc (p + 1)) hD
    simpa [List.append_assoc] using
      htpy_append_left (isPath_alph hc p)
        (((isPath_delta hc p).append (isPath_gg hc p)).append (isPath_delta hc (p + 1))) inner
  have e3 : Htpy (sdCx hc) (spx1 (cC hc)) (spx1 (cV hc (p + 1)))
      (alph hc p ++ (gam hc p ++ delta hc (p + 1))) (ray hc (p + 1)) := by
    simpa [ray, List.append_assoc] using
      htpy_append_right ((isPath_alph hc p).append (isPath_gam hc p))
        (isPath_delta hc (p + 1)) hC
  exact e1.trans (e2.trans e3)

/-! ### The boundary loop -/

/-- The position `n` of the boundary, read cyclically. -/
def cyc M [NeZero M] (n : ℕ) : Fin M := ⟨n % M, Nat.mod_lt _ (NeZero.pos M)⟩

theorem cyc_succ n : cyc M (n + 1) = cyc M n + 1 := by
  apply Fin.ext
  show (n + 1) % M = (n % M + 1 % M) % M
  grind

theorem cyc_self : cyc M M = cyc M 0 := by
  apply Fin.ext
  show M % M = 0 % M
  simp_all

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
          from by simpa [bdPath, List.append_assoc] using h1).trans h2
      rw [cyc_succ]
      exact h3

/-- **The boundary of the polygon bounds**: the loop which goes once around the boundary of the
polygon, based at the vertex of the position `0`, is null-homotopic in the barycentric
subdivision of the triangulation of the surface. -/
theorem htpy_bdLoop_nil :
    Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M 0))) (bdPath hc M) [] := by
  have h := htpy_bdPath hc M
  rw [cyc_self] at h
  exact h.trans (htpy_revPath_append (isPath_ray hc (cyc M 0)))

end Filling

end Davis

namespace Davis

open Mirror PresModel Cell


section Label

variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J}
  {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι}
  {vlab : κ → Rose α} {elb : ι → Rose α}

/-! ### The position arithmetic -/

theorem fin_succ_val (p : Fin M) : (p + 1).val = (p.val + 1) % M := by grind

/-! ### The circle of the relator -/

variable (w j₀) in
/-- The point of the attaching circle of the relator `j₀` carried by the collar vertex at the
position `p`. -/
def cVtx (p : Fin M) : TCirc w :=
  TCirc.pt w j₀ (p.val / 2) (if p.val % 2 = 0 then CPos.cor else CPos.cmid)

variable (w j₀) in
/-- The point of the attaching circle of the relator `j₀` carried by the collar edge at the
position `p`. -/
def cEdg (p : Fin M) : TCirc w :=
  TCirc.pt w j₀ (p.val / 2) (if p.val % 2 = 0 then CPos.cedgL else CPos.cedgR)

variable (hM : M = 2 * (w j₀).length)

include hM

omit [NeZero M] in
theorem half_lt (p : Fin M) : p.val / 2 < (w j₀).length := by omega

omit [NeZero M] in
theorem aFun_cVtx (p : Fin M) : aFun w (cVtx w j₀ p) = vertLab (w j₀) p.val := by
  obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by have := p.isLt; omega)
  by_cases h : p.val % 2 = 0
  · simp_all [cVtx, aFun_pt_cor]
  · simp_all [cVtx, aFun_pt_cmid_of_get, vertLab_of_odd]

omit [NeZero M] in
theorem aFun_cEdg (p : Fin M) : aFun w (cEdg w j₀ p) = edgeLab (w j₀) p.val := by
  obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by have := p.isLt; omega)
  by_cases h : p.val % 2 = 0
  · simp_all [cEdg, aFun_pt_cedgL_of_get, edgeLab_eq]
  · simp_all [cEdg, aFun_pt_cedgR_of_get, edgeLab_eq]

theorem cVtx_le_cEdg (p : Fin M) : cVtx w j₀ p ≤ cEdg w j₀ p := by
  by_cases h : p.val % 2 = 0
  · simp_all [cVtx, cEdg, TCirc.cor_le_cedgL, half_lt]
  · simp_all [cVtx, cEdg, TCirc.cmid_le_cedgR, half_lt]

theorem cVtx_succ_le_cEdg (p : Fin M) : cVtx w j₀ (p + 1) ≤ cEdg w j₀ p := by
  have hsucc := fin_succ_val p
  by_cases h : p.val % 2 = 0
  · -- the next position is the midpoint of the same letter
    have hlt1 : p.val + 1 < M := by omega
    have hval : (p + 1).val = p.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
    have hodd : (p + 1).val % 2 ≠ 0 := by rw [hval]; omega
    have hhalf : (p + 1).val / 2 = p.val / 2 := by rw [hval]; omega
    rw [cVtx, cEdg, if_neg hodd, if_pos h, hhalf]
    exact TCirc.cmid_le_cedgL w (half_lt hM p)
  · -- the next position is the corner in front of the next letter
    rw [cVtx, cEdg, if_neg h]
    rcases Nat.lt_or_ge (p.val + 1) M with hlt1 | hge
    · have hval : (p + 1).val = p.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
      have heven : (p + 1).val % 2 = 0 := by rw [hval]; omega
      have hhalf : (p + 1).val / 2 = p.val / 2 + 1 := by rw [hval]; omega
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
  vertLab_le_edgeLab (by have := p.isLt; omega)

theorem vertLab_succ_le_edgeLab' (p : Fin M) :
    vertLab (w j₀) (p + 1).val ≤ edgeLab (w j₀) p.val := by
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

/-! ### The marking is monotone -/

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] helb in
theorem iCirc_cVtx_le_dia (p : Fin M) :
    iCirc w (cVtx w j₀ p) ≤ iRose w (vlab (vc p)) := by
  rw [hvlab p, ← aFun_cVtx hM p]
  exact iCirc_le_iRose_aFun w _

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab in
theorem iCirc_cEdg_le_bed (p : Fin M) :
    iCirc w (cEdg w j₀ p) ≤ iRose w (elb (ec p)) := by
  rw [helb p, ← aFun_cEdg hM p]
  exact iCirc_le_iRose_aFun w _

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab in
theorem iCirc_cVtx_le_bed (p : Fin M) :
    iCirc w (cVtx w j₀ p) ≤ iRose w (elb (ec p)) := by
  refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
  rw [aFun_cVtx hM p, helb p]
  exact vertLab_le_edgeLab' hM p

omit [DecidableEq κ] [DecidableEq ι] hvlab in
theorem iCirc_cVtx_succ_le_bed (p : Fin M) :
    iCirc w (cVtx w j₀ (p + 1)) ≤ iRose w (elb (ec p)) := by
  refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
  rw [aFun_cVtx hM (p + 1), helb p]
  exact vertLab_succ_le_edgeLab' hM p

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] in
theorem vlab_le_elb p : iRose w (vlab (vc p)) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  rw [hvlab p, helb p]
  exact vertLab_le_edgeLab' hM p

omit [DecidableEq κ] [DecidableEq ι] in
theorem vlab_succ_le_elb p :
    iRose w (vlab (vc (p + 1))) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  rw [hvlab (p + 1), helb p]
  exact vertLab_succ_le_edgeLab' hM p

/-- **The marking is monotone on strict faces.** -/
theorem gLab_le_of_plt {x y} (h : plt vc ec x y) :
    gLab w j₀ vc ec vlab elb x ≤ gLab w j₀ vc ec vlab elb y := by
  cases x <;> cases y <;> dsimp [plt, gLab] at h ⊢
  all_goals try exact False.elim h
  all_goals first
    | exact le_rfl
    | exact (fun p => iCirc_le_apexOf w _ (half_lt hM p)) _
    | exact iCirc_cEdg_le_apex hM _
    | (subst h; first | exact le_rfl | exact vlab_le_elb hM hvlab helb _ | exact vlab_succ_le_elb hM hvlab helb _ | exact iCirc_cVtx_le_dia hM hvlab _ | exact iCirc_cVtx_succ_le_bed hM helb _ | exact iCirc_cEdg_le_bed hM helb _)
    | (obtain ⟨i, rfl, rfl | rfl⟩ := h <;> first | exact vlab_le_elb hM hvlab helb i | exact vlab_succ_le_elb hM hvlab helb i)
    | (rcases h with rfl | rfl <;> first | exact vlab_le_elb hM hvlab helb _ | exact vlab_succ_le_elb hM hvlab helb _ | exact iCirc_monotone w (cVtx_le_cEdg hM _) | exact iCirc_monotone w (cVtx_succ_le_cEdg hM _) | exact iCirc_cVtx_le_bed hM helb _ | exact iCirc_cVtx_succ_le_bed hM helb _)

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
def surfAtt : NeSpx (cmpRel (SCell vc ec hc)) →o PresPos w :=
  nerveAtt (gHom hM hvlab helb hc)

end Label

end Davis

namespace Davis

open Mirror Comb PresModel


section Reading

variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J}
  {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι}
  {vlab : κ → Rose α} {elb : ι → Rose α}
  (hM : M = 2 * (w j₀).length)
  (hvlab : ∀ p : Fin M, vlab (vc p) = vertLab (w j₀) p.val)
  (helb : ∀ p : Fin M, elb (ec p) = edgeLab (w j₀) p.val)
  (hc : Compat vc ec)

/-- The loop of a letter, written out; the universe-polymorphic form of
`FiniteChains.Davis.letterLoop_eq`. -/
theorem letterLoop_eq' q :
    letterLoop w q =
      [ordPos ((iRose_monotone w) (Rose.base_le_edg q.1 (!q.2))),
       ordNeg ((iRose_monotone w) (Rose.mid_le_edg q.1 (!q.2))),
       ordPos ((iRose_monotone w) (Rose.mid_le_edg q.1 q.2)),
       ordNeg ((iRose_monotone w) (Rose.base_le_edg q.1 q.2))] := by
  obtain ⟨i, b⟩ := q
  cases b <;> rfl

include hM hvlab helb

/-! ### The values of the attaching map on the boundary -/

theorem att_V p :
    surfAtt hM hvlab helb hc (spx1 (cV hc p)) = iRose w (vertLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx1]
  show iRose w (vlab (vc p)) = _
  rw [hvlab p]

theorem att_E p :
    surfAtt hM hvlab helb hc (spx1 (cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx1]
  show iRose w (elb (ec p)) = _
  rw [helb p]

theorem att_VE p :
    surfAtt hM hvlab helb hc (spx2 (cV_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx2]
  show iRose w (elb (ec p)) = _
  rw [helb p]

theorem att_V1E p :
    surfAtt hM hvlab helb hc (spx2 (cV1_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx2]
  show iRose w (elb (ec p)) = _
  rw [helb p]

/-! ### The image of one boundary edge -/

/-- The image of the two-edge crossing of the boundary edge at `p`. -/
theorem mapPath_bdEdge p
    (h1 : iRose w (vertLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h0 : iRose w (edgeLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h2 : iRose w (vertLab (w j₀) (p + 1).val) ≤ iRose w (edgeLab (w j₀) p.val)) :
    mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc p)
      = [ordPos h1, ordNeg h0, ordPos h0, ordNeg h2] := by
  have e1 := att_V hM hvlab helb hc p
  have e2 := att_VE hM hvlab helb hc p
  have e3 := att_E hM hvlab helb hc p
  have e4 := att_V hM hvlab helb hc (p + 1)
  have e5 := att_V1E hM hvlab helb hc p
  have c1 := ordPos_congr e1 e2
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_left (cV_le_cE hc p))) h1
  have c2 := ordNeg_congr e3 e2
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_right (cV_le_cE hc p))) h0
  have c3 := ordPos_congr e3 e5
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_right (cV1_le_cE hc p))) h0
  have c4 := ordNeg_congr e4 e5
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_left (cV1_le_cE hc p))) h2
  exact congrArg₂ List.cons c1 (congrArg₂ List.cons c2 (congrArg₂ List.cons c3
    (congrArg₂ List.cons c4 rfl)))

/-- The two backtrackings in the image of a boundary edge cancel. -/
theorem htpy_mapPath_bdEdge p rv rv' re
    (hv : vertLab (w j₀) p.val = rv) (hv' : vertLab (w j₀) (p + 1).val = rv')
    (he : edgeLab (w j₀) p.val = re)
    (h1 : iRose w rv ≤ iRose w re) (h2 : iRose w rv' ≤ iRose w re) :
    Htpy (orderCx (PresPos w)) (iRose w rv) (iRose w rv')
      (mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc p))
      [ordPos h1, ordNeg h2] := by
  subst hv
  subst hv'
  subst he
  rw [mapPath_bdEdge hM hvlab helb hc p h1 (le_refl _) h2]
  have hcancel := htpy_ordNeg_ordPos (le_refl (iRose w (edgeLab (w j₀) p.val)))
  have hh := hcancel.congr_append (r := [ordPos h1]) (s := [ordNeg h2])
    (isPath_ordPos h1) (isPath_ordNeg h2)
  simpa using hh

/-! ### The letter read along the boundary -/

/-- **The boundary of the polygon reads the word**: crossing the two boundary edges of the
letter `k` gives the loop of that letter in the model of the presentation complex. -/
theorem htpy_mapPath_letter (k : ℕ) (hk : k < (w j₀).length) :
    Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w)
      (mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc (cyc M (2 * k)) ++ bdEdge hc (cyc M (2 * k + 1))))
      (letterLoop w ((w j₀)[k]'hk)) := by
  set q := (w j₀)[k]'hk with hqdef
  have hq := List.getElem?_eq_getElem hk
  have hv0 : (cyc M (2 * k)).val = 2 * k := Nat.mod_eq_of_lt (by omega)
  have hv1 : (cyc M (2 * k + 1)).val = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
  have hsucc : cyc M (2 * k) + 1 = cyc M (2 * k + 1) := (cyc_succ (2 * k)).symm
  have hq0 : (w j₀)[(2 * k) / 2]? = some q := by simp_all
  have hq1 : (w j₀)[(2 * k + 1) / 2]? = some q := by grind
  have hvert0 : vertLab (w j₀) (cyc M (2 * k)).val = Rose.base := by simp_all
  have hedge0 : edgeLab (w j₀) (cyc M (2 * k)).val = Rose.edg q.1 (!q.2) := by simp_all [edgeLab_eq]
  have hvert1 : vertLab (w j₀) (cyc M (2 * k) + 1).val = Rose.mid q.1 := by simp_all [vertLab_of_odd]
  have hvert1' : vertLab (w j₀) (cyc M (2 * k + 1)).val = Rose.mid q.1 := by simp_all
  have hedge1 : edgeLab (w j₀) (cyc M (2 * k + 1)).val = Rose.edg q.1 q.2 := by simp_all [edgeLab_eq]
  have hvert2 : vertLab (w j₀) (cyc M (2 * k + 1) + 1).val = Rose.base := by
    rw [fin_succ_val, hv1]; refine vertLab_of_even ?_
    rcases Nat.lt_or_ge (2 * k + 2) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show 2 * k + 2 = M by omega, Nat.mod_self]
  let f := orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone
  have hA := htpy_mapPath_bdEdge hM hvlab helb hc (cyc M (2 * k)) Rose.base (Rose.mid q.1)
    (Rose.edg q.1 (!q.2)) hvert0 hvert1 hedge0
    ((iRose_monotone w) (Rose.base_le_edg q.1 (!q.2))) ((iRose_monotone w) (Rose.mid_le_edg q.1 (!q.2)))
  have hB := htpy_mapPath_bdEdge hM hvlab helb hc (cyc M (2 * k + 1)) (Rose.mid q.1) Rose.base
    (Rose.edg q.1 q.2) hvert1' hvert2 hedge1
    ((iRose_monotone w) (Rose.mid_le_edg q.1 q.2)) ((iRose_monotone w) (Rose.base_le_edg q.1 q.2))
  have hpathA : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
      (mapPath f (bdEdge hc (cyc M (2 * k)))) (iRose w Rose.base) (iRose w (Rose.mid q.1)) := by
    simpa [f, orderCxMap, att_V, hvert0, hvert1] using isPath_mapPath f (isPath_bdEdge hc (cyc M (2 * k)))
  have hpathB : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt
      (mapPath f (bdEdge hc (cyc M (2 * k + 1)))) (iRose w (Rose.mid q.1)) (iRose w Rose.base) := by
    simpa [f, orderCxMap, att_V, hvert1', hvert2] using isPath_mapPath f (isPath_bdEdge hc (cyc M (2 * k + 1)))
  simpa [f, mapPath_append, letterLoop_eq', PresModel.ptBase] using Htpy.append_congr hpathA hpathB hA hB

end Reading

end Davis

namespace Davis

open Mirror PresModel

section GenusWord

variable {α : Type} (a b : ℕ → α)

/-- The letter at the position `k` of the surface word. -/
def sLet (k : ℕ) : α × Bool :=
  if k % 4 = 0 then (a (k / 4), true)
  else if k % 4 = 1 then (b (k / 4), true)
  else if k % 4 = 2 then (a (k / 4), false)
  else (b (k / 4), false)

/-- **The surface word of genus `n`**: the product of the commutators
`a_h b_h a_h⁻¹ b_h⁻¹`, written out as a list of letters. -/
def surfWord : ℕ → List (α × Bool)
  | 0 => []
  | n + 1 => surfWord n ++ [(a n, true), (b n, true), (a n, false), (b n, false)]

@[simp] theorem surfWord_length n : (surfWord a b n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [surfWord, ih]; omega

theorem surfWord_getElem? (n k : ℕ) (hk : k < 4 * n) :
    (surfWord a b n)[k]? = some (sLet a b k) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge k (4 * n) with hlt | hge
      · have hlen : k < (surfWord a b n).length := by rw [surfWord_length]; exact hlt
        show (surfWord a b n ++ _)[k]? = _
        rw [List.getElem?_append_left hlen]
        exact ih hlt
      · have hlen := surfWord_length a b n
        show (surfWord a b n ++
          [(a n, true), (b n, true), (a n, false), (b n, false)])[k]? = _
        rw [List.getElem?_append_right (by omega), hlen]
        have hdiv : k / 4 = n := by omega
        have hk4 : k - 4 * n < 4 := by omega
        interval_cases h : (k - 4 * n)
        · have hmod : k % 4 = 0 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 1 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 2 := by omega
          simp [sLet, hmod, hdiv]
        · have hmod : k % 4 = 3 := by omega
          simp [sLet, hmod, hdiv]

/-! ### The surface word as a product of commutators -/

/-- The two distinguished generators of the block of the genus `h`. -/
def genLw : ℕ × Bool → List (α × Bool) := fun x => if x.2 then [(b x.1, true)] else [(a x.1, true)]

/-- The list of pairs of distinguished generators of the surface block. -/
def genPairs (n : ℕ) : List ((ℕ × Bool) × (ℕ × Bool)) :=
  (List.range n).map (fun h => ((h, false), (h, true)))

theorem commWord_append {ι G : Type} [Group G] (f : ι → G) l l' :
    commWord f (l ++ l') = commWord f l * commWord f l' := by
  simp [commWord, List.prod_append]

/-- **The surface word is the product of the commutators of the distinguished generators.** -/
theorem mk_surfWord n :
    FreeGroup.mk (surfWord a b n)
      = commWord (fun x => FreeGroup.mk (genLw a b x)) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrange : List.range (n + 1) = List.range n ++ [n] := by
        simp [List.range_succ]
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by
        simp [genPairs, hrange]
      show FreeGroup.mk (surfWord a b n ++
        [(a n, true), (b n, true), (a n, false), (b n, false)]) = _
      rw [← FreeGroup.mul_mk, ih, hpairs, commWord_append]
      congr 1

end GenusWord

/-! ### The identification of the boundary of the polygon -/

section GenusData

variable {α : Type} (a b : ℕ → α) (q : ℕ) [NeZero q]

instance neZero_eight_mul : NeZero (8 * q) := ⟨by have := Nat.pos_of_neZero q; omega⟩

/-- The vertices of the surface: the single corner, and the midpoint of each side. -/
abbrev KVtx : Type := Option (Fin q × Bool)

/-- The edges of the surface: for every pair of identified sides, its two halves. -/
abbrev IEdg : Type := Fin q × Bool × Bool

omit [NeZero q] in
theorem genus_hlt (p : Fin (8 * q)) : p.val / 2 / 4 < q := by omega

/-- **The identification of the vertices of the polygon**: all corners become one vertex, the
midpoint of a side is identified with the midpoint of the side paired with it. -/
def gvc (p : Fin (8 * q)) : KVtx q :=
  if p.val % 2 = 0 then none
  else some (⟨p.val / 2 / 4, genus_hlt q p⟩, decide (p.val / 2 % 4 % 2 = 1))

/-- **The identification of the edges of the polygon**: the two sides of a pair are identified
with reversed orientation, so the two halves are exchanged. -/
def gec (p : Fin (8 * q)) : IEdg q :=
  (⟨p.val / 2 / 4, genus_hlt q p⟩, decide (p.val / 2 % 4 % 2 = 1),
    xor (decide (p.val % 2 = 1)) (decide (2 ≤ p.val / 2 % 4)))

/-- The label of a vertex of the surface. -/
def gvlab : KVtx q → Rose α
  | none => Rose.base
  | some (h, i) => Rose.mid (if i then b h.val else a h.val)

/-- The label of an edge of the surface. -/
def gelb : IEdg q → Rose α := fun x => Rose.edg (if x.2.1 then b x.1.val else a x.1.val) x.2.2

theorem genus_hM : 8 * q = 2 * (surfWord a b q).length := by
  rw [surfWord_length]; omega

/-- **The boundary of the polygon reads the surface word, on the vertices.** -/
theorem genus_hvlab p :
    gvlab a b q (gvc q p) = vertLab (surfWord a b q) p.val := by
  set k := p.val with hk
  by_cases hpar : k % 2 = 0
  · rw [gvc, if_pos hpar]
    rw [vertLab_of_even hpar]
    rfl
  · have hodd : k % 2 = 1 := by omega
    have hs : k / 2 < 4 * q := by omega
    have hget :=
      surfWord_getElem? a b q (k / 2) hs
    rw [gvc, if_neg hpar, vertLab_of_odd hodd hget]
    have hr : k / 2 % 4 = 0 ∨ k / 2 % 4 = 1 ∨ k / 2 % 4 = 2 ∨ k / 2 % 4 = 3 := by omega
    show Rose.mid (if (decide (k / 2 % 4 % 2 = 1) : Bool) then b (k / 2 / 4) else a (k / 2 / 4))
      = Rose.mid (sLet a b (k / 2)).1
    rcases hr with h | h | h | h <;> simp [sLet, h]

/-- **The boundary of the polygon reads the surface word, on the edges.** -/
theorem genus_helb p :
    gelb a b q (gec q p) = edgeLab (surfWord a b q) p.val := by
  set k := p.val with hk
  have hs : k / 2 < 4 * q := by omega
  have hget :=
    surfWord_getElem? a b q (k / 2) hs
  rw [edgeLab_eq hget]
  have hr : k / 2 % 4 = 0 ∨ k / 2 % 4 = 1 ∨ k / 2 % 4 = 2 ∨ k / 2 % 4 = 3 := by omega
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  show Rose.edg (if (decide (k / 2 % 4 % 2 = 1) : Bool) then b (k / 2 / 4) else a (k / 2 / 4))
      (xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4)))
    = Rose.edg (sLet a b (k / 2)).1 (if k % 2 = 0 then !(sLet a b (k / 2)).2
        else (sLet a b (k / 2)).2)
  rcases hr with h | h | h | h <;> rcases hpar with h2 | h2 <;>
    simp [sLet, h, h2]

/-- **The identification is consistent**: two positions of the polygon carrying the same edge of
the surface carry the same pair of endpoints. -/
theorem genus_compat : Compat (gvc q) (gec q) := by
  intro i j hij
  have hi := i.isLt; have hj := j.isLt
  have h1 : i.val / 2 / 4 = j.val / 2 / 4 := congrArg Fin.val (congrArg Prod.fst hij)
  have h2 : (decide (i.val / 2 % 4 % 2 = 1) : Bool) = decide (j.val / 2 % 4 % 2 = 1) :=
    congrArg (fun x => x.2.1) hij
  have h3 : xor (decide (i.val % 2 = 1)) (decide (2 ≤ i.val / 2 % 4))
      = xor (decide (j.val % 2 = 1)) (decide (2 ≤ j.val / 2 % 4)) :=
    congrArg (fun x => x.2.2) hij
  have h2' : i.val / 2 % 4 % 2 = j.val / 2 % 4 % 2 := by grind
  by_cases hsame : i.val / 2 % 4 = j.val / 2 % 4
  · have : i = j := Fin.ext (by grind)
    simp [this]
  · have hpar : i.val % 2 ≠ j.val % 2 := by grind
    have step : ∀ a b : Fin (8 * q), a.val / 2 / 4 = b.val / 2 / 4 →
        a.val / 2 % 4 % 2 = b.val / 2 % 4 % 2 → a.val % 2 ≠ b.val % 2 → gvc q a = gvc q (b + 1) := by
      intro a b hab1 hab2 habp
      have ha := a.isLt; have hb := b.isLt; have hbs := fin_succ_val b
      by_cases hbe : b.val % 2 = 0
      · have hbv : (b + 1).val = b.val + 1 := by rw [hbs, Nat.mod_eq_of_lt (by omega)]
        rw [gvc, gvc, if_neg (by omega), if_neg (by omega)]; simp; omega
      · have hb1 : (b + 1).val % 2 = 0 := by
          rw [hbs]; rcases Nat.lt_or_ge (b.val + 1) (8 * q) with h | h
          · rw [Nat.mod_eq_of_lt h]; omega
          · rw [show b.val + 1 = 8 * q by omega, Nat.mod_self]
        rw [gvc, gvc, if_pos (by omega), if_pos hb1]
    exact Or.inr ⟨step i j h1 h2' hpar, (step j i h1.symm h2'.symm hpar.symm).symm⟩

end GenusData

end Davis

namespace Davis

open Cell ASC


/-! ### Arithmetic of the boundary cycle -/

section FinAux

variable {M : ℕ} [NeZero M]

theorem succ_mod_eq n m (h : n < m) : (n + 1) % m = if n + 1 = m then 0 else n + 1 := by
  split
  · simp_all
  · next he => exact Nat.mod_eq_of_lt (by omega)

/-- The predecessor of a position of the boundary cycle. -/
def fpred (p : Fin M) : Fin M := ⟨(p.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩

theorem fpred_val (p : Fin M) : (fpred p).val = if p.val = 0 then M - 1 else p.val - 1 := by
  show (p.val + (M - 1)) % M = _
  split
  · simp_all
  · next he =>
      have hrw : p.val + (M - 1) = M + (p.val - 1) := by omega
      rw [hrw, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem fpred_add_one (p : Fin M) : fpred p + 1 = p := by
  apply Fin.ext
  rw [fin_succ_val, fpred_val]
  split
  · next he => rw [succ_mod_eq _ _ (by omega), if_pos (by omega)]; omega
  · next he => rw [succ_mod_eq _ _ (by omega), if_neg (by omega)]; omega

theorem fin_add_one_injective (a b : Fin M) (hab : a + 1 = b + 1) : a = b := by simp_all

theorem fpred_succ (p : Fin M) : fpred (p + 1) = p :=
  fin_add_one_injective _ _ (fpred_add_one (p + 1))

theorem fin_succ_ne_self (hM : 2 ≤ M) (p : Fin M) : p + 1 ≠ p := by aesop

end FinAux

section Regular

variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι}

/-- **The sides of the polygon are glued in pairs**: every edge of the surface comes from
exactly two positions of the boundary. -/
def EdgePairs (ec : Fin M → ι) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ ec j = ec i ∧ ∀ k, ec k = ec i → k = i ∨ k = j

/-- **No side of the polygon becomes a loop**: the two endpoints of a side stay distinct after
the identification. -/
def NoLoopSide (vc : Fin M → κ) : Prop := ∀ i, vc i ≠ vc (i + 1)

/-- The identification data of a polygon whose sides are glued in pairs. -/
structure PolygonData (vc : Fin M → κ) (ec : Fin M → ι) : Prop where
  /-- The polygon has at least three positions. -/
  three_le : 3 ≤ M
  /-- The sides are glued in pairs. -/
  pairs : EdgePairs ec
  /-- No side becomes a loop. -/
  noLoop : NoLoopSide vc
  /-- Every vertex of the surface occurs on the boundary. -/
  vc_surj : Function.Surjective vc
  /-- Every edge of the surface occurs on the boundary. -/
  ec_surj : Function.Surjective ec

variable (hc : Compat vc ec)

/-- In the face poset, `x < y` means that `x` is a proper face of `y`. -/
theorem lt_iff_plt {x y} :
    (toS vc ec hc x < toS vc ec hc y) ↔ plt vc ec x y := by
  constructor
  · rintro ⟨hle, hnle⟩
    rcases hle with h | h
    · tauto
    · exact h
  · intro h
    refine lt_of_le_of_ne (Or.inr h) ?_
    intro he
    have hxy : x = y := he
    exact plt_irrefl (vc := vc) (ec := ec) x (hxy ▸ h)

/-! ### The faces of a cell -/

/-- The vertices of a boundary edge. -/
theorem lt_bed_iff {i} {x} :
    (toS vc ec hc x < toS vc ec hc (bed (ec i))) ↔ (x = vtx (vc i) ∨ x = vtx (vc (i + 1))) := by
  rw [lt_iff_plt]
  cases x with
  | vtx v =>
      simp [Cell.vtx.injEq]
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases hc j i hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with hv | hv
        · simp_all
        · simp_all
        · simp_all
        · simp_all
      · rintro (rfl | rfl)
        · exact ⟨i, rfl, Or.inl rfl⟩
        · exact ⟨i, rfl, Or.inr rfl⟩
  | _ => simp [plt]

/-- The vertices of a collar edge. -/
theorem lt_ced_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (ced p)) ↔ (x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The vertices of the edge `dia p`. -/
theorem lt_dia_iff {p} {x} :
    (toS vc ec hc x < toS vc ec hc (dia p)) ↔ (x = vtx (vc p) ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The vertices of the edge `gdi p`. -/
theorem lt_gdi_iff {p} {x} :
    (toS vc ec hc x < toS vc ec hc (gdi p)) ↔ (x = vtx (vc p) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The vertices of a radius. -/
theorem lt_rad_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (rad p)) ↔ (x = ctr ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The faces through a boundary edge: the outer triangles at the positions carrying it. -/
theorem bed_lt_iff {i} {y} :
    (toS vc ec hc (bed (ec i)) < toS vc ec hc y) ↔ ∃ p, ec p = ec i ∧ y = tr1 p := by
  rw [lt_iff_plt]
  cases y with
  | tr1 p =>
      constructor
      · intro h
        exact ⟨p, h.symm, rfl⟩
      · rintro ⟨p', hp', hy⟩
        have : p = p' := by injection hy
        exact (this ▸ hp').symm
  | _ => simp [plt]

/-- The faces through a collar edge. -/
theorem ced_lt_iff {p} {y} :
    (toS vc ec hc (ced p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt, eq_comm]

/-- The faces through the edge `dia p`. -/
theorem dia_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (dia p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = tr1 (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | tr1 s =>
      simp [plt, Cell.tr1.injEq, reduceCtorEq, false_or]
      constructor
      · simp_all [fpred_succ]
      · simp_all [fpred_add_one]
  | tr2 s => simp [plt, eq_comm]
  | _ => simp [plt]

/-- The faces through the edge `gdi p`. -/
theorem gdi_lt_iff {p} {y} :
    (toS vc ec hc (gdi p) < toS vc ec hc y) ↔ (y = tr1 p ∨ y = tr2 p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt, eq_comm]

/-- The faces through a radius. -/
theorem rad_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (rad p) < toS vc ec hc y) ↔ (y = inn p ∨ y = inn (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | inn s =>
      simp
      constructor
      · rintro (h | h)
        · omega
        · simp_all [fpred_succ]
      · rintro (h | h)
        · tauto
        · exact Or.inr (by rw [h, fpred_add_one])
  | _ => simp [plt]

/-- The proper faces of an outer triangle. -/
theorem lt_tr1_iff {p} {x} :
    (toS vc ec hc x < toS vc ec hc (tr1 p)) ↔
      (x = bed (ec p) ∨ x = dia (p + 1) ∨ x = gdi p ∨
        x = vtx (vc p) ∨ x = vtx (vc (p + 1)) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The proper faces of an inner triangle of the collar. -/
theorem lt_tr2_iff {p} {x} :
    (toS vc ec hc x < toS vc ec hc (tr2 p)) ↔
      (x = ced p ∨ x = dia p ∨ x = gdi p ∨
        x = vtx (vc p) ∨ x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The proper faces of a triangle of the fan. -/
theorem lt_inn_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (inn p)) ↔
      (x = ced p ∨ x = rad p ∨ x = rad (p + 1) ∨
        x = ctr ∨ x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-! ### The local closed surface conditions -/

/-! ### The incidence counts -/

theorem toS_inj {x y : Cell κ ι M} (h : toS vc ec hc x = toS vc ec hc y) : x = y := h

theorem fpred_ne_self (hM : 2 ≤ M) (p : Fin M) : fpred p ≠ p := by grind [fpred_add_one, fin_succ_ne_self]

/-- **The face poset of a polygon with identified sides satisfies the local conditions of a
two-dimensional closed cell structure**: every edge has exactly two endpoints, every edge lies
in exactly two triangles, and every vertex of a triangle lies in exactly two of its edges. -/
def surfaceRank_SCell (hd : PolygonData vc ec) : SurfaceRank (SCell vc ec hc) where
  rk := Cell.rk
  rk_lt_of_lt h := rk_lt_of_plt ((lt_iff_plt hc).1 h)
  rk_le_two := rk_le_two
  two_vertices := by
    have hM2 : 2 ≤ M := by have := hd.three_le; omega
    rintro e he
    cases e with
    | bed e' =>
        obtain ⟨i, rfl⟩ := hd.ec_surj e'
        exact ⟨vtx (vc i), vtx (vc (i + 1)), fun h => hd.noLoop i (by injection toS_inj hc h),
          (lt_bed_iff hc).2 (Or.inl rfl), (lt_bed_iff hc).2 (Or.inr rfl), fun _ hz => (lt_bed_iff hc).1 hz⟩
    | ced p =>
        exact ⟨cvx p, cvx (p + 1), by intro h; have := toS_inj hc h; simp_all,
          (lt_ced_iff hc).2 (Or.inl rfl), (lt_ced_iff hc).2 (Or.inr rfl), fun _ hz => (lt_ced_iff hc).1 hz⟩
    | dia p => exact ⟨vtx (vc p), cvx p, by intro h; tauto, (lt_dia_iff hc).2 (Or.inl rfl),
        (lt_dia_iff hc).2 (Or.inr rfl), fun _ hz => (lt_dia_iff hc).1 hz⟩
    | gdi p => exact ⟨vtx (vc p), cvx (p + 1), by intro h; tauto, (lt_gdi_iff hc).2 (Or.inl rfl),
        (lt_gdi_iff hc).2 (Or.inr rfl), fun _ hz => (lt_gdi_iff hc).1 hz⟩
    | rad p => exact ⟨ctr, cvx p, by intro h; tauto, (lt_rad_iff hc).2 (Or.inl rfl),
        (lt_rad_iff hc).2 (Or.inr rfl), fun _ hz => (lt_rad_iff hc).1 hz⟩
    | _ => simp [Cell.rk] at he
  two_faces := by
    have hM2 : 2 ≤ M := by have := hd.three_le; omega
    rintro e he
    cases e with
    | bed e' =>
        obtain ⟨i, rfl⟩ := hd.ec_surj e'
        obtain ⟨j, hji, hecj, huniq⟩ := hd.pairs i
        refine ⟨tr1 i, tr1 j, by grind, (bed_lt_iff hc).2 ⟨i, rfl, rfl⟩,
          (bed_lt_iff hc).2 ⟨j, hecj, rfl⟩, fun z hz => ?_⟩
        obtain ⟨p, hp, rfl⟩ := (bed_lt_iff hc).1 hz
        rcases huniq p hp with rfl | rfl <;> simp
    | ced p => exact ⟨tr2 p, inn p, by intro h; tauto, (ced_lt_iff hc).2 (Or.inl rfl),
        (ced_lt_iff hc).2 (Or.inr rfl), fun _ hz => (ced_lt_iff hc).1 hz⟩
    | dia p => exact ⟨tr2 p, tr1 (fpred p), by intro h; tauto, (dia_lt_iff hc).2 (Or.inl rfl),
        (dia_lt_iff hc).2 (Or.inr rfl), fun _ hz => (dia_lt_iff hc).1 hz⟩
    | gdi p => exact ⟨tr1 p, tr2 p, by intro h; tauto, (gdi_lt_iff hc).2 (Or.inl rfl),
        (gdi_lt_iff hc).2 (Or.inr rfl), fun _ hz => (gdi_lt_iff hc).1 hz⟩
    | rad p =>
        exact ⟨inn p, inn (fpred p), fun h => by
            have h' := toS_inj hc h; injection h' with h''; exact fpred_ne_self hM2 p h''.symm,
          (rad_lt_iff hc).2 (Or.inl rfl), (rad_lt_iff hc).2 (Or.inr rfl), fun _ hz => (rad_lt_iff hc).1 hz⟩
    | _ => simp [Cell.rk] at he
  two_edges := by
    have hM2 : 2 ≤ M := by have := hd.three_le; omega
    have hsucc : ∀ p : Fin M, p + 1 ≠ p := fun p => fin_succ_ne_self hM2 p
    intro v f hv hf hvf
    replace hvf := (lt_iff_plt hc).1 hvf
    have mk (e₁ e₂ : SCell vc ec hc) (hne : e₁ ≠ e₂) (h1 : plt vc ec v e₁) (h2 : plt vc ec e₁ f)
        (h3 : plt vc ec v e₂) (h4 : plt vc ec e₂ f)
        (hall : ∀ z, plt vc ec v z → plt vc ec z f → z = e₁ ∨ z = e₂) :
        ∃ e₁ e₂ : SCell vc ec hc, e₁ ≠ e₂ ∧ (v < e₁ ∧ e₁ < f) ∧ (v < e₂ ∧ e₂ < f) ∧
          ∀ z, v < z ∧ z < f → z = e₁ ∨ z = e₂ :=
      ⟨e₁, e₂, hne, ⟨(lt_iff_plt hc).2 h1, (lt_iff_plt hc).2 h2⟩,
        ⟨(lt_iff_plt hc).2 h3, (lt_iff_plt hc).2 h4⟩,
        fun z ⟨hz1, hz2⟩ => hall z ((lt_iff_plt hc).1 hz1) ((lt_iff_plt hc).1 hz2)⟩
    cases f with
    | tr1 p =>
        cases v with
        | vtx w =>
            rcases hvf with rfl | rfl
            · refine mk (bed (ec p)) (gdi p) (by simp) ⟨p, rfl, Or.inl rfl⟩ rfl rfl rfl fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl) | exact absurd (hz2 ▸ hz1).symm (hd.noLoop p)
            · refine mk (bed (ec p)) (dia (p + 1)) (by simp) ⟨p, rfl, Or.inr rfl⟩ rfl rfl rfl fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl) | exact absurd (hz2 ▸ hz1) (hd.noLoop p)
        | cvx q =>
            subst hvf
            refine mk (dia (p + 1)) (gdi p) (by simp) rfl rfl rfl rfl fun z hz1 hz2 => ?_
            cases z <;> dsimp [plt] at hz1 hz2
            all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl)
        | _ => simp [Cell.rk, plt] at hv hvf
    | tr2 p =>
        cases v with
        | vtx w =>
            subst hvf
            refine mk (dia p) (gdi p) (by simp) rfl rfl rfl rfl fun z hz1 hz2 => ?_
            cases z <;> dsimp [plt] at hz1 hz2
            all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl)
        | cvx q =>
            rcases hvf with hq | rfl
            · subst hq
              refine mk (ced q) (dia q) (by simp) (Or.inl rfl) rfl rfl rfl fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl) | exact absurd (hz2 ▸ hz1).symm (hsucc q)
            · refine mk (ced p) (gdi p) (by simp) (Or.inr rfl) rfl rfl rfl fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | exact Or.inr (by subst hz2; rfl) | exact absurd (hz2 ▸ hz1) (hsucc p)
        | _ => simp [Cell.rk, plt] at hv hvf
    | inn p =>
        cases v with
        | ctr =>
            refine mk (rad p) (rad (p + 1))
              (fun h => by have h' := toS_inj hc h; injection h' with h3; exact hsucc p h3.symm)
              trivial (Or.inl rfl) trivial (Or.inr rfl) fun z hz1 hz2 => ?_
            cases z <;> dsimp [plt] at hz1 hz2
            all_goals first | exact False.elim hz1 | exact False.elim hz2 | (rcases hz2 with rfl | rfl <;> simp)
        | cvx q =>
            rcases hvf with hq | rfl
            · subst hq
              refine mk (ced q) (rad q) (by simp) (Or.inl rfl) rfl rfl (Or.inl rfl) fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | (rcases hz2 with rfl | h2 <;> [exact Or.inr rfl; exact absurd (hz1.trans h2).symm (hsucc q)])
            · refine mk (ced p) (rad (p + 1)) (by simp) (Or.inr rfl) rfl rfl (Or.inr rfl) fun z hz1 hz2 => ?_
              cases z <;> dsimp [plt] at hz1 hz2
              all_goals first | exact False.elim hz1 | exact False.elim hz2 | exact Or.inl (by subst hz2; rfl) | (rcases hz2 with h2 | h2 <;> [exact absurd (hz1.trans h2) (hsucc p); exact Or.inr (by subst h2; rfl)])
        | _ => simp [Cell.rk, plt] at hv hvf
    | _ => simp [Cell.rk] at hf
  exists_face x := by
    cases x with
    | vtx v => obtain ⟨i, rfl⟩ := hd.vc_surj v; exact ⟨tr1 i, rfl, le_of_lt ((lt_iff_plt hc).2 (Or.inl rfl))⟩
    | bed e => obtain ⟨i, rfl⟩ := hd.ec_surj e; exact ⟨tr1 i, rfl, le_of_lt ((lt_iff_plt hc).2 rfl)⟩
    | cvx p => exact ⟨tr2 p, rfl, le_of_lt ((lt_iff_plt hc).2 (Or.inl rfl))⟩
    | ced p => exact ⟨tr2 p, rfl, le_of_lt ((lt_iff_plt hc).2 rfl)⟩
    | dia p => exact ⟨tr2 p, rfl, le_of_lt ((lt_iff_plt hc).2 rfl)⟩
    | gdi p => exact ⟨tr2 p, rfl, le_of_lt ((lt_iff_plt hc).2 rfl)⟩
    | ctr => exact ⟨inn 0, rfl, le_of_lt ((lt_iff_plt hc).2 trivial)⟩
    | rad p => exact ⟨inn p, rfl, le_of_lt ((lt_iff_plt hc).2 (Or.inl rfl))⟩
    | _ => exact ⟨_, rfl, le_rfl⟩
  exists_vertex f hf := by
    cases f with
    | tr1 p => exact ⟨vtx (vc p), rfl, (lt_iff_plt hc).2 (Or.inl rfl)⟩
    | tr2 p => exact ⟨vtx (vc p), rfl, (lt_iff_plt hc).2 rfl⟩
    | inn p => exact ⟨ctr, rfl, (lt_iff_plt hc).2 trivial⟩
    | _ => simp [Cell.rk] at hf

/-- **Every edge of the subdivision of the surface lies in exactly two triangles.** -/
theorem edgeInTwoTriangles_SCell [DecidableEq κ] [DecidableEq ι] (hd : PolygonData vc ec) :
    EdgeInTwoTriangles (orderComplex (SCell vc ec hc)) :=
  (surfaceRank_SCell hc hd).edgeInTwoTriangles

end Regular

end Davis

namespace Davis

open Cell ASC


section Link

variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι}
variable (hc : Compat vc ec)

/-! ### Elementary steps of a link -/
theorem ctr_lt_iff {y} :
    (toS vc ec hc ctr < toS vc ec hc y) ↔ (∃ p, y = rad p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt]

theorem ctr_lt_rad r : toS vc ec hc ctr < toS vc ec hc (rad r) :=
  (lt_rad_iff hc).2 (Or.inl rfl)

theorem ctr_lt_inn r : toS vc ec hc ctr < toS vc ec hc (inn r) :=
  (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))


def closedSurfacePoset_SCell (hd : PolygonData vc ec) :
    ClosedSurfacePoset (SCell vc ec hc) where
  toSurfaceRank := surfaceRank_SCell hc hd

end Link

end Davis

namespace Davis

open Cell ASC Relation

section Dual

variable {κ ι : Type} {M : ℕ} [NeZero M] [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-! ### Two vertices of a triangle are joined by a side -/

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- The vertices of the triangle `tr1 p`. -/
theorem vtx_of_lt_tr1 {p : Fin M} {v : SCell vc ec hc} (hv : Cell.rk v = 0)
    (h : v < toS vc ec hc (tr1 p)) :
    v = vtx (vc p) ∨ v = vtx (vc (p + 1)) ∨ v = cvx (p + 1) := by
  rcases (lt_tr1_iff hc).1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · tauto
  · tauto
  · tauto
  all_goals simp_all

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- The vertices of the triangle `tr2 p`. -/
theorem vtx_of_lt_tr2 {p : Fin M} {v : SCell vc ec hc} (hv : Cell.rk v = 0)
    (h : v < toS vc ec hc (tr2 p)) :
    v = vtx (vc p) ∨ v = cvx p ∨ v = cvx (p + 1) := by
  rcases (lt_tr2_iff hc).1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · tauto
  · tauto
  · tauto
  all_goals simp_all

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- The vertices of the triangle `inn p`. -/
theorem vtx_of_lt_inn {p : Fin M} {v : SCell vc ec hc} (hv : Cell.rk v = 0)
    (h : v < toS vc ec hc (inn p)) :
    v = ctr ∨ v = cvx p ∨ v = cvx (p + 1) := by
  rcases (lt_inn_iff hc).1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · tauto
  · tauto
  · tauto
  all_goals simp_all

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- **Two distinct vertices of a triangle of the surface lie on a common side of it.** -/
theorem faceEdges_SCell (hd : PolygonData vc ec) : FaceEdges (surfaceRank_SCell hc hd) := by
  intro v v' f hv hv' hf hvf hv'f hne
  have tri {a b c} (e₁ e₂ e₃ : SCell vc ec hc)
      (h : ∀ x : SCell vc ec hc, x.rk = 0 → x < f → x = a ∨ x = b ∨ x = c)
      (h1 : a < e₁ ∧ b < e₁ ∧ e₁ < f) (h2 : b < e₂ ∧ c < e₂ ∧ e₂ < f)
      (h3 : c < e₃ ∧ a < e₃ ∧ e₃ < f) : ∃ e, v < e ∧ v' < e ∧ e < f := by
    rcases h v hv hvf with rfl | rfl | rfl <;> rcases h v' hv' hv'f with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact ⟨e₁, by tauto⟩ | exact ⟨e₂, by tauto⟩ | exact ⟨e₃, by tauto⟩
  cases f with
  | tr1 p =>
      exact tri (bed (ec p)) (dia (p + 1)) (gdi p) (fun _ => vtx_of_lt_tr1 hc)
        ⟨(lt_iff_plt hc).2 ⟨p, rfl, Or.inl rfl⟩, (lt_iff_plt hc).2 ⟨p, rfl, Or.inr rfl⟩, (lt_iff_plt hc).2 rfl⟩
        ⟨(lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl⟩
        ⟨(lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl⟩
  | tr2 p =>
      exact tri (dia p) (ced p) (gdi p) (fun _ => vtx_of_lt_tr2 hc)
        ⟨(lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl⟩
        ⟨(lt_iff_plt hc).2 (Or.inl rfl), (lt_iff_plt hc).2 (Or.inr rfl), (lt_iff_plt hc).2 rfl⟩
        ⟨(lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 rfl⟩
  | inn p =>
      exact tri (rad p) (ced p) (rad (p + 1)) (fun _ => vtx_of_lt_inn hc)
        ⟨(lt_iff_plt hc).2 trivial, (lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 (Or.inl rfl)⟩
        ⟨(lt_iff_plt hc).2 (Or.inl rfl), (lt_iff_plt hc).2 (Or.inr rfl), (lt_iff_plt hc).2 rfl⟩
        ⟨(lt_iff_plt hc).2 rfl, (lt_iff_plt hc).2 trivial, (lt_iff_plt hc).2 (Or.inr rfl)⟩
  | _ => simp [surfaceRank_SCell, Cell.rk] at hf

/-! ### The triangles of the surface are connected through shared edges -/

variable (hd : PolygonData vc ec)

/-- The two triangles of the collar at the position `p` share the edge `gdi p`. -/
theorem faceAdj_tr1_tr2 p :
    FaceAdj (surfaceRank_SCell hc hd) (tr1 p) (tr2 p) :=
  ⟨gdi p, rfl, (gdi_lt_iff hc).2 (Or.inl rfl), (gdi_lt_iff hc).2 (Or.inr rfl)⟩

/-- The inner triangle of the collar and the triangle of the fan at `p` share the edge `ced p`. -/
theorem faceAdj_tr2_inn p :
    FaceAdj (surfaceRank_SCell hc hd) (tr2 p) (inn p) :=
  ⟨ced p, rfl, (ced_lt_iff hc).2 (Or.inl rfl), (ced_lt_iff hc).2 (Or.inr rfl)⟩

/-- Consecutive triangles of the fan share a radius. -/
theorem faceAdj_inn_inn (p : Fin M) :
    FaceAdj (surfaceRank_SCell hc hd) (inn p) (inn (p + 1)) :=
  ⟨rad (p + 1), rfl, (rad_lt_iff hc).2 (Or.inr (by rw [fpred_succ])),
    (rad_lt_iff hc).2 (Or.inl rfl)⟩

/-- Face adjacency is symmetric. -/
theorem faceAdj_symm {f f'} (h : FaceAdj (surfaceRank_SCell hc hd) f f') :
    FaceAdj (surfaceRank_SCell hc hd) f' f := by
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, he, h2, h1⟩

/-- Every triangle of the fan is reached from the one at the position `0`. -/
theorem conn_inn_zero (p : Fin M) :
    ReflTransGen (FaceAdj (surfaceRank_SCell hc hd)) (inn 0) (inn p) := by
  have key : ∀ k, ∀ r, r.val = k →
      ReflTransGen (FaceAdj (surfaceRank_SCell hc hd)) (inn 0) (inn r) := by
    intro k
    induction k with
    | zero => grind
    | succ n ih =>
        intro r hr
        have hval : (fpred r).val = n := by simp_all [fpred_val]
        have hstep : FaceAdj (surfaceRank_SCell hc hd) (inn (fpred r)) (inn r) := by grind [fpred_add_one, faceAdj_inn_inn]
        grind
  simp_all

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
  | _ => simp [Cell.rk] at hf

/-- **The triangles of the surface are connected through shared edges.** -/
theorem facesConnected_SCell hd : FacesConnected (surfaceRank_SCell hc hd) := by
  intro f f' hf hf'
  have hsymm : Symmetric (FaceAdj (surfaceRank_SCell hc hd)) :=
    fun _ _ h => faceAdj_symm hc hd h
  letI : Std.Symm (FaceAdj (surfaceRank_SCell hc hd)) := ⟨fun _ _ h => hsymm h⟩
  exact (ReflTransGen.stdSymm.symm _ _ (conn_from_inn_zero hc hd f hf)).trans
    (conn_from_inn_zero hc hd f' hf')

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
  tauto

/-- The flag `ctr < rad 0 < inn 0` is a triangle of the triangulation. -/
theorem isTri_base_SCell :
    IsTri (orderComplex (SCell vc ec hc)) ({ctr, rad 0, inn 0} : Finset (SCell vc ec hc)) :=
  isTri_of_flag ((lt_rad_iff hc).2 (Or.inl rfl)) ((rad_lt_iff hc).2 (Or.inl rfl))

/-- **Lemma 3.2 (ii) for the surface of the block.**  All three-cubes of the truncated cube
complex over the triangulation of the closed surface `SCell vc ec hc` are removed by elementary
collapses, leaving a two-dimensional spine. -/
theorem exists_spine_collapse_SCell (hd : PolygonData vc ec) :
    ∃ l,
      Collapse.IsCollapse (spineInc (orderComplex (SCell vc ec hc))) l
        (topCubes (orderComplex (SCell vc ec hc))) :=
  exists_spine_collapse_of_surface (edgeInTwoTriangles_SCell hc hd) (dual_connected_SCell hc hd)
    (cover_SCell hc hd) (isTri_base_SCell hc)

end Dual

end Davis

namespace Davis

open Mirror Comb Cell


/-! ### Classes of loops -/

section Pi1Calc

variable {X : Complex2.{u}} {a : X.V}

theorem pi1_mk_append {p q} hp
    hq hpq :
    Pi1.mk (⟨p ++ q, hpq⟩ : Loop X a) = Pi1.mk ⟨p, hp⟩ * Pi1.mk ⟨q, hq⟩ := rfl

theorem pi1_mk_rev {p} hp
    hr :
    Pi1.mk (⟨revPath p, hr⟩ : Loop X a) = (Pi1.mk ⟨p, hp⟩)⁻¹ := rfl

theorem pi1_mk_congr {p p'} hp
    hp' (e : p = p') :
    Pi1.mk (⟨p, hp⟩ : Loop X a) = Pi1.mk ⟨p', hp'⟩ := by
  subst e; rfl

theorem pi1_mk_eq_one {p} hp
    (h : Htpy X a a p []) : Pi1.mk (⟨p, hp⟩ : Loop X a) = 1 :=
  Quotient.sound h

end Pi1Calc

/-- A product of commutators only depends on the values of its function at the elements of the
pairs which occur in the list. -/
theorem commWord_congr_on {ι : Type*} {G : Type*} [Group G] {f g : ι → G}
    {ps} (h : ∀ p ∈ ps, f p.1 = g p.1 ∧ f p.2 = g p.2) :
    commWord f ps = commWord g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp_all [commWord_cons]

/-! ### Congruences for the crossings -/

section Congr

variable {P : Type u} [PartialOrder P] [DecidableEq P]

theorem edgeHop_congr {x y x' y' : P} (h : x ≤ y) (h' : x' ≤ y') (ex : x = x') (ey : y = y') :
    edgeHop h = edgeHop h' := by simp_all

theorem edgeHopRev_congr {x y x' y' : P} (h : x ≤ y) (h' : x' ≤ y') (ex : x = x')
    (ey : y = y') : edgeHopRev h = edgeHopRev h' := by simp_all

end Congr

section Rev

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-- **A side glued to another one with reversed orientation gives the reversed crossing.** -/
theorem bdEdge_rev {p p'} (he : ec p' = ec p) (hv : vc p' = vc (p + 1))
    (hv' : vc (p' + 1) = vc p) : bdEdge hc p' = revPath (bdEdge hc p) := by
  have hE := congrArg (fun k => toS vc ec hc (bed k)) he
  have hV := congrArg (fun k => toS vc ec hc (vtx k)) hv
  have hV' := congrArg (fun k => toS vc ec hc (vtx k)) hv'
  rw [bdEdge, bdEdge, revPath_append, revPath_edgeHop, revPath_edgeHopRev]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · exact edgeHop_congr _ _ hV hE
  · exact edgeHopRev_congr _ _ hV' hE

/-! ### The boundary path cut into sides -/

/-- The crossing of the two positions `m` and `m+1`, i.e. of a whole side of the polygon. -/
def pPath (m : ℕ) : List ((sdCx hc).E × Bool) :=
  bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1))

theorem pPath_eq m :
    pPath hc m = bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1)) := rfl

theorem bdPath_succ m : bdPath hc (m + 1) = bdPath hc m ++ bdEdge hc (cyc M m) := rfl

theorem bdPath_add_two m : bdPath hc (m + 2) = bdPath hc m ++ pPath hc m := by
  rw [bdPath_succ, bdPath_succ, pPath_eq, List.append_assoc]

end Rev

end Davis

namespace Davis

open Mirror Comb Cell

namespace Genus

variable (q : ℕ) [NeZero q]

/-- The face poset of the closed surface of genus `q`. -/
abbrev gc : Compat (gvc q) (gec q) := genus_compat q

/-- The base vertex: the single corner of the polygon. -/
def gBase : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) :=
  spx1 (cV (gc q) (cyc (8 * q) 0))

/-! ### Elementary computations with the identifications -/

theorem cyc_mod_two k : (cyc (8 * q) k).val % 2 = k % 2 :=
  Nat.mod_mod_of_dvd k ⟨4 * q, by ring⟩

theorem cyc_val_of_lt {k} (hk : k < 8 * q) : (cyc (8 * q) k).val = k :=
  Nat.mod_eq_of_lt hk

/-- Every corner of the polygon is the same vertex of the surface. -/
theorem gvc_even {k} (hk : k % 2 = 0) : gvc q (cyc (8 * q) k) = none := by simp_all [cyc_mod_two, gvc]

theorem gvc_congr_lt {k k'} (hk : k < 8 * q) (hk' : k' < 8 * q) (ho : k % 2 = 1)
    (ho' : k' % 2 = 1) (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1)) :
    gvc q (cyc (8 * q) k) = gvc q (cyc (8 * q) k') := by
  have v := cyc_val_of_lt q hk
  have v' := cyc_val_of_lt q hk'
  rw [gvc, gvc, if_neg (by rw [v]; omega), if_neg (by rw [v']; omega)]
  simp_all

theorem gec_congr_lt {k k'} (hk : k < 8 * q) (hk' : k' < 8 * q)
    (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1))
    (h3 : xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4))
      = xor (decide (k' % 2 = 1)) (decide (2 ≤ k' / 2 % 4))) :
    gec q (cyc (8 * q) k) = gec q (cyc (8 * q) k') := by simp_all [gec, cyc_val_of_lt]

/-- All the corners of the polygon are one and the same cell. -/
theorem cV_even {k} (hk : k % 2 = 0) :
    cV (gc q) (cyc (8 * q) k) = cV (gc q) (cyc (8 * q) 0) :=
  congrArg (fun x => toS (gvc q) (gec q) (gc q) (vtx x))
    ((gvc_even q hk).trans (gvc_even q (k := 0) rfl).symm)

/-! ### The sides of the polygon, and the pairing -/

/-- The side of the polygon starting at the position `m`. -/
abbrev gPath (m : ℕ) : List ((sdCx (gc q)).E × Bool) := pPath (gc q) m

theorem isPath_gPath {m} (hm : m % 2 = 0) :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gPath q m) (gBase q) (gBase q) := by
  have h1 := isPath_bdEdge (gc q) (cyc (8 * q) m)
  rw [← cyc_succ] at h1
  have h2 := isPath_bdEdge (gc q) (cyc (8 * q) (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

theorem isPath_bdPath8 n :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (bdPath (gc q) (8 * n)) (gBase q) (gBase q) := by
  have h := isPath_bdPath (gc q) (8 * n)
  rw [cV_even q (k := 8 * n) (by omega)] at h
  exact h

/-- The two sides of a pair are inverse edge paths: the first half. -/
theorem bdEdge_rev_a {h} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 4))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 1))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    have e1 : (8 * h + 4) % 2 = 0 := by omega
    have e2 : (8 * h + 4) / 2 % 4 = 2 := by omega
    have e3 : (8 * h + 1) % 2 = 1 := by omega
    have e4 : (8 * h + 1) / 2 % 4 = 0 := by omega
    rw [e1, e2, e3, e4]
    decide
  · grind [cyc_succ, gvc_even]
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two sides of a pair are inverse edge paths: the second half. -/
theorem bdEdge_rev_b {h} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 5))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    have e1 : (8 * h + 5) % 2 = 1 := by omega
    have e2 : (8 * h + 5) / 2 % 4 = 2 := by omega
    have e3 : (8 * h) % 2 = 0 := by omega
    have e4 : (8 * h) / 2 % 4 = 0 := by omega
    rw [e1, e2, e3, e4]
    decide
  · grind [cyc_succ, gvc_congr_lt]
  · rw [← cyc_succ]
    exact (gvc_even q (k := 8 * h + 5 + 1) (by omega)).trans (gvc_even q (k := 8 * h) (by omega)).symm

/-- The two sides of the second pair are inverse edge paths: the first half. -/
theorem bdEdge_rev_c {h} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 6))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 3))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    have e1 : (8 * h + 6) % 2 = 0 := by omega
    have e2 : (8 * h + 6) / 2 % 4 = 3 := by omega
    have e3 : (8 * h + 3) % 2 = 1 := by omega
    have e4 : (8 * h + 3) / 2 % 4 = 1 := by omega
    rw [e1, e2, e3, e4]
    decide
  · grind [cyc_succ, gvc_even]
  · rw [← cyc_succ]
    exact gvc_congr_lt q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The two sides of the second pair are inverse edge paths: the second half. -/
theorem bdEdge_rev_d {h} (hh : h < q) :
    bdEdge (gc q) (cyc (8 * q) (8 * h + 7))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 2))) := by
  refine bdEdge_rev (gc q) ?_ ?_ ?_
  · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
    have e1 : (8 * h + 7) % 2 = 1 := by omega
    have e2 : (8 * h + 7) / 2 % 4 = 3 := by omega
    have e3 : (8 * h + 2) % 2 = 0 := by omega
    have e4 : (8 * h + 2) / 2 % 4 = 1 := by omega
    rw [e1, e2, e3, e4]
    decide
  · grind [cyc_succ, gvc_congr_lt]
  · rw [← cyc_succ]
    exact (gvc_even q (k := 8 * h + 7 + 1) (by omega)).trans
      (gvc_even q (k := 8 * h + 2) (by omega)).symm

/-- **The side `4h+2` of the polygon is the side `4h` reversed.** -/
theorem gPath_rev_a {h} (hh : h < q) :
    gPath q (8 * h + 4) = revPath (gPath q (8 * h)) := by simp_all [pPath_eq, revPath_append, bdEdge_rev_a, bdEdge_rev_b]

/-- **The side `4h+3` of the polygon is the side `4h+1` reversed.** -/
theorem gPath_rev_b {h} (hh : h < q) :
    gPath q (8 * h + 6) = revPath (gPath q (8 * h + 2)) := by simp_all [pPath_eq, revPath_append, bdEdge_rev_c, bdEdge_rev_d]

/-! ### The classes of the sides in the fundamental group -/

/-- The class of the side of the polygon starting at an even position. -/
def gcl {m} (hm : m % 2 = 0) : Pi1 (sdCx (gc q)) (gBase q) :=
  Pi1.mk ⟨gPath q m, isPath_gPath q hm⟩

/-- The class of the first `8n` sides of the polygon. -/
def bcl (n : ℕ) : Pi1 (sdCx (gc q)) (gBase q) :=
  Pi1.mk ⟨bdPath (gc q) (8 * n), isPath_bdPath8 q n⟩

theorem gcl_congr {m m'} (hm : m % 2 = 0) (hm' : m' % 2 = 0) (e : m = m') :
    gcl q hm = gcl q hm' := by
  subst e; rfl

theorem gcl_inv {m m'} (hm : m % 2 = 0) (hm' : m' % 2 = 0)
    (e : gPath q m' = revPath (gPath q m)) : gcl q hm' = (gcl q hm)⁻¹ := by simp_all [gcl, isPath_gPath, pi1_mk_rev]

/-- The generators of the block: the side `4h` (for `i = false`) and the side `4h+1`
(for `i = true`) of the polygon. -/
theorem gIdx_even (x : ℕ × Bool) : (8 * x.1 + (if x.2 then 2 else 0)) % 2 = 0 := by
  rcases x with ⟨n, i⟩
  grind

def gGen (x : ℕ × Bool) : Pi1 (sdCx (gc q)) (gBase q) :=
  gcl q (m := 8 * x.1 + (if x.2 then 2 else 0)) (gIdx_even x)

/-- The sides of the block of the genus `h`, concatenated. -/
abbrev gBlock (n : ℕ) : List ((sdCx (gc q)).E × Bool) :=
  ((gPath q (8 * n) ++ gPath q (8 * n + 2)) ++ gPath q (8 * n + 4)) ++ gPath q (8 * n + 6)

theorem bdPath_block n :
    bdPath (gc q) (8 * (n + 1)) = bdPath (gc q) (8 * n) ++ gBlock q n := by grind [bdPath_add_two, List.append_assoc]

theorem bcl_succ n (hn : n < q) :
    bcl q (n + 1) = bcl q n * (gGen q (n, false) * gGen q (n, true)
      * (gGen q (n, false))⁻¹ * (gGen q (n, true))⁻¹) := by
  have h0 : (8 * n) % 2 = 0 := by omega
  have h2 : (8 * n + 2) % 2 = 0 := by omega
  have h4 : (8 * n + 4) % 2 = 0 := by omega
  have h6 : (8 * n + 6) % 2 = 0 := by omega
  -- the four sides of the block
  have e4 := gcl_inv q h0 h4 (gPath_rev_a q hn)
  have e6 := gcl_inv q h2 h6 (gPath_rev_b q hn)
  have eF : gGen q (n, false) = gcl q h0 := gcl_congr q _ _ (by norm_num)
  have eT : gGen q (n, true) = gcl q h2 := gcl_congr q _ _ (by norm_num)
  -- the class of the block is the commutator
  have hblock : Pi1.mk (⟨gBlock q n, ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
        (isPath_gPath q h4)).append (isPath_gPath q h6))⟩ : Loop (sdCx (gc q)) (gBase q))
      = gcl q h0 * gcl q h2 * gcl q h4 * gcl q h6 := by
    rw [gcl, gcl, gcl, gcl]
    rw [pi1_mk_append (((isPath_gPath q h0).append (isPath_gPath q h2)).append
      (isPath_gPath q h4)) (isPath_gPath q h6)]
    rw [pi1_mk_append ((isPath_gPath q h0).append (isPath_gPath q h2)) (isPath_gPath q h4), pi1_mk_append (isPath_gPath q h0) (isPath_gPath q h2)]
  rw [bcl, bcl]
  rw [pi1_mk_congr (isPath_bdPath8 q (n + 1))
    (((isPath_bdPath8 q n).append ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
      (isPath_gPath q h4)).append (isPath_gPath q h6)))) (bdPath_block q n)]
  rw [pi1_mk_append (isPath_bdPath8 q n) ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
      (isPath_gPath q h4)).append (isPath_gPath q h6)), hblock, eF, eT, e4, e6]

/-- **The class of the first `n` blocks of the boundary is the product of the first `n`
commutators.** -/
theorem bcl_eq_commWord {n} (hn : n ≤ q) :
    bcl q n = commWord (gGen q) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < q := by omega
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by
        simp [genPairs, List.range_succ]
      rw [bcl_succ q n hlt, ih (by omega), hpairs, commWord_append, commWord_cons, commWord_nil,
        mul_one]

/-! ### The filling -/

/-- **The loop of the distinguished generator `(h, i)` of the block**: the side `4h + i` of the
polygon, traversed once. -/
def gSig (x : ℕ × Bool) : List ((sdCx (gc q)).E × Bool) :=
  gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0))

theorem gSig_eq x :
    gSig q x = gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0)) := rfl


theorem isPath_gSig x :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gSig q x) (gBase q) (gBase q) :=
  isPath_gPath q ((fun q x => gIdx_even (x.1 % q, x.2)) q x)

theorem cls_gSig {x} (hx : x.1 < q) :
    Pi1.mk (⟨gSig q x, isPath_gSig q x⟩ : Loop (sdCx (gc q)) (gBase q)) = gGen q x :=
  pi1_mk_congr _ _ (by rw [gSig_eq, Nat.mod_eq_of_lt hx])

/-- **The surface relator is filled**: the product of the commutators of the classes of the
loops of the distinguished generators is trivial in the fundamental group of the surface of
genus `q`. -/
theorem genus_hfilling :
    commWord (fun x => Pi1.mk (⟨gSig q x, isPath_gSig q x⟩ : Loop (sdCx (gc q)) (gBase q)))
      (genPairs q) = 1 := by
  have hstep : ∀ p ∈ genPairs q,
      Pi1.mk (⟨gSig q p.1, isPath_gSig q p.1⟩ : Loop (sdCx (gc q)) (gBase q)) = gGen q p.1 ∧
      Pi1.mk (⟨gSig q p.2, isPath_gSig q p.2⟩ : Loop (sdCx (gc q)) (gBase q)) = gGen q p.2 := by
    intro p hp
    simp [genPairs, List.mem_map, List.mem_range] at hp
    obtain ⟨h, hh, rfl⟩ := hp
    exact ⟨cls_gSig q (by exact hh), cls_gSig q (by exact hh)⟩
  rw [commWord_congr_on hstep, ← bcl_eq_commWord q (le_refl q), bcl]
  exact pi1_mk_eq_one _ (htpy_bdLoop_nil (gc q))

end Genus

end Davis

namespace Davis

open Mirror Comb PresModel

namespace Genus

variable {α Jr : Type} (ρ : Jr ⊕ PUnit → FreeGroup α) (a b : ℕ → α) (q : ℕ) [NeZero q]

/-- The words of the presentation: the chosen words of the retained relators, and the surface
word of genus `q` for the relator of the block. -/
def genusW : Jr ⊕ PUnit → List (α × Bool) :=
  Sum.elim (fun jr => presWords ρ (Sum.inl jr)) (fun _ => surfWord a b q)

theorem genusW_inr s : genusW ρ a b q (Sum.inr s) = surfWord a b q := rfl

theorem mk_genusW (hrho : ρ (Sum.inr PUnit.unit) = FreeGroup.mk (surfWord a b q)) :
    ∀ j, FreeGroup.mk (genusW ρ a b q j) = ρ j := by
  rintro (jr | s)
  · exact mk_presWords ρ (Sum.inl jr)
  · cases s
    exact hrho.symm

/-- **The attaching map of the block**: the marking of the surface of genus `q`, which sends the
boundary of the polygon onto the attaching circle of the relator of the block. -/
abbrev genusAtt :
    NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) →o PresPos (genusW ρ a b q) :=
  surfAtt (w := genusW ρ a b q) (j₀ := Sum.inr PUnit.unit) (genus_hM a b q)
    (genus_hvlab a b q) (genus_helb a b q) (gc q)

/-- The word read by the loop of the distinguished generator `x = (h, i)`: the letter `a_h` for
`i = false`, the letter `b_h` for `i = true`. -/
def genusLw (_ : PUnit) (x : ℕ × Bool) : List (α × Bool) :=
  [sLet a b (4 * (x.1 % q) + (if x.2 then 1 else 0))]

/-! ### The base point -/

theorem genusAtt_base :
    genusAtt ρ a b q (gBase q) = ptBase (genusW ρ a b q) := by
  rw [gBase, att_V, vertLab_of_even (by rw [cyc_mod_two])]
  rfl

theorem genus_hcb :
    IsPath (orderCx (PresPos (genusW ρ a b q))).src (orderCx (PresPos (genusW ρ a b q))).tgt []
      (ptBase (genusW ρ a b q)) (genusAtt ρ a b q (gBase q)) :=
  (genusAtt_base ρ a b q).symm

/-! ### The reading -/

theorem genus_index (x : ℕ × Bool) :
    8 * (x.1 % q) + (if x.2 then 2 else 0)
      = 2 * (4 * (x.1 % q) + (if x.2 then 1 else 0)) := by
  rcases x with ⟨n, i⟩
  grind

theorem genus_index_lt (x : ℕ × Bool) :
    4 * (x.1 % q) + (if x.2 then 1 else 0) < (surfWord a b q).length := by
  have hq : x.1 % q < q := Nat.mod_lt _ (Nat.pos_of_neZero q)
  rw [surfWord_length]
  grind

/-- **The loop of the distinguished generator reads its letter.** -/
theorem genus_hread s x :
    Htpy (orderCx (PresPos (genusW ρ a b q))) (ptBase (genusW ρ a b q))
      (ptBase (genusW ρ a b q))
      ([] ++ mapPath (orderCxMap (genusAtt ρ a b q) (genusAtt ρ a b q).monotone) (gSig q x)
        ++ revPath [])
      (wordLoop (genusW ρ a b q) (genusLw a b q s x)) := by
  set k : ℕ := 4 * (x.1 % q) + (if x.2 then 1 else 0) with hkdef
  have hk := genus_index_lt a b q x
  -- the loop of the generator is the side of the polygon carrying the letter `k`
  have hsig : gSig q x
      = bdEdge (gc q) (cyc (8 * q) (2 * k)) ++ bdEdge (gc q) (cyc (8 * q) (2 * k + 1)) := by
    have h1 : gSig q x = gPath q (2 * k) := by
      rw [gSig_eq, genus_index]
    rw [h1]
    exact pPath_eq (gc q) (2 * k)
  -- the letter read is the letter `k` of the surface word
  have hlet : (genusW ρ a b q (Sum.inr PUnit.unit))[k]'hk = sLet a b k := by
    have h := surfWord_getElem? a b q k (by
      have := genus_index_lt a b q x
      rw [surfWord_length] at this
      exact this)
    have h' := h
    rw [List.getElem?_eq_getElem hk] at h'
    exact Option.some.inj h'
  have hmain := htpy_mapPath_letter (w := genusW ρ a b q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM a b q) (genus_hvlab a b q) (genus_helb a b q) (gc q) k hk
  rw [hlet] at hmain
  rw [hsig]
  have hword : wordLoop (genusW ρ a b q) (genusLw a b q s x)
      = letterLoop (genusW ρ a b q) (sLet a b k) := by
    simp [genusLw, wordLoop, hkdef]
  simp_all

/-! ### The relator of the block -/

/-! ### The theorem applied to the block -/

/-! ### Simultaneous substitutions for an arbitrary family of relators -/

end Genus

end Davis

namespace Davis

open ASC Genus

section GenusSurface

variable (q : ℕ) [NeZero q]

/-! ### Reading the labels -/

/-- Two positions of the boundary carry the same edge of the surface exactly when they agree on
the commutator, on the letter, and on the half of the side. -/
theorem gec_eq_iff' m n :
    gec q m = gec q n ↔
      (m.val / 2 / 4 = n.val / 2 / 4 ∧
        m.val / 2 % 4 % 2 = n.val / 2 % 4 % 2 ∧
        (m.val % 2 + (if 2 ≤ m.val / 2 % 4 then 1 else 0)) % 2
          = (n.val % 2 + (if 2 ≤ n.val / 2 % 4 then 1 else 0)) % 2) := by
  have hm2 : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
  have hn2 : n.val % 2 = 0 ∨ n.val % 2 = 1 := by omega
  by_cases h2 : 2 ≤ m.val / 2 % 4 <;> by_cases h4 : 2 ≤ n.val / 2 % 4 <;>
    rcases hm2 with h1 | h1 <;> rcases hn2 with h3 | h3 <;>
    simp [gec, Prod.ext_iff, Fin.ext_iff, decide_eq_decide, h1, h2, h3, h4] <;> omega

/-! ### The polygon data of the surface of genus `q` -/

theorem genus_pairs : EdgePairs (gec q) := by
  intro i
  have hmlt : 8 * (i.val / 2 / 4) + 2 * (if i.val / 2 % 4 < 2 then i.val / 2 % 4 + 2
      else i.val / 2 % 4 - 2) + (1 - i.val % 2) < 8 * q := by
    split_ifs <;> omega
  refine ⟨⟨_, hmlt⟩, ?_, ?_, ?_⟩
  · grind
  · rw [gec_eq_iff']
    refine ⟨?_, ?_, ?_⟩ <;> simp [] <;> split_ifs <;> omega
  · intro k hk
    rw [gec_eq_iff'] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    rw [Fin.ext_iff, Fin.ext_iff]
    simp []
    split_ifs at h3 ⊢ <;> omega

theorem genus_noLoop : NoLoopSide (gvc q) := by
  intro p
  have hq := Nat.pos_of_neZero q
  have hp := p.isLt
  have hs := fin_succ_val p
  have hpar : (p + 1).val % 2 = (p.val + 1) % 2 := by
    rw [hs]
    rcases Nat.lt_or_ge (p.val + 1) (8 * q) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have he : p.val + 1 = 8 * q := by omega
      rw [he, Nat.mod_self]
      omega
  by_cases h : p.val % 2 = 0
  · rw [gvc, if_pos h, gvc, if_neg (by omega)]
    simp
  · rw [gvc, if_neg h, gvc, if_pos (by omega)]
    simp

theorem genus_vc_surj : Function.Surjective (gvc q) := by
  have hq := Nat.pos_of_neZero q
  rintro (_ | ⟨h, i⟩)
  · exact ⟨⟨0, by omega⟩, by rw [gvc]; simp⟩
  · have hh := h.isLt
    refine ⟨⟨2 * (4 * h.val + (if i then 1 else 0)) + 1, by split_ifs <;> omega⟩, ?_⟩
    have hval : (⟨2 * (4 * h.val + (if i then 1 else 0)) + 1, by split_ifs <;> omega⟩ :
        Fin (8 * q)).val = 2 * (4 * h.val + (if i then 1 else 0)) + 1 := rfl
    rw [gvc, if_neg (by rw [hval]; split_ifs <;> omega)]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · grind
    · grind

theorem genus_ec_surj : Function.Surjective (gec q) := by
  have hq := Nat.pos_of_neZero q
  rintro ⟨h, i, b⟩
  have hh := h.isLt
  refine ⟨⟨2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0), by
    split_ifs <;> omega⟩, ?_⟩
  have e1 : (2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0)) / 2 / 4 = h.val := by grind
  have e2 : (2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0)) / 2 % 4 =
      (if i then 1 else 0) := by
    split_ifs <;> omega
  have e3 : (2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0)) % 2 =
      (if b then 1 else 0) := by
    split_ifs <;> omega
  simp only [gec, Prod.mk.injEq]
  grind

/-- **The identification of the boundary of the `4q`-gon is a polygon gluing**: the sides are
glued in pairs, no side becomes a loop, and every vertex and every edge occurs. -/
theorem genus_polygonData : PolygonData (gvc q) (gec q) where
  three_le := by have := Nat.pos_of_neZero q; omega
  pairs := genus_pairs q
  noLoop := genus_noLoop q
  vc_surj := genus_vc_surj q
  ec_surj := genus_ec_surj q


def genusClosedSurface : ClosedSurfacePoset (SCell (gvc q) (gec q) (gc q)) :=
  closedSurfacePoset_SCell (gc q) (genus_polygonData q)

/-- The triangulation of the surface of genus `q` is two-dimensional. -/
theorem genus_chain_card_le_three {s}
    (hs : s ∈ (orderComplex (SCell (gvc q) (gec q) (gc q))).faces) : s.card ≤ 3 :=
  (genusClosedSurface q).toSurfaceRank.chain_card_le_three hs

end GenusSurface

end Davis

namespace Davis
namespace Genus

open ASC

variable (q : ℕ) [NeZero q]

/-- **Lemma 3.2 (ii) for the block of genus `q`.**  All three-cubes of the truncated cube complex
over the triangulation of the closed surface of genus `q` are removed by elementary collapses,
leaving a two-dimensional spine. -/
theorem genus_spine_collapse :
    ∃ l,
      Collapse.IsCollapse (spineInc (orderComplex (SCell (gvc q) (gec q) (gc q)))) l
        (topCubes (orderComplex (SCell (gvc q) (gec q) (gc q)))) :=
  exists_spine_collapse_SCell (gc q) (genus_polygonData q)

end Genus
end Davis

namespace SurfaceWordExpansion


variable {α Jr I : Type u}
  (ρ : Jr ⊕ PUnit.{u + 1} → FreeGroup α) (w : I → FreeGroup α) (ps : List (I × I))

/-- The formal surface word in the newly named generators. -/
def formalSurface : FreeGroup (α ⊕ I) :=
  Davis.commWord (fun i => FreeGroup.of (Sum.inr i)) ps

/-- Retained relators, word definitions, and the formal surface relator. -/
def expandedRel : (Jr ⊕ I) ⊕ PUnit.{u + 1} → FreeGroup (α ⊕ I)
  | Sum.inl (Sum.inl j) => FreeGroup.map Sum.inl (ρ (Sum.inl j))
  | Sum.inl (Sum.inr i) => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹
  | Sum.inr _ => formalSurface (α := α) ps

/-- Eliminate each new name by substituting the word it names. -/
def foldNames : FreeGroup (α ⊕ I) →* FreeGroup α :=
  FreeGroup.lift (Sum.elim FreeGroup.of w)

 theorem foldNames_map_inl (v : FreeGroup α) :
    foldNames w (FreeGroup.map (Sum.inl (β := I)) v) = v := by
  have h : (foldNames w).comp (FreeGroup.map (Sum.inl (β := I))) = MonoidHom.id _ := by aesop
  exact DFunLike.congr_fun h v

 theorem foldNames_formalSurface :
    foldNames w (formalSurface (α := α) ps) = Davis.commWord w ps := by simp [formalSurface, Davis.map_commWord, foldNames]

/-- The defining relators identify each new name with the prescribed old word. -/
 theorem name_eq_word (i : I) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (expandedRel ρ w ps)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := by
  have h : (QuotientGroup.mk
      (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) :
        PresGroup (expandedRel ρ w ps)) = 1 :=
    (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inr i), rfl⟩)
  change (QuotientGroup.mk' (relSub (expandedRel ρ w ps)))
    (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) = 1 at h
  rw [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

variable (hrho : ρ (Sum.inr PUnit.unit) = Davis.commWord w ps)

include hrho

 theorem old_relator_eq_one (j : Jr ⊕ PUnit.{u + 1}) :
    (QuotientGroup.mk (FreeGroup.map (Sum.inl (β := I)) (ρ j)) :
      PresGroup (expandedRel ρ w ps)) = 1 := by
  rcases j with j | s
  · exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inl j), rfl⟩)
  · cases s
    rw [hrho]
    let q := QuotientGroup.mk' (relSub (expandedRel ρ w ps))
    change q (FreeGroup.map Sum.inl (Davis.commWord w ps)) = 1
    rw [Davis.map_commWord, Davis.map_commWord]
    have he : Davis.commWord (fun i => q (FreeGroup.map Sum.inl (w i))) ps =
        q (formalSurface (α := α) ps) := by
      rw [formalSurface, Davis.map_commWord]
      exact Davis.commWord_congr (fun i => (name_eq_word ρ w ps i).symm) ps
    rw [he]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩)

/-- The old generators map into the named presentation group. -/
def inclusion : PresGroup ρ →* PresGroup (expandedRel ρ w ps) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (expandedRel ρ w ps))).comp (FreeGroup.map Sum.inl))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      exact old_relator_eq_one ρ w ps hrho j)

 theorem folded_relator_eq_one (j : (Jr ⊕ I) ⊕ PUnit.{u + 1}) :
    (QuotientGroup.mk (foldNames w (expandedRel ρ w ps j)) : PresGroup ρ) = 1 := by
  rcases j with j | s
  · rcases j with j | i
    · change (QuotientGroup.mk (foldNames w (FreeGroup.map Sum.inl (ρ (Sum.inl j)))) :
        PresGroup ρ) = 1
      rw [foldNames_map_inl]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
    · change (QuotientGroup.mk' (relSub ρ))
        (foldNames w (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹)) = 1
      rw [map_mul, map_inv, foldNames_map_inl]
      simp [foldNames]
  · cases s
    rw [show expandedRel ρ w ps (Sum.inr PUnit.unit) = formalSurface (α := α) ps from rfl,
      foldNames_formalSurface, ← hrho]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩)

/-- Word substitution induces the inverse map on presented groups. -/
def elimination : PresGroup (expandedRel ρ w ps) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub ρ)).comp (foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact folded_relator_eq_one ρ w ps hrho j)

 theorem elimination_inclusion (g : PresGroup ρ) :
    elimination ρ w ps hrho (inclusion ρ w ps hrho g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change (QuotientGroup.mk (foldNames w (FreeGroup.map Sum.inl v)) : PresGroup ρ) = _
    rw [foldNames_map_inl]

 theorem inclusion_elimination (g : PresGroup (expandedRel ρ w ps)) :
    inclusion ρ w ps hrho (elimination ρ w ps hrho g) = g := by
  have h : ((QuotientGroup.mk' (relSub (expandedRel ρ w ps))).comp
      (FreeGroup.map (Sum.inl (β := I)))).comp (foldNames w) =
        QuotientGroup.mk' (relSub (expandedRel ρ w ps)) := by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · simp [foldNames]
    · simp [foldNames, name_eq_word]
  induction g using QuotientGroup.induction_on with
  | H v => exact DFunLike.congr_fun h v

/-- Naming all the marked words preserves the original presentation group. -/
def groupEquiv : PresGroup ρ ≃* PresGroup (expandedRel ρ w ps) where
  toFun := inclusion ρ w ps hrho
  invFun := elimination ρ w ps hrho
  left_inv := elimination_inclusion ρ w ps hrho
  right_inv := inclusion_elimination ρ w ps hrho
  map_mul' := map_mul _

end SurfaceWordExpansion

end FiniteChains

