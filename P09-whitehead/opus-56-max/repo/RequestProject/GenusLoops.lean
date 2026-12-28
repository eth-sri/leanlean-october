module

public import RequestProject.OrderNerveClosedBallChart
public import RequestProject.PresPosetGroupEquiv

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Davis
open RACG Mirror Comb
section
/-!
# The face poset of a polygon with identified boundary

This file builds the **cell structure of a closed surface presented by a polygon with identified
sides**, as a finite partial order — the face poset of a regular cell decomposition.  Its
comparability graph is the nerve used by the chamber construction
(`RequestProject/CmpNerve.lean`), so the corresponding simplicial complex is the barycentric
subdivision of that cell structure: a genuine triangulation of the surface.

The decomposition has three layers.

* **The identified boundary.**  The boundary of the polygon is a cycle of `M` edges; its
  positions are `Fin M`.  The identification of the sides of the polygon is given by the two
  labelling maps `vc : Fin M → κ` and `ec : Fin M → ι`: the vertex at the position `p` of the
  polygon is the vertex `vc p` of the surface, and the edge from the position `p` to the
  position `p+1` is the edge `ec p` of the surface.  Different positions carrying the same label
  are glued.  The cells are `vtx v` and `bed e`.
* **The collar.**  A parallel copy of the boundary cycle, *not* identified: the vertices
  `cvx p` and the edges `ced p`, together with the edges `dia p` (from the boundary vertex at
  `p` to the collar vertex at `p`), `gdi p` (from the boundary vertex at `p` to the collar
  vertex at `p+1`) and the two triangles `tr1 p`, `tr2 p` which fill the quadrilateral between
  the boundary edge `p` and the collar edge `p`.
* **The interior fan.**  A centre `ctr`, the radii `rad p` from the centre to the collar vertex
  at `p`, and the triangles `inn p` filling the cone over the collar.

The strict face order `plt` is transitive as soon as the identification of the boundary is
consistent with the identification of its endpoints, which is the hypothesis `hcompat`: two
positions carrying the same edge label carry, in one of the two possible orders, the same pair
of endpoint labels.
-/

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
  complete := by
    intro x
    cases x <;> simp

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

theorem rk_lt_of_plt {x y : Cell κ ι M} (h : plt vc ec x y) : x.rk < y.rk := by
  cases x <;> cases y <;> simp_all [plt, rk]

theorem plt_irrefl (x : Cell κ ι M) : ¬ plt vc ec x x := fun h => absurd (rk_lt_of_plt h) (by omega)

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
def Compat (vc : Fin M → κ) (ec : Fin M → ι) : Prop :=
  ∀ i j : Fin M, ec i = ec j →
    (vc i = vc j ∧ vc (i + 1) = vc (j + 1)) ∨ (vc i = vc (j + 1) ∧ vc (i + 1) = vc j)

theorem plt_trans (hc : Compat vc ec) {x y z : Cell κ ι M} (hxy : plt vc ec x y)
    (hyz : plt vc ec y z) : plt vc ec x z := by
  cases y with
  | vtx _ => simp_all [plt]
  | cvx _ => simp_all [plt]
  | ctr => simp_all [plt]
  | tr1 _ => simp_all [plt]
  | tr2 _ => simp_all [plt]
  | inn _ => simp_all [plt]
  | bed e =>
      cases x with
      | vtx v =>
          cases z with
          | tr1 p =>
              obtain ⟨i, hi, hv⟩ := hxy
              rcases hc i p (by aesop) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hv with rfl | rfl
              all_goals simp_all [plt]
          | _ => simp_all [plt]
      | _ => simp_all [plt]
  | ced r =>
      cases x with
      | cvx q =>
          cases z <;> simp_all [plt]
      | _ => simp_all [plt]
  | dia r =>
      cases x with
      | vtx v =>
          cases z <;> simp_all [plt]
      | cvx q =>
          cases z <;> simp_all [plt]
      | _ => simp_all [plt]
  | gdi r =>
      cases x with
      | vtx v =>
          cases z <;> simp_all [plt]
      | cvx q =>
          cases z <;> simp_all [plt]
      | _ => simp_all [plt]
  | rad r =>
      cases x with
      | cvx q =>
          cases z <;> simp_all [plt]
      | ctr =>
          cases z <;> aesop
      | _ => simp_all [plt]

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
    all_goals grind [plt_trans, sle]
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    cases hba <;> grind [plt_asymm]

instance instDecidableEqSCell [DecidableEq κ] [DecidableEq ι] (hc : Compat vc ec) :
    DecidableEq (SCell vc ec hc) := inferInstanceAs (DecidableEq (Cell κ ι M))

instance instFintypeSCell [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (hc : Compat vc ec) : Fintype (SCell vc ec hc) := inferInstanceAs (Fintype (Cell κ ι M))

variable (vc ec)

/-- A cell of the poset, from a cell of the polygon. -/
def toS (hc : Compat vc ec) (x : Cell κ ι M) : SCell vc ec hc := x

variable {vc ec}

theorem le_of_plt (hc : Compat vc ec) {x y : Cell κ ι M} (h : plt vc ec x y) :
    toS vc ec hc x ≤ toS vc ec hc y := Or.inr h

end Order

end
/-! Actual finite fillings in lifted attaching intersections. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}

open Nerve
/-! Local degree-two generation and degree-one intersection fillings on actual covers. -/

omit [Fintype V] in
theorem generatesDegreeIn_cover_chamber [Nonempty X] (hf : IsPosetCover f)
    (w : CayGroup A) :
    GeneratesDegreeIn (fun p : P => InZChamber w (f p))
      (fun p => InZBase (f p)) 3 := by
  classical
  by_cases hw : M w
  · exact generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_cover_marked_chamber hf w hw)
  · exact generatesDegreeIn_of_fillsDegreeIn (by
    apply fillsDegreeIn_of_subtype (by
      obtain ⟨p, hp⟩ := hf.surj (zApex   hw)
      refine ⟨p, ?_⟩
      rw [hp]
      exact inZChamber_zApex   hw)
    intro c hi hd hc
    exact nerve_twoCycle_filling_of_strict
      (strict_twoCycle_cover_unmarked_chamber hf w hw) c hi hd hc)

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! Degree-two generation on actual poset covers of the modified chamber construction. -/
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] [Nonempty X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}
  {P : Type u} [PartialOrder P] {f : P → Zpos A X M att}

theorem generatesDegreeIn_cover_zupto (hf : IsPosetCover f) (n : ℕ) :
    GeneratesDegreeIn (fun p : P => ZUpto n (f p)) (fun p => InZBase (f p)) 3 :=
  chamber_induction (In := fun x p => InZChamber x (f p)) (J := fun x p => ZJSet x (f p))
    (fun h => inZChamber_of_le (hf.mono h)) mem_shorter_zchamber_iff mem_earlier_zchamber_iff
    (Φ := fun U => GeneratesDegreeIn U (fun p => InZBase (f p)) 3)
    (generatesDegreeIn_cover_chamber hf 1) (fun x hx U hup hU h =>
      generatesDegreeIn_union_of_unmixed (n := 2) (fun _ => Iff.rfl)
        (fun p q hpq hp _ => hp.imp (fun h => ⟨h, hup p q hpq h⟩)
          fun h => ⟨h, inZChamber_of_le (hf.mono hpq) h⟩)
        h (generatesDegreeIn_cover_chamber hf x)
        (fillsDegreeIn_congr
          (fun p => (and_iff_right_of_imp zJSet_imp_inZChamber).symm.trans (hU p).symm)
          (by
            let q := (zJSetOrderIso   (M := M) (att := att) x).symm (interTop hx)
            apply fillsDegreeIn_of_subtype (by
              obtain ⟨p, hp⟩ := hf.surj q.1 <;> grind)
            intro c hi hd hc
            exact nerve_oneCycle_filling_of_strict
              (fun c hc => by
                let S : Set (Zpos A X M att) := {z | ZJSet x z}
                let e := zJSetOrderIso   (M := M) (att := att) x
                let g  := fun q => e.symm (interRho (e q))
                let b  := e.symm (interTop hx)
                exact strict_oneCycle_cover_roof (IsPosetCover.restriction f S hf)
                  g (fun _ _ h =>
                  e.symm.monotone (interRho_mono (e.monotone h))) (by
                  intro q
                  have h := e.symm.monotone (interRho_le (e q))
                  aesop) b (fun q =>
                  e.symm.monotone (interRho_le_top hx _)) c hc) c hi hd hc))) n

def coverChainBound (c : Nerve.Ch P) : ℕ :=
  c.support.sup (fun l => (l.map (fun p => zlen (f p))).sum)

/-! Genuine finite cellular two-cycle generation in the actual covering poset. -/
theorem exists_cover_base_cellular_cycle (hf : IsPosetCover f)
    (z : OrdTri P →₀ ℤ) (hz : Comb.bdry2 (orderCx P) z = 0) :
    ∃ c : OrdTri P →₀ ℤ,
      c ∈ Finsupp.supported ℤ ℤ (ordTriOn (fun p => InZBase (f p))) ∧
      Comb.bdry2 (orderCx P) c = 0 ∧
      ∃ y : OrdTet P →₀ ℤ, z = c + ordBoundary3 y := by
  obtain ⟨c₀, hc₀, y₀, hy₀, hdc₀, he₀⟩ := (by
    obtain ⟨d, hdb, y, hy, hdd, he⟩ := generatesDegreeIn_cover_zupto hf
      (coverChainBound (f := f) (ordNerveChain2 z)) (ordNerveChain2 z) (by
        rw [mem_incOn_iff]
        intro l hl
        refine ⟨(mem_inc_iff (ordNerveChain2 z)).1 (ordNerveChain2_mem_inc z) l hl, ?_⟩
        intro p hp
        obtain ⟨y, hy, hyp⟩ := zUpto_zlen (f p)
        refine ⟨y, ?_, hyp⟩
        have h1 : zlen (f p) ≤ (l.map (fun q => zlen (f q))).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
        exact hy.trans (h1.trans (Finset.le_sup
          (f := fun l : List P => (l.map (fun q => zlen (f q))).sum) hl))) (ordNerveChain2_lengthProjection z) ((ordNerveChain2_cycle_iff z).mpr hz)
    exact ⟨d, hdb, y, incOn_le_inc _ hy, hdd, he⟩ : ∃ d ∈ IncOn (fun p => InZBase (f p)), ∃ y ∈ Nerve.Inc P,
      Nerve.bdry d = 0 ∧ (ordNerveChain2 z) = d + Nerve.bdry y)
  let c := lengthProjection 3 c₀
  let y := lengthProjection 4 y₀
  have hc : c ∈ IncOn (fun p => InZBase (f p)) := lengthProjection_mem_incOn _ hc₀
  have hy : y ∈ Nerve.Inc P := lengthProjection_mem_inc _ hy₀
  have hdc : Nerve.bdry c = 0 := by
    dsimp only [c]
    rw [← lengthProjection_bdry, hdc₀, map_zero]
  have he : ordNerveChain2 z = c + Nerve.bdry y := by
    have h := congrArg (lengthProjection 3) he₀
    rw [ordNerveChain2_lengthProjection, map_add, lengthProjection_bdry] at h
    exact h
  have hec : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    rw [ordNerveChain2_decode (incOn_le_inc _ hc)]
    exact lengthProjection_idempotent _ _
  have hey : ordNerveChain3 (decodeOrdNerve3 y) = y := by
    rw [ordNerveChain3_decode hy]
    exact lengthProjection_idempotent _ _
  refine ⟨decodeOrdNerve2 c, decodeOrdNerve2_supported hc, ?_, decodeOrdNerve3 y, ?_⟩
  · apply (ordNerveChain2_cycle_iff _).mp
    rw [hec, hdc]
  · apply ordNerveChain2_injective
    rw [map_add, hec, ordNerveChain2_ordBoundary3, hey]
    exact he

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Cell
/-!
# The cells of the surface poset, their incidences and the paths of the subdivision

This file names the cells of the poset of `RequestProject/SurfacePoset.lean` inside the poset
itself, records the incidences between them (which faces lie in which cell) and assembles the
edge paths of the barycentric subdivision that are used to fill the polygon:

* `bdEdge p` — the boundary edge at the position `p`, crossed from the vertex at `p` to the
  vertex at `p+1`;
* `delta p` — from the collar vertex at `p` to the boundary vertex at `p`;
* `gam p` — along the collar, from `p` to `p+1`;
* `gg p` — the diagonal, from the boundary vertex at `p` to the collar vertex at `p+1`;
* `alph p` — from the centre to the collar vertex at `p`, and `ray p` from the centre to the
  boundary vertex at `p`.

Each of them is a path of `orderCx (NeSpx (cmpRel (SCell vc ec hc)))`, i.e. of the barycentric
subdivision of the triangulation, and for each of the three families of triangles the
corresponding loop stays inside the star of one triangle.
-/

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

/-- The collar edge at the position `p`. -/
def cF (hc : Compat vc ec) (p : Fin M) : SCell vc ec hc := toS vc ec hc (ced p)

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

omit [DecidableEq κ] [DecidableEq ι] in
theorem cV_le_cE (p : Fin M) : cV hc p ≤ cE hc p :=
  le_of_plt hc (⟨p, rfl, Or.inl rfl⟩)

omit [DecidableEq κ] [DecidableEq ι] in
theorem cV1_le_cE (p : Fin M) : cV hc (p + 1) ≤ cE hc p :=
  le_of_plt hc (⟨p, rfl, Or.inr rfl⟩)

/-! ### The paths -/

/-- The boundary edge at `p`, crossed from the vertex at `p` to the vertex at `p+1`. -/
def bdEdge (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel (SCell vc ec hc)))).E × Bool) :=
  edgeHop (cV_le_cE hc p) ++ edgeHopRev (cV1_le_cE hc p)

theorem isPath_bdEdge (p : Fin M) :
    IsPath (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).src
      (orderCx (NeSpx (cmpRel (SCell vc ec hc)))).tgt (bdEdge hc p)
      (spx1 (cV hc p)) (spx1 (cV hc (p + 1))) :=
  (isPath_edgeHop _).append (isPath_edgeHopRev _)

end Cells

open PresModel
section
/-!
# The marking of the polygon: the cellular map into the model of the presentation complex

The polygon of `RequestProject/SurfacePoset.lean` is *marked*: its boundary is subdivided into
the letters of a chosen relator word `w j₀`, and the marking is a **monotone map of the face
poset of the surface into the poset model of the presentation complex**.  Monotonicity is what
makes it a cellular map, and it is the only thing the chamber construction asks of an attaching
map.

The marking is forced by the geometry:

* a boundary vertex and a boundary edge go to the cell of the subdivided rose carrying the same
  letter of the word (this is what makes the boundary of the polygon read the word);
* the collar is the attaching circle of the two-cell of the relator `j₀`: the collar vertex and
  the collar edge at the position `p` go to the corresponding point of that circle;
* the triangles of the collar are degenerate: they go to the one-cell of the rose carrying the
  letter, and so do the two diagonals;
* the centre, the radii and the triangles of the fan go to the two-cell of the relator `j₀`.

`FiniteChains.Davis.surfAtt` is the resulting attaching map `NeSpx (cmpRel …) →o PresPos w`.
-/

section Label

variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J}
  {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι}
  {vlab : κ → Rose α} {elb : ι → Rose α}

/-! ### The position arithmetic -/

theorem fin_succ_val (p : Fin M) : (p + 1).val = (p.val + 1) % M := by
  grind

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
theorem half_lt (p : Fin M) : p.val / 2 < (w j₀).length := by
  omega

omit [NeZero M] in
theorem aFun_cVtx (p : Fin M) : aFun w (cVtx w j₀ p) = vertLab (w j₀) p.val := by
  obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by omega)
  by_cases h : p.val % 2 = 0 <;> simp_all [cVtx, aFun, vertLab]

/-! ### The labels of the boundary -/

omit [NeZero M] in
theorem vertLab_le_edgeLab' (p : Fin M) :
    vertLab (w j₀) p.val ≤ edgeLab (w j₀) p.val :=
  vertLab_le_edgeLab (by omega)

theorem vertLab_succ_le_edgeLab' (p : Fin M) :
    vertLab (w j₀) (p + 1).val ≤ edgeLab (w j₀) p.val := by
  have hsucc := fin_succ_val p
  rcases Nat.lt_or_ge _ M with hlt1 | hge
  · rw [(by rw [hsucc, Nat.mod_eq_of_lt hlt1] : (p + 1).val = p.val + 1)]
    exact vertLab_succ_le_edgeLab (by omega)
  · rw [(by
      rw [hsucc, show p.val + 1 = M by omega, Nat.mod_self] : (p + 1).val = 0)]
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

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab helb in
theorem iCirc_cVtx_le_apex (p : Fin M) : iCirc w (cVtx w j₀ p) ≤ apexOf w j₀ :=
  iCirc_le_apexOf w _ (half_lt hM p)

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] hvlab helb in
theorem iCirc_cEdg_le_apex (p : Fin M) : iCirc w (cEdg w j₀ p) ≤ apexOf w j₀ :=
  iCirc_le_apexOf w _ (half_lt hM p)

omit [DecidableEq κ] [DecidableEq ι] hvlab in
theorem iCirc_cVtx_succ_le_bed (p : Fin M) :
    iCirc w (cVtx w j₀ (p + 1)) ≤ iRose w (elb (ec p)) := by
  refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
  rw [aFun_cVtx hM _, helb p]
  exact vertLab_succ_le_edgeLab' hM p

omit [NeZero M] [DecidableEq κ] [DecidableEq ι] in
theorem vlab_le_elb (p : Fin M) : iRose w (vlab (vc p)) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  simp_all [vertLab_le_edgeLab']

omit [DecidableEq κ] [DecidableEq ι] in
theorem vlab_succ_le_elb (p : Fin M) :
    iRose w (vlab (vc (p + 1))) ≤ iRose w (elb (ec p)) := by
  refine (iRose_monotone w) ?_
  simp_all [vertLab_succ_le_edgeLab']

omit [DecidableEq κ] [DecidableEq ι] in
/-- **The marking is monotone on strict faces.** -/
theorem gLab_le_of_plt {x y : Cell κ ι M} (h : plt vc ec x y) :
    gLab w j₀ vc ec vlab elb x ≤ gLab w j₀ vc ec vlab elb y := by
  cases x with
  | vtx v =>
      cases y with
      | bed e =>
          obtain ⟨i, hi, hv⟩ := h
          rw [← hi]
          rcases hv with rfl | rfl
          · exact vlab_le_elb hM hvlab helb i
          · exact vlab_succ_le_elb hM hvlab helb i
      | dia p =>
          have hv : vc p = v := h
          aesop
      | gdi p =>
          rw [← h]
          exact vlab_le_elb hM hvlab helb p
      | tr1 p =>
          rcases h with hv | hv
          · rw [← hv]; exact vlab_le_elb hM hvlab helb p
          · rw [← hv]; exact vlab_succ_le_elb hM hvlab helb p
      | tr2 p =>
          rw [← h]
          exact vlab_le_elb hM hvlab helb p
      | _ => simp_all [plt]
  | cvx q =>
      cases y with
      | ced r =>
          rcases h with rfl | rfl
          · exact (iCirc_monotone w) (by
            by_cases h : q.val % 2 = 0
            · rw [cVtx, cEdg, if_pos h, if_pos h]
              exact TCirc.cor_le_cedgL w (half_lt hM q)
            · rw [cVtx, cEdg, if_neg h, if_neg h]
              exact TCirc.cmid_le_cedgR w (half_lt hM q))
          · exact (iCirc_monotone w) (by
            have hsucc := fin_succ_val r
            by_cases h : r.val % 2 = 0
            · -- the next position is the midpoint of the same letter
              have hval : (r + 1).val = r.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt (by omega)]
              rw [cVtx, cEdg, if_neg (by omega), if_pos h, (by omega : _ / 2 = r.val / 2)]
              exact TCirc.cmid_le_cedgL w (half_lt hM r)
            · -- the next position is the corner in front of the next letter
              rw [cVtx, cEdg, if_neg h]
              rcases Nat.lt_or_ge _ M with hlt1 | hge
              · have hval : (r + 1).val = r.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt hlt1]
                rw [if_pos (by omega), (by omega : _ / 2 = r.val / 2 + 1), ← (by
                  rw [TCirc.csucc, Nat.mod_eq_of_lt (by omega)] : TCirc.csucc w j₀ (r.val / 2) = r.val / 2 + 1)]
                exact TCirc.cor_csucc_le_cedgR w (half_lt hM r)
              · have hval : (r + 1).val = 0 := by
                  rw [hsucc, show r.val + 1 = M by omega, Nat.mod_self]
                rw [if_pos (by omega), (by omega : _ / 2 = 0), ← (by
                  rw [TCirc.csucc, show r.val / 2 + 1 = (w j₀).length by omega, Nat.mod_self] : TCirc.csucc w j₀ _ = 0)]
                exact TCirc.cor_csucc_le_cedgR w (half_lt hM r))
      | dia r =>
          rw [h]
          exact (by
            rw [hvlab r, ← aFun_cVtx hM r]
            exact iCirc_le_iRose_aFun w _ : iCirc w (cVtx w j₀ r) ≤ iRose w (vlab (vc r)))
      | gdi r =>
          rw [h]
          exact iCirc_cVtx_succ_le_bed hM helb r
      | rad r =>
          grind [iCirc_cVtx_le_apex, gLab]
      | tr1 p =>
          rw [h]
          exact iCirc_cVtx_succ_le_bed hM helb p
      | tr2 p =>
          rcases h with rfl | rfl
          · refine le_trans (iCirc_le_iRose_aFun w _) ((iRose_monotone w) ?_)
            rw [aFun_cVtx hM q, helb q]
            exact vertLab_le_edgeLab' hM q
          · exact iCirc_cVtx_succ_le_bed hM helb p
      | inn p =>
          grind [iCirc_cVtx_le_apex, gLab]
      | _ => simp_all [plt]
  | ctr =>
      cases y <;> aesop
  | bed e =>
      cases y with
      | tr1 p =>
          have he : e = ec p := h
          aesop
      | _ => simp_all [plt]
  | ced r =>
      cases y with
      | tr2 p =>
          rw [h]
          exact (by
            rw [helb p, ← (by
              obtain ⟨q, hq⟩ := getElem?_half (l := w j₀) (p := p.val) (by omega)
              by_cases h : p.val % 2 = 0 <;> simp_all [cEdg, aFun, edgeLab] : aFun w (cEdg w j₀ p) = edgeLab (w j₀) p.val)]
            exact iCirc_le_iRose_aFun w _ : iCirc w (cEdg w j₀ p) ≤ iRose w (elb (ec p)))
      | inn p =>
          grind [iCirc_cEdg_le_apex, gLab]
      | _ => simp_all [plt]
  | dia r =>
      cases y with
      | tr1 p =>
          rw [h]
          exact vlab_succ_le_elb hM hvlab helb p
      | tr2 p =>
          rw [h]
          exact vlab_le_elb hM hvlab helb p
      | _ => simp_all [plt]
  | gdi r =>
      cases y with
      | tr1 p =>
          have hr : r = p := h
          aesop
      | tr2 p =>
          have hr : r = p := h
          aesop
      | _ => simp_all [plt]
  | rad r =>
      cases y <;> aesop
  | tr1 p => simp_all [plt]
  | tr2 p => simp_all [plt]
  | inn p => simp_all [plt]

variable (hc : Compat vc ec)

/-- **The marking as a monotone map of the face poset of the surface.** -/
def gHom : SCell vc ec hc →o PresPos w where
  toFun x := gLab w j₀ vc ec vlab elb x
  monotone' := by
    rintro x y (rfl | h)
    all_goals grind [gLab_le_of_plt]

omit [DecidableEq κ] [DecidableEq ι] in
@[simp] theorem gHom_apply (x : Cell κ ι M) :
    gHom hM hvlab helb hc (toS vc ec hc x) = gLab w j₀ vc ec vlab elb x := rfl

/-- **The attaching map of the surface block**: the marking, read on the chains of the
barycentric subdivision. -/
def surfAtt : NeSpx (cmpRel (SCell vc ec hc)) →o PresPos w :=
  nerveAtt (gHom hM hvlab helb hc)

end Label

end
end FiniteChains.Davis
namespace FiniteChains.Davis
open Cell ASC
/-!
# The polygon with identified sides is a closed surface: the local conditions

`RequestProject/SurfacePoset.lean` builds the face poset `SCell vc ec hc` of a polygon with `M`
boundary positions whose sides are identified by the labellings `vc` and `ec`.  The nerve of the
block is the comparability graph of this poset, so the simplicial complex of the construction is
its order complex.

This file verifies, for that poset, the local conditions of a two-dimensional closed cell
structure (`FiniteChains.ASC.SurfaceRank`), under the hypotheses which say that the boundary
identification is the identification of the sides of a polygon:

* `FiniteChains.Davis.EdgePairs` — every edge of the surface comes from exactly two positions of
  the boundary of the polygon (the sides are glued in pairs);
* `FiniteChains.Davis.NoLoopSide` — no side of the polygon is a loop, i.e. the two endpoints of
  a side stay distinct after the identification;
* surjectivity of `vc` and `ec` — every vertex and every edge of the surface really occurs.

The result is `FiniteChains.Davis.surfaceRank_SCell`, and with it
`FiniteChains.Davis.edgeInTwoTriangles_SCell`: **every edge of the subdivision lies in exactly
two triangles**.  Connectedness of the vertex links — the condition which distinguishes a closed
surface from a pinched one — is treated in `RequestProject/SurfaceLink.lean`.
-/

/-! ### Arithmetic of the boundary cycle -/

section FinAux

variable {M : ℕ} [NeZero M]

theorem succ_mod_eq (n m : ℕ) (h : n < m) : (n + 1) % m = if n + 1 = m then 0 else n + 1 := by
  split
  · simp_all
  · next he => exact Nat.mod_eq_of_lt (by omega)

/-- The predecessor of a position of the boundary cycle. -/
def fpred (p : Fin M) : Fin M := ⟨(p.val + (M - 1)) % M, Nat.mod_lt _ (Nat.pos_of_neZero M)⟩

theorem fpred_val (p : Fin M) : (fpred p).val = if p.val = 0 then M - 1 else p.val - 1 := by
  show _ % M = _
  split
  · simp_all
  · next he =>
      rw [(by omega : p.val + _ = M + (p.val - 1)), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem fpred_add_one (p : Fin M) : fpred p + 1 = p := by
  apply Fin.ext
  rw [fin_succ_val, fpred_val]
  split
  · next he => rw [succ_mod_eq _ _ (by omega), if_pos (by omega)]; omega
  · next he => rw [succ_mod_eq _ _ (by omega), if_neg (by omega)]; omega

theorem fin_succ_ne_self (hM : 2 ≤ M) (p : Fin M) : p + 1 ≠ p := by
  aesop

/-- A function that does not change along the boundary cycle is constant. -/
theorem fin_cycle_const {α : Type*} {g : Fin M → α} (h : ∀ p, g (p + 1) = g p) (p : Fin M) :
    g p = g 0 := by
  obtain ⟨n, hn⟩ := p
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (by omega), ← h ⟨n, _⟩]
    exact congrArg g (Fin.ext (by rw [fin_succ_val, Nat.mod_eq_of_lt hn]))

end FinAux

section Regular

variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι}

/-- **The sides of the polygon are glued in pairs**: every edge of the surface comes from
exactly two positions of the boundary. -/
def EdgePairs (ec : Fin M → ι) : Prop :=
  ∀ i : Fin M, ∃ j : Fin M, j ≠ i ∧ ec j = ec i ∧ ∀ k : Fin M, ec k = ec i → k = i ∨ k = j

/-- **No side of the polygon becomes a loop**: the two endpoints of a side stay distinct after
the identification. -/
def NoLoopSide (vc : Fin M → κ) : Prop := ∀ i : Fin M, vc i ≠ vc (i + 1)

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
theorem lt_iff_plt {x y : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc y) ↔ plt vc ec x y := by
  constructor
  · rintro ⟨hle, hnle⟩
    rcases hle with h | h
    · exact absurd (Or.inl h.symm) hnle
    trivial
  · intro h
    refine lt_of_le_of_ne (Or.inr h) ?_
    intro he
    have hxy : x = y := he
    exact plt_irrefl (vc := vc) (ec := ec) x (hxy ▸ h)

/-! ### The faces of a cell -/

/-- The vertices of a boundary edge. -/
theorem lt_bed_iff {i : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (bed (ec i))) ↔ (x = vtx (vc i) ∨ x = vtx (vc (i + 1))) := by
  rw [lt_iff_plt]
  cases x with
  | vtx v =>
      constructor
      · rintro ⟨j, hj, hv⟩
        rcases hc j i hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        all_goals grind
      grind [plt]
  | _ => aesop

/-- The vertices of a collar edge. -/
theorem lt_ced_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (ced p)) ↔ (x = cvx p ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The vertices of the edge `dia p`. -/
theorem lt_dia_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (dia p)) ↔ (x = vtx (vc p) ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> grind [plt]

/-- The vertices of the edge `gdi p`. -/
theorem lt_gdi_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (gdi p)) ↔ (x = vtx (vc p) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The vertices of a radius. -/
theorem lt_rad_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (rad p)) ↔ (x = ctr ∨ x = cvx p) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt]

/-- The faces through a boundary edge: the outer triangles at the positions carrying it. -/
theorem bed_lt_iff {i : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (bed (ec i)) < toS vc ec hc y) ↔ ∃ p : Fin M, ec p = ec i ∧ y = tr1 p := by
  rw [lt_iff_plt]
  cases y <;> grind [plt]

/-- The faces through a collar edge. -/
theorem ced_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (ced p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> grind [plt]

/-- The faces through the edge `dia p`. -/
theorem dia_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (dia p) < toS vc ec hc y) ↔ (y = tr2 p ∨ y = tr1 (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | tr1 s =>
      grind [plt, fpred_add_one]
  | tr2 s => grind [plt]
  | _ => aesop

/-- The faces through the edge `gdi p`. -/
theorem gdi_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (gdi p) < toS vc ec hc y) ↔ (y = tr1 p ∨ y = tr2 p) := by
  rw [lt_iff_plt]
  cases y <;> grind [plt]

/-- The faces through a radius. -/
theorem rad_lt_iff {p : Fin M} {y : Cell κ ι M} :
    (toS vc ec hc (rad p) < toS vc ec hc y) ↔ (y = inn p ∨ y = inn (fpred p)) := by
  rw [lt_iff_plt]
  cases y with
  | inn s =>
      grind [plt, fpred_add_one]
  | _ => aesop

/-- The proper faces of an outer triangle. -/
theorem lt_tr1_iff {p : Fin M} {x : Cell κ ι M} :
    (toS vc ec hc x < toS vc ec hc (tr1 p)) ↔
      (x = bed (ec p) ∨ x = dia (p + 1) ∨ x = gdi p ∨
        x = vtx (vc p) ∨ x = vtx (vc (p + 1)) ∨ x = cvx (p + 1)) := by
  rw [lt_iff_plt]
  cases x <;> simp [plt, eq_comm]

/-- The proper faces of an inner triangle of the collar. -/
theorem lt_tr2_iff {p : Fin M} {x : Cell κ ι M} :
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
  cases x <;> simp [plt]

/-! ### The local closed surface conditions -/

/-! ### The incidence counts -/

theorem fpred_ne_self (hM : 2 ≤ M) (p : Fin M) : fpred p ≠ p := by
  grind [fpred_add_one, fin_succ_ne_self]

theorem exactlyTwo_of_iff {α : Type*} {P : α → Prop} {x y : α} (hne : x ≠ y)
    (h : ∀ z, P z ↔ z = x ∨ z = y) : ExactlyTwo P :=
  ⟨x, y, hne, (h x).2 (.inl rfl), (h y).2 (.inr rfl), fun z => (h z).1⟩

/-- `f` is a triangle with three distinct vertices `x`, `y`, `z` and edges `xy`, `yz`, `xz`. -/
def IsTriangle {P : Type*} [LT P] (rk : P → ℕ) (f : P) : Prop :=
  ∃ x y z e₁ e₂ e₃ : P, (rk x = 0 ∧ rk y = 0 ∧ rk z = 0) ∧ (∀ w, w < e₁ ↔ w = x ∨ w = y) ∧ (∀ w, w < e₂ ↔ w = y ∨ w = z) ∧
    (∀ w, w < e₃ ↔ w = x ∨ w = z) ∧
    (∀ w, w < f ↔ w = e₁ ∨ w = e₂ ∨ w = e₃ ∨ w = x ∨ w = y ∨ w = z) ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

/-- Every vertex of a triangle lies in exactly two edges, and two vertices in a common one. -/
theorem IsTriangle.edges {P : Type*} [LT P] {rk : P → ℕ} (hlt : ∀ {a b}, a < b → rk a < rk b)
    {f v : P} (hf : IsTriangle rk f) (hv : rk v = 0) (hvf : v < f) :
    (ExactlyTwo fun e => v < e ∧ e < f) ∧
      ∀ v', rk v' = 0 → v' < f → v ≠ v' → ∃ e, v < e ∧ v' < e ∧ e < f := by
  obtain ⟨x, y, z, e₁, e₂, e₃, h₀, h₁, h₂, h₃, hf, hxy, hyz, hxz⟩ := hf
  have hr {a b} (h : a < b) : rk b ≠ 0 := by have := hlt h; omega
  have h₁x := hr ((h₁ x).2 (.inl rfl))
  have h₂y := hr ((h₂ y).2 (.inl rfl))
  have h₃x := hr ((h₃ x).2 (.inl rfl))
  have hw w (h : v < w) : rk w ≠ 0 := hr h
  constructor
  · rcases (hf v).1 hvf with rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    · exact exactlyTwo_of_iff (x := e₁) (y := e₃) (by grind [h₁ y, h₃ y]) (by grind)
    · exact exactlyTwo_of_iff (x := e₁) (y := e₂) (by grind [h₁ x, h₂ x]) (by grind)
    · exact exactlyTwo_of_iff (x := e₂) (y := e₃) (by grind [h₂ y, h₃ y]) (by grind)
  · grind

/-- **Every edge of the surface has exactly two endpoints.** -/
theorem two_vertices_SCell (hd : PolygonData vc ec) :
    ∀ e : SCell vc ec hc, Cell.rk e = 1 → ExactlyTwo (fun v : SCell vc ec hc => v < e) := by
  have := hd.three_le
  intro e he
  cases e with
  | bed e' =>
      obtain ⟨i, rfl⟩ := hd.ec_surj e'
      exact exactlyTwo_of_iff (by grind [hd.noLoop i]) fun _ => lt_bed_iff hc
  | ced p => exact exactlyTwo_of_iff (by grind [fin_succ_ne_self]) fun _ => lt_ced_iff hc
  | dia p => exact exactlyTwo_of_iff (by grind) fun _ => lt_dia_iff hc
  | gdi p => exact exactlyTwo_of_iff (by grind) fun _ => lt_gdi_iff hc
  | rad p => exact exactlyTwo_of_iff (by grind) fun _ => lt_rad_iff hc
  | _ => simp_all [Cell.rk]

/-- **Every edge of the surface lies in exactly two triangles.** -/
theorem two_faces_SCell (hd : PolygonData vc ec) :
    ∀ e : SCell vc ec hc, Cell.rk e = 1 → ExactlyTwo (fun f : SCell vc ec hc => e < f) := by
  have := hd.three_le
  intro e he
  cases e with
  | bed e' =>
      obtain ⟨i, rfl⟩ := hd.ec_surj e'
      obtain ⟨j, hj⟩ := hd.pairs i
      exact exactlyTwo_of_iff (x := tr1 i) (y := tr1 j) (by grind)
        fun _ => (bed_lt_iff hc).trans (by grind)
  | ced p => exact exactlyTwo_of_iff (by grind) fun _ => ced_lt_iff hc
  | dia p => exact exactlyTwo_of_iff (by grind) fun _ => dia_lt_iff hc
  | gdi p => exact exactlyTwo_of_iff (by grind) fun _ => gdi_lt_iff hc
  | rad p => exact exactlyTwo_of_iff (by grind [fpred_ne_self]) fun _ => rad_lt_iff hc
  | _ => simp_all [Cell.rk]

theorem isTriangle_SCell (hd : PolygonData vc ec) (f : SCell vc ec hc) (hf : Cell.rk f = 2) :
    IsTriangle (P := SCell vc ec hc) Cell.rk f := by
  have := hd.three_le
  have h1 (p : Fin M) : (cvx p : Cell κ ι M) ≠ cvx (p + 1) := by grind [fin_succ_ne_self]
  cases f with
  | tr1 p => exact ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, fun _ => lt_bed_iff hc, fun _ => lt_dia_iff hc,
      fun _ => lt_gdi_iff hc, fun _ => lt_tr1_iff hc, by grind [hd.noLoop p], nofun, nofun⟩
  | tr2 p => exact ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, fun _ => lt_dia_iff hc, fun _ => lt_ced_iff hc,
      fun _ => lt_gdi_iff hc, fun _ => (lt_tr2_iff hc).trans (by tauto), nofun, h1 p, nofun⟩
  | inn p => exact ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, fun _ => lt_rad_iff hc, fun _ => lt_ced_iff hc,
      fun _ => lt_rad_iff hc, fun _ => (lt_inn_iff hc).trans (by tauto), nofun, h1 p, nofun⟩
  | _ => simp_all [Cell.rk]

/-- Every cell of the surface is a face of a triangle. -/
theorem exists_face_SCell (hd : PolygonData vc ec) :
    ∀ x : SCell vc ec hc, ∃ f : SCell vc ec hc, Cell.rk f = 2 ∧ x ≤ f := by
  intro x
  cases x with
  | vtx v =>
      obtain ⟨i, rfl⟩ := hd.vc_surj v
      exact ⟨tr1 i, rfl, .inr (.inl rfl)⟩
  | bed e =>
      obtain ⟨i, rfl⟩ := hd.ec_surj e
      exact ⟨tr1 i, rfl, .inr rfl⟩
  | cvx p => exact ⟨tr2 p, rfl, .inr (.inl rfl)⟩
  | ced p => exact ⟨tr2 p, rfl, .inr rfl⟩
  | dia p => exact ⟨tr2 p, rfl, .inr rfl⟩
  | gdi p => exact ⟨tr2 p, rfl, .inr rfl⟩
  | ctr => exact ⟨inn 0, rfl, .inr trivial⟩
  | rad p => exact ⟨inn p, rfl, .inr (.inl rfl)⟩
  | _ => exact ⟨_, rfl, le_rfl⟩

/-- Every triangle of the surface has a vertex. -/
theorem exists_vertex_SCell (f : SCell vc ec hc) (hf : Cell.rk f = 2) :
    ∃ v : SCell vc ec hc, Cell.rk v = 0 ∧ v < f := by
  cases f with
  | tr1 p => exact ⟨vtx (vc p), rfl, (lt_iff_plt hc).2 (.inl rfl)⟩
  | tr2 p => exact ⟨cvx p, rfl, (lt_iff_plt hc).2 (.inl rfl)⟩
  | inn p => exact ⟨ctr, rfl, (lt_iff_plt hc).2 trivial⟩
  | _ => simp_all [rk]

/-- **The face poset of a polygon with identified sides satisfies the local conditions of a
two-dimensional closed cell structure**: every edge has exactly two endpoints, every edge lies
in exactly two triangles, and every vertex of a triangle lies in exactly two of its edges. -/
def surfaceRank_SCell (hd : PolygonData vc ec) : SurfaceRank (SCell vc ec hc) where
  rk := Cell.rk
  rk_lt_of_lt := by
    intro x y h
    exact rk_lt_of_plt ((lt_iff_plt hc).1 h)
  rk_le_two := rk_le_two
  two_vertices := two_vertices_SCell hc hd
  two_faces := two_faces_SCell hc hd
  two_edges v f hv hf h := ((isTriangle_SCell hc hd f hf).edges
    (fun h => rk_lt_of_plt ((lt_iff_plt hc).1 h)) hv h).1
  exists_face := exists_face_SCell hc hd
  exists_vertex := exists_vertex_SCell hc

end Regular

open Relation
/-!
# The links of the vertices of the surface are connected

The local conditions verified in `RequestProject/SurfaceRegular.lean` make every vertex link of
the subdivision a disjoint union of cycles.  A polygon with identified sides is a closed surface
exactly when each of these links is a *single* cycle, i.e. when the corners of the polygon lying
over one vertex of the surface are glued to one another in a single cycle.

* `FiniteChains.Davis.CornerAdj` — two positions of the boundary are corners at the same vertex
  of the surface which share a side of the polygon;
* `FiniteChains.Davis.CornersConnected` — the corners over each vertex form a single cycle;
* `FiniteChains.Davis.linkConnected_SCell` — **under this hypothesis every vertex link of the
  subdivision is connected**;
* `FiniteChains.Davis.closedSurfacePoset_SCell` — hence the polygon with identified sides is a
  closed surface, in the combinatorial sense of `FiniteChains.ASC.ClosedSurfacePoset`.

The proof is the expected walk.  Around the centre one goes from one radius to the next through
the triangle of the fan between them; around a collar vertex one goes once around the ten cells
through it; around a vertex of the identified boundary one first walks, inside one corner of the
polygon, from the outgoing side to the incoming side through the two triangles and the two
diagonals of that corner, and then passes to the next corner through the side which glues them.
-/

section Link

variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι}
variable (hc : Compat vc ec)

theorem ctr_lt_iff {y : Cell κ ι M} :
    (toS vc ec hc ctr < toS vc ec hc y) ↔ (∃ p : Fin M, y = rad p ∨ y = inn p) := by
  rw [lt_iff_plt]
  cases y <;> simp [plt]

theorem ctr_lt_rad (r : Fin M) : toS vc ec hc ctr < toS vc ec hc (rad r) :=
  (lt_iff_plt hc).2 trivial

theorem ctr_lt_inn (r : Fin M) : toS vc ec hc ctr < toS vc ec hc (inn r) :=
  (lt_iff_plt hc).2 trivial

/-! ### Links as quotients

Two cells of a link are joined inside the link as soon as they agree in the quotient by adjacency,
where every incidence between cells of the link becomes an equation. -/

theorem reflTransGen_of_quot {α : Type*} {r : α → α → Prop} (hr : Symmetric r) {x y : α}
    (h : Quot.mk r x = Quot.mk r y) : ReflTransGen r x y := by
  have hs : Std.Symm r := ⟨fun _ _ h => hr h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact .single h
  | refl => exact .refl
  | symm _ _ _ ih => exact ReflTransGen.stdSymm.symm _ _ ih
  | trans _ _ _ _ _ h k => exact h.trans k

/-! ### The boundary vertices -/

end Link

/-!
# The dual graph of the surface of the block, and the collapse of Lemma 3.2 (ii)

`RequestProject/SurfaceRegular.lean` and `RequestProject/SurfaceLink.lean` show that the face
poset `SCell vc ec hc` of a polygon with identified sides is a closed surface; its order complex
is the triangulation used by the construction.  `RequestProject/OrderComplexDual.lean` reduces
connectedness of the dual graph of that triangulation to two conditions on the cell poset.  This
file verifies both of them for `SCell vc ec hc`:

* `FiniteChains.Davis.faceEdges_SCell` — every two distinct vertices of a triangle of the surface
  are joined by a side of that triangle;
* `FiniteChains.Davis.facesConnected_SCell` — the triangles `tr1 p`, `tr2 p`, `inn p` of the
  surface are connected through shared edges (`tr1 p — tr2 p — inn p — inn (p+1) — …`).

The consequences are `FiniteChains.Davis.dual_connected_SCell` — the dual graph of the
triangulation is connected — and, with the local conditions already proved, the collapse itself:
`FiniteChains.Davis.exists_spine_collapse_SCell` removes all three-cubes of the truncated cube
complex over the triangulation of the surface, leaving a two-dimensional spine.
-/

section Dual

variable {κ ι : Type} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-- **Two distinct vertices of a triangle of the surface lie on a common side of it.** -/
theorem faceEdges_SCell (hd : PolygonData vc ec) : FaceEdges (surfaceRank_SCell hc hd) :=
  fun v v' f hv hv' hf hvf hv'f hne => ((isTriangle_SCell hc hd f hf).edges
    (surfaceRank_SCell hc hd).rk_lt_of_lt hv hvf).2 v' hv' hv'f hne

/-! ### The collapse -/

variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Lemma 3.2 (ii) for the surface of the block.**  All three-cubes of the truncated cube
complex over the triangulation of the closed surface `SCell vc ec hc` are removed by elementary
collapses, leaving a two-dimensional spine. -/
theorem exists_spine_collapse_SCell (hd : PolygonData vc ec) :
    ∃ l : List (Cube (SCell vc ec hc)),
      Collapse.IsCollapse (spineInc (orderComplex (SCell vc ec hc))) l
        (topCubes (orderComplex (SCell vc ec hc))) :=
  let S := surfaceRank_SCell hc hd
  exists_spine_collapse_of_surface (surfaceRank_SCell hc hd).edgeInTwoTriangles
    (S.dual_connected (faceEdges_SCell hc hd) (by
      let c (x : Cell κ ι M) := Quot.mk (FaceAdj (surfaceRank_SCell hc hd)) (toS vc ec hc x)
      have e {x y z : Cell κ ι M} (hx : Cell.rk x = 1) (hy : plt vc ec x y) (hz : plt vc ec x z) :
          c y = c z := Quot.sound ⟨x, hx, (lt_iff_plt hc).2 hy, (lt_iff_plt hc).2 hz⟩
      have h1 (p : Fin M) : c (tr1 p) = c (tr2 p) := e (x := gdi p) rfl rfl rfl
      have h2 (p : Fin M) : c (tr2 p) = c (inn p) := e (x := ced p) rfl rfl rfl
      have h3 := fin_cycle_const (g := fun p => c (inn p)) fun p =>
        e (x := rad (p + 1)) (y := inn (p + 1)) (z := inn p) rfl (.inl rfl) (.inr rfl)
      have key (f : Cell κ ι M) (hf : Cell.rk f = 2) : c f = c (inn 0) := by
        cases f <;> simp_all [Cell.rk]
      exact fun f f' hf hf' => reflTransGen_of_quot (fun _ _ ⟨e, h, h', h''⟩ => ⟨e, h, h'', h'⟩)
        ((key f hf).trans (key f' hf').symm)))
    (fun v => by obtain ⟨s, hs, hcard, hv⟩ := S.vertexInTriangle v; exact ⟨s, ⟨hs, hcard⟩, hv⟩)
    (isTri_of_flag (ctr_lt_rad hc 0) ((rad_lt_iff hc).2 (.inl rfl)))

end Dual

end FiniteChains.Davis
namespace FiniteChains.Davis
open Comb
def vertexIntersectionCoordinates (i : Fin 7) : Cube (Fin 3) :=
  ![![CubeCoord.free, .neg, .neg], ![CubeCoord.free, .neg, .free],
    ![CubeCoord.free, .neg, .pos], ![CubeCoord.free, .pos, .neg],
    ![CubeCoord.free, .free, .neg], ![CubeCoord.free, .pos, .free],
    ![CubeCoord.free, .free, .pos]] i

def vertexIntersectionCell (i : Fin 7) : VertexPuncturedCube :=
  ⟨vertexIntersectionCoordinates i, by fin_cases i <;> decide⟩

theorem vertexIntersectionCell_mem (i : Fin 7) :
    vertexPunctureLeft (vertexIntersectionCell i) ∧
      vertexPunctureRight (vertexIntersectionCell i) := by
  unfold vertexPunctureLeft vertexPunctureRight
  fin_cases i <;> decide

theorem vertexIntersection_classify (c : VertexPuncturedCube)
    (hc : vertexPunctureLeft c ∧ vertexPunctureRight c) :
    ∃ i : Fin 7, c = vertexIntersectionCell i := by
  obtain ⟨h0, hne⟩ := (vertexPuncture_intersection_iff c).mp hc
  have hv : c.1 = ![CubeCoord.free, c.1 1, c.1 2] := by
    funext v
    fin_cases v
    all_goals simp_all
  cases h1 : c.1 1 <;> cases h2 : c.1 2 <;> rw [h1, h2] at hv
  case free.free =>
    exact False.elim (c.2.1 (hv.trans (by decide)))
  case free.pos => exact ⟨6, Subtype.ext hv⟩
  case free.neg => exact ⟨4, Subtype.ext hv⟩
  case pos.free => exact ⟨5, Subtype.ext hv⟩
  case pos.pos => exact False.elim (hne (hv.trans (by decide)))
  case pos.neg => exact ⟨3, Subtype.ext hv⟩
  case neg.free => exact ⟨1, Subtype.ext hv⟩
  case neg.pos => exact ⟨2, Subtype.ext hv⟩
  case neg.neg => exact ⟨0, Subtype.ext hv⟩

def vertexIntersectionAdjacent (i j : Fin 7) : Prop :=
  CoordinateFace (vertexIntersectionCoordinates i) (vertexIntersectionCoordinates j) ∨
    CoordinateFace (vertexIntersectionCoordinates j) (vertexIntersectionCoordinates i)

instance (i j : Fin 7) : Decidable (vertexIntersectionAdjacent i j) := by
  unfold vertexIntersectionAdjacent CoordinateFace
  infer_instance

/-- A finite, kernel-checked reachability certificate for the seven actual intersection cells. -/
theorem vertexIntersection_links : ∀ i : Fin 7, ∃ j k : Fin 7,
    vertexIntersectionAdjacent i j ∧ vertexIntersectionAdjacent j k ∧
      vertexIntersectionAdjacent k 0 := by decide

theorem vertexPuncturedCube_connected : IsConnected (orderCx VertexPuncturedCube) :=
  isConnected_of_connectedIn (D := fun _ c => vertexPunctureLeft c ∨ vertexPunctureRight c)
    (fun c => .of_forall fun _ => vertexPuncture_cover c) fun _ =>
      (connectedIn_of_isConnected vertexPunctureLeft_connected).union
        (connectedIn_of_isConnected vertexPunctureRight_connected)
        (vertexIntersectionCell_mem 0).1 (vertexIntersectionCell_mem 0).2

theorem vertexPuncturedCube_simplyConnected : SimplyConnected (orderCx VertexPuncturedCube) :=
  simplyConnected_of_simplyConnectedIn (D := fun _ _ => True)
    (fun _ => .of_forall fun _ => trivial) fun _ =>
      .union (fun c d h _ _ => vertexPuncture_unmixed c d h)
        (simplyConnectedIn_of_simplyConnected vertexPunctureLeft_connected
          vertexPunctureLeft_simplyConnected)
        (simplyConnectedIn_of_simplyConnected vertexPunctureRight_connected
          vertexPunctureRight_simplyConnected) (fun _ _ => trivial) (fun _ _ => trivial)
        (by
          intro S hS a b ha hb
          have key i j (h : vertexIntersectionAdjacent i j) :
              S (vertexIntersectionCell i) ↔ S (vertexIntersectionCell j) :=
            h.elim (hS _ _ (vertexIntersectionCell_mem i) (vertexIntersectionCell_mem j))
              fun h => (hS _ _ (vertexIntersectionCell_mem j) (vertexIntersectionCell_mem i) h).symm
          have reach c (hc : vertexPunctureLeft c ∧ vertexPunctureRight c) :
              S c ↔ S (vertexIntersectionCell 0) := by
            obtain ⟨i, rfl⟩ := vertexIntersection_classify c hc
            obtain ⟨j, k, h1, h2, h3⟩ := vertexIntersection_links i
            exact (key _ _ h1).trans ((key _ _ h2).trans (key _ _ h3))
          exact ((reach a ha).trans (reach b hb).symm).1)

end FiniteChains.Davis
namespace FiniteChains.Davis
open FreeAbelianGroup
/-! Explicit oriented chains of the polygon's triangulation, before identifying its sides. -/

def flagEdge {P : Type} (a b e : P) : Nerve.Ch P := of [a, e] - of [b, e]

def triangleFlagChain {P : Type} (a b c ab bc ca t : P) : Nerve.Ch P :=
  (of [a, ab, t] - of [b, ab, t]) +
  (of [b, bc, t] - of [c, bc, t]) +
  (of [c, ca, t] - of [a, ca, t])

theorem bdry_triangleFlagChain {P : Type} (a b c ab bc ca t : P) :
    Nerve.bdry (triangleFlagChain a b c ab bc ca t) =
      flagEdge a b ab + flagEdge b c bc + flagEdge c a ca := by
  simp only [triangleFlagChain, map_add, map_sub, Nerve.bdry_of,
    Nerve.bdryOn_cons]
  abel

end FiniteChains.Davis
section
/-! Cocycles on the polygon with identified boundary. The interior is contracted by
`x ≥ low x ≤ high (low x) ≥ ctr`, so a cocycle is trivial there, and its values at the boundary
are controlled by one transport `rim p` for each position. -/

namespace FiniteChains.Davis
namespace Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M]

def low : Cell κ ι M → Cell κ ι M
  | dia p => cvx p
  | gdi p | tr1 p => cvx (p + 1)
  | tr2 p => ced p
  | x => x

def high : Cell κ ι M → Cell κ ι M
  | cvx p => rad p
  | ced p => inn p
  | x => x

def Interior : Cell κ ι M → Prop
  | vtx _ | bed _ => False
  | _ => True

end Cell

open Comb Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι} {hc : Compat vc ec}
  {G Ω : Type*} [Group G] [MulAction G Ω] (c : OrdCocycle (SCell vc ec hc) G)

/-- The flat section over the interior which is trivial at the centre. -/
def inner (x : SCell vc ec hc) : G :=
  (c.val (low x) x)⁻¹ * c.val (low x) (high (low x)) * (c.val ctr (high (low x)))⁻¹

theorem low_spec {x : SCell vc ec hc} (hx : Interior x) : sle vc ec hc (low x) x ∧
    sle vc ec hc (low x) (high (low x)) ∧ sle vc ec hc ctr (high (low x)) := by
  cases x <;> simp [low, high, sle, plt] <;> exact hx

theorem low_mono {x y : SCell vc ec hc} (h : x ≤ y) (hx : Interior x) : Interior y ∧
    sle vc ec hc (low x) (low y) ∧ sle vc ec hc (high (low x)) (high (low y)) := by
  obtain rfl | h := h
  · simp [sle, hx]
  cases x <;> cases y <;> first | exact h.elim | exact hx.elim | skip
  all_goals simp only [plt] at h
  all_goals simp [Interior, low, high, sle, plt, h]
  all_goals grind

theorem inner_flat {x y : SCell vc ec hc} (h : x ≤ y) (hx : Interior x) :
    c.val x y * inner c y = inner c x := by
  obtain ⟨hy, i, j⟩ := low_mono h hx
  obtain ⟨a, b, d⟩ := low_spec hx
  obtain ⟨a', b', d'⟩ := low_spec hy
  have aux {X Y F V P Q R Z W : G} (h1 : X * Y = F * V) (h2 : P * Q = F * R) (h3 : Z * Q = W) :
      Y * (V⁻¹ * R * W⁻¹) = X⁻¹ * P * Z⁻¹ := by
    rw [eq_inv_mul_of_mul_eq h1, eq_inv_mul_of_mul_eq h2.symm, ← h3]
    group
  exact aux ((c.comp a h).trans (c.comp i a').symm) ((c.comp b j).trans (c.comp i b').symm)
    (c.comp d j)

/-- The transport from the boundary vertex at `p` to the centre. -/
def rim (p : Fin M) : G := c.val (vtx (vc p)) (dia p) * inner c (dia p)

theorem inner_step {x y z : SCell vc ec hc} (h : x ≤ y) (h' : y ≤ z) (hy : Interior y) :
    c.val x y * inner c y = c.val x z * inner c z := by
  rw [← inner_flat c h' hy, ← mul_assoc, c.comp h h']

theorem rim_spec (p : Fin M) : c.val (vtx (vc p)) (tr2 p) * inner c (tr2 p) = rim c p ∧
    c.val (vtx (vc p)) (gdi p) * inner c (gdi p) = rim c p ∧
    c.val (vtx (vc p)) (tr1 p) * inner c (tr1 p) = rim c p ∧
    c.val (vtx (vc (p + 1))) (tr1 p) * inner c (tr1 p) = rim c (p + 1) := by
  have h1 := inner_step c (x := vtx (vc p)) (y := dia p) (z := tr2 p) (.inr rfl) (.inr rfl) trivial
  have h2 := inner_step c (x := vtx (vc p)) (y := gdi p) (z := tr2 p) (.inr rfl) (.inr rfl) trivial
  have h3 := inner_step c (x := vtx (vc p)) (y := gdi p) (z := tr1 p) (.inr rfl) (.inr rfl) trivial
  have h4 := inner_step c (x := vtx (vc (p + 1))) (y := dia (p + 1)) (z := tr1 p) (.inr rfl)
    (.inr rfl) trivial
  exact ⟨h1.symm, h2.trans h1.symm, h3.symm.trans (h2.trans h1.symm), h4.symm⟩

theorem rim_edge (p : Fin M) :
    c.val (cV hc p) (cE hc p) * (c.val (cE hc p) (tr1 p) * inner c (tr1 p)) = rim c p ∧
    c.val (cV hc (p + 1)) (cE hc p) * (c.val (cE hc p) (tr1 p) * inner c (tr1 p)) =
      rim c (p + 1) := by
  have h : cE hc p ≤ (tr1 p : Cell κ ι M) := .inr rfl
  rw [← mul_assoc, ← mul_assoc, c.comp (cV_le_cE hc p) h, c.comp (cV1_le_cE hc p) h]
  exact (rim_spec c p).2.2

/-- The position `n` of the boundary, read cyclically. -/
def cyc (M : ℕ) [NeZero M] (n : ℕ) : Fin M := ⟨n % M, Nat.mod_lt _ (NeZero.pos M)⟩

theorem cyc_succ (n : ℕ) : cyc M (n + 1) = cyc M n + 1 := by
  apply Fin.ext
  show _ % M = _ % M
  simp

/-- Flat boundary data extend over the polygon for an arbitrary group action. -/
theorem exists_flat_section (rv : κ → Ω) (re : ι → Ω) (hb : ∀ p : Fin M,
    c.val (cV hc p) (cE hc p) • re (ec p) = rv (vc p) ∧
    c.val (cV hc (p + 1)) (cE hc p) • re (ec p) = rv (vc (p + 1))) :
    ∃ s : SCell vc ec hc → Ω, c.IsFlatSection s ∧ (∀ v, s (vtx v) = rv v) ∧
      ∀ e, s (bed e) = re e := by
  let z := (rim c (cyc M 0))⁻¹ • rv (vc (cyc M 0))
  have hE p (h : rim c p • z = rv (vc p)) :
      (c.val (cE hc p) (tr1 p) * inner c (tr1 p)) • z = re (ec p) := by
    rw [← (hb p).1, ← (rim_edge c p).1, mul_smul] at h
    exact smul_left_cancel _ h
  have h0 n : rim c (cyc M n) • z = rv (vc (cyc M n)) := by
    induction n with
    | zero => exact smul_inv_smul _ _
    | succ n ih => rw [cyc_succ, ← (rim_edge c _).2, mul_smul, hE _ ih, (hb _).2]
  have hz p : rim c p • z = rv (vc p) := by
    simpa [cyc, Nat.mod_eq_of_lt p.isLt] using h0 p
  refine ⟨fun | vtx v => rv v | bed e => re e | x => inner c x • z, fun {a b} h => ?_,
    fun _ => rfl, fun _ => rfl⟩
  obtain rfl | h' := id h
  · simp
  have hr p := rim_spec c p
  have hs {p} {x : SCell vc ec hc} (h : c.val (vtx (vc p)) x * inner c x = rim c p) :
      c.val (vtx (vc p)) x • inner c x • z = rv (vc p) := by rw [smul_smul, h, hz]
  cases a <;> cases b <;> first | exact h'.elim | exact (mul_smul _ _ _).symm.trans (congrArg (· • z) (inner_flat c h trivial)) | skip
  all_goals simp only [plt] at h'
  case vtx.bed => obtain ⟨p, rfl, rfl | rfl⟩ := h'; exacts [(hb p).1, (hb p).2]
  case bed.tr1 => subst h'; exact (smul_smul _ _ _).trans (hE _ (hz _))
  case vtx.tr1 => obtain rfl | rfl := h'; exacts [hs (hr _).2.2.1, hs (hr _).2.2.2]
  all_goals subst h'
  exacts [hs rfl, hs (hr _).2.1, hs (hr _).1]

end FiniteChains.Davis

end
namespace FiniteChains.Davis
open RACG Mirror Comb Cell
/-!
# The polygon is filled: the boundary loop of the surface bounds

The boundary of the polygon of `RequestProject/SurfacePoset.lean` is a loop of the barycentric
subdivision of the triangulation, based at the vertex of the position `0`.  This file proves
that this loop is **null-homotopic**, by filling the polygon one triangle at a time:

* `htpy_bdEdge` — crossing the boundary edge at `p` is homotopic to going through the collar
  vertex at `p+1`; the homotopy is the outer triangle `tr1 p`;
* `htpy_gg` — the diagonal is homotopic to the path through the collar; the homotopy is the
  inner triangle of the collar `tr2 p`;
* `htpy_alph` — the ray to the collar vertex at `p` followed by the collar edge is homotopic to
  the ray to the collar vertex at `p+1`; the homotopy is the triangle `inn p` of the fan;
* `htpy_ray_step` — consequently the ray to the boundary vertex at `p` followed by the boundary
  edge at `p` is homotopic to the ray to the boundary vertex at `p+1`;
* `htpy_bdPath` and `htpy_bdLoop_nil` — hence the whole boundary loop is null-homotopic.

Each of the three elementary homotopies is an instance of one and the same fact: a loop which
stays inside the closed star of a single cell bounds (`FiniteChains.Davis.htpy_nil_of_star`).
-/

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

theorem read_bdEdge {G : Type*} [Group G] (c : OrdCocycle (NeSpx (cmpRel (SCell vc ec hc))) G)
    (p : Fin M) : c.readPath (bdEdge hc p) = (barycentricCocycle c).val (cV hc p) (cE hc p) *
      ((barycentricCocycle c).val (cV hc (p + 1)) (cE hc p))⁻¹ := by
  rw [bdEdge, c.readPath_append, ← revPath_edgeHop, c.readPath_revPath,
    barycentricCocycle_val c _, barycentricCocycle_val c _]

/-- **The boundary path**: the first `n` edges of the boundary of the polygon. -/
def bdPath : ℕ → List ((sdCx hc).E × Bool)
  | 0 => []
  | n + 1 => bdPath n ++ bdEdge hc (cyc M n)

theorem isPath_bdPath (n : ℕ) :
    IsPath (sdCx hc).src (sdCx hc).tgt (bdPath hc n)
      (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := ih.append (isPath_bdEdge hc _)
      rw [← cyc_succ] at h
      exact h

/-- **The boundary of the polygon bounds**: every cocycle reads the quotient of two transports
to the centre along a boundary path. -/
theorem htpy_bdLoop_nil :
    Htpy (sdCx hc) (spx1 (cV hc (cyc M 0))) (spx1 (cV hc (cyc M 0))) (bdPath hc M) [] := by
  have h0 : cyc M M = cyc M 0 := by simp [cyc]
  have h1 := isPath_bdPath hc M
  rw [h0] at h1
  refine htpy_of_cocycles h1 rfl fun _ _ c => ?_
  have h n : c.readPath (bdPath hc n) =
      rim (barycentricCocycle c) (cyc M 0) * (rim (barycentricCocycle c) (cyc M n))⁻¹ := by
    induction n with
    | zero => simp [bdPath]
    | succ n ih =>
      rw [bdPath, c.readPath_append, ih, read_bdEdge, cyc_succ, ← (rim_edge _ (cyc M n)).1,
        ← (rim_edge _ (cyc M n)).2]
      group
  rw [h, h0]
  simp

/-!
# Reversed sides of the polygon, and the classes of its boundary loops

The boundary of the polygon of `RequestProject/SurfacePoset.lean` is cut into the two-edge
crossings `bdEdge`.  This file collects the two elementary facts about them which are needed to
recognise the boundary word of a closed surface inside the fundamental group of the
subdivision:

* `FiniteChains.Davis.bdEdge_rev` — if two positions of the polygon carry the same edge of the
  surface with opposite orientations, then the crossing at one of them is the reverse of the
  crossing at the other; this is what "the sides are glued in pairs with reversed orientation"
  means at the level of paths;
* `FiniteChains.Davis.pPath`, `FiniteChains.Davis.bdPath_add_two` — the boundary path cut into
  blocks of two positions, i.e. into whole sides of the polygon.

It also records the elementary computation rules for the classes of loops in the fundamental
group (`FiniteChains.Davis.pi1_mk_append`, `pi1_mk_rev`, `pi1_mk_eq_one`) and the fact that a
product of commutators only depends on the values of its function on the pairs which occur
(`FiniteChains.Davis.commWord_congr_on`).
-/

/-! ### Classes of loops -/

section Pi1Calc

variable {X : Complex2.{u}} {a : X.V}

theorem pi1_mk_append {p q : List (X.E × Bool)} (hp : IsPath X.src X.tgt p a a)
    (hq : IsPath X.src X.tgt q a a) (hpq : IsPath X.src X.tgt (p ++ q) a a) :
    Pi1.mk (⟨p ++ q, hpq⟩ : Loop X a) = Pi1.mk ⟨p, hp⟩ * Pi1.mk ⟨q, hq⟩ := rfl

theorem pi1_mk_congr {p p' : List (X.E × Bool)} (hp : IsPath X.src X.tgt p a a)
    (hp' : IsPath X.src X.tgt p' a a) (e : p = p') :
    Pi1.mk (⟨p, hp⟩ : Loop X a) = Pi1.mk ⟨p', hp'⟩ := by
  subst e; rfl

end Pi1Calc

/-- A product of commutators only depends on the values of its function at the elements of the
pairs which occur in the list. -/
theorem commWord_congr_on {ι : Type*} {G : Type*} [Group G] {f g : ι → G}
    {ps : List (ι × ι)} (h : ∀ p ∈ ps, f p.1 = g p.1 ∧ f p.2 = g p.2) :
    commWord f ps = commWord g ps := by
  induction ps <;> simp_all [commWord]

/-! ### Congruences for the crossings -/

section Congr

variable {P : Type u} [PartialOrder P] [DecidableEq P]

end Congr

section Rev

variable {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

/-- **A side glued to another one with reversed orientation gives the reversed crossing.** -/
theorem bdEdge_rev {p p' : Fin M} (he : ec p' = ec p) (hv : vc p' = vc (p + 1))
    (hv' : vc (p' + 1) = vc p) : bdEdge hc p' = revPath (bdEdge hc p) := by
  have hE : cE hc p' = cE hc p := congrArg (fun k => toS vc ec hc _) he
  have hV : cV hc p' = cV hc _ := congrArg (fun k => toS vc ec hc _) hv
  have hV' : cV hc _ = cV hc p := congrArg (fun k => toS vc ec hc _) hv'
  rw [bdEdge, bdEdge, revPath_append, revPath_edgeHop, revPath_edgeHopRev]
  all_goals grind

/-! ### The boundary path cut into sides -/

/-- The crossing of the two positions `m` and `m+1`, i.e. of a whole side of the polygon. -/
def pPath (m : ℕ) : List ((sdCx hc).E × Bool) :=
  bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1))

theorem pPath_eq (m : ℕ) :
    pPath hc m = bdEdge hc (cyc M m) ++ bdEdge hc (cyc M (m + 1)) := rfl

theorem bdPath_add_two (m : ℕ) : bdPath hc (m + 2) = bdPath hc m ++ pPath hc m := by
  simp [bdPath, pPath]

end Rev

open PresModel
section
/-!
# The boundary of the polygon reads the word

The marking of `RequestProject/SurfaceLabel.lean` sends the boundary of the polygon onto the
subdivided rose of the model of the presentation complex.  This file computes what is read:
crossing the two boundary edges of the letter `k` of the word `w j₀` gives, up to two
backtrackings which cancel, exactly the loop `letterLoop w (w j₀)[k]` of that letter.

* `FiniteChains.Davis.att_V`, `att_E`, `att_VE`, `att_V1E` — the values of the attaching map on
  the chains of the boundary;
* `FiniteChains.Davis.mapPath_letter_eq` — the image of the two boundary edges of a letter,
  computed as an explicit list of eight edges of the model;
* `FiniteChains.Davis.htpy_mapPath_letter` — after cancelling the two backtrackings, that image
  is the loop of the letter.
-/

section Reading

variable {α J : Type u} {w : J → List (α × Bool)} {j₀ : J}
  {κ ι : Type u} {M : ℕ} [NeZero M] [DecidableEq κ] [DecidableEq ι]
  {vc : Fin M → κ} {ec : Fin M → ι}
  {vlab : κ → Rose α} {elb : ι → Rose α}
  (hM : M = 2 * (w j₀).length)
  (hvlab : ∀ p : Fin M, vlab (vc p) = vertLab (w j₀) p.val)
  (helb : ∀ p : Fin M, elb (ec p) = edgeLab (w j₀) p.val)
  (hc : Compat vc ec)

include hM hvlab helb

/-! ### The values of the attaching map on the boundary -/

theorem att_V (p : Fin M) :
    surfAtt hM hvlab helb hc (spx1 (cV hc p)) = iRose w (vertLab (w j₀) p.val) := by
  rw [surfAtt, nerveAtt_spx1]
  show iRose w _ = _
  grind

/-! ### The image of one boundary edge -/

/-- The image of the two-edge crossing of the boundary edge at `p`. -/
theorem mapPath_bdEdge (p : Fin M)
    (h1 : iRose w (vertLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h0 : iRose w (edgeLab (w j₀) p.val) ≤ iRose w (edgeLab (w j₀) p.val))
    (h2 : iRose w (vertLab (w j₀) (p + 1).val) ≤ iRose w (edgeLab (w j₀) p.val)) :
    mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc p)
      = [ordPos h1, ordNeg h0, ordPos h0, ordNeg h2] := by
  have e2 := (by
    rw [surfAtt, nerveAtt_spx2]
    show iRose w _ = _
    grind : surfAtt hM hvlab helb hc (spx2 (cV_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val))
  have e3 := (by
    rw [surfAtt, nerveAtt_spx1]
    show iRose w _ = _
    grind : surfAtt hM hvlab helb hc (spx1 (cE hc p)) = iRose w (edgeLab (w j₀) p.val))
  have e5 := (by
    rw [surfAtt, nerveAtt_spx2]
    show iRose w _ = _
    grind : surfAtt hM hvlab helb hc (spx2 (cV1_le_cE hc p)) = iRose w (edgeLab (w j₀) p.val))
  exact congrArg₂ List.cons (ordPos_congr (att_V hM hvlab helb hc p) e2
    _ h1) (congrArg₂ List.cons (ordNeg_congr e3 e2
    _ h0) (congrArg₂ List.cons (ordPos_congr e3 e5
    _ h0)
    (congrArg₂ List.cons (ordNeg_congr (att_V hM hvlab helb hc (p + 1)) e5
    ((surfAtt hM hvlab helb hc).monotone (spx1_le_spx2_left _)) h2) rfl)))

/-- The two backtrackings in the image of a boundary edge cancel. -/
theorem htpy_mapPath_bdEdge (p : Fin M) (rv rv' re : Rose α)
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
  rw [mapPath_bdEdge hM hvlab helb hc p h1 _ h2]
  have hh := (htpy_ordNeg_ordPos (le_refl _)).congr_append  
    (isPath_ordPos h1) (isPath_ordNeg h2)
  trivial

/-! ### The letter read along the boundary -/

/-- **The boundary of the polygon reads the word**: crossing the two boundary edges of the
letter `k` gives the loop of that letter in the model of the presentation complex. -/
theorem htpy_mapPath_letter (k : ℕ) (hk : k < (w j₀).length) :
    Htpy (orderCx (PresPos w)) (ptBase w) (ptBase w)
      (mapPath (orderCxMap (surfAtt hM hvlab helb hc) (surfAtt hM hvlab helb hc).monotone)
        (bdEdge hc (cyc M (2 * k)) ++ bdEdge hc (cyc M (2 * k + 1))))
      (letterLoop w ((w j₀)[k]'hk)) := by
  classical
  set q : α × Bool := (w j₀)[k]'hk with hqdef
  have hv0 : (cyc M _).val = 2 * k := Nat.mod_eq_of_lt (by omega)
  have hv1 : (cyc M _).val = _ := Nat.mod_eq_of_lt (by omega : 2 * k + 1 < M)
  have hsucc : _ = cyc M _ := (cyc_succ (2 * k)).symm
  have hq1 : (w j₀)[(2 * k + 1) / 2]? = some q := by
    grind
  have hvert0 : vertLab (w j₀) (cyc M (2 * k)).val = Rose.base := by
    simp_all
  have hvert1 : vertLab (w j₀) (cyc M (2 * k) + 1).val = Rose.mid q.1 := by
    simp_all [vertLab]
  have hvert2 : vertLab (w j₀) (cyc M (2 * k + 1) + 1).val = Rose.base := by
    have hval : (cyc M (2 * k + 1) + 1).val = (2 * k + 2) % M := by
      grind
    all_goals aesop
  have e1 : (surfAtt hM hvlab helb hc) (spx1 (cV hc (cyc M (2 * k) + 1)))
      = iRose w (Rose.mid q.1) := by grind [att_V]
  have hcomb := Htpy.append_congr (by
    rw [← (by
    grind [att_V] : (surfAtt hM hvlab helb hc) (spx1 (cV hc (cyc M (2 * k)))) = iRose w Rose.base), ← e1]
    exact isPath_mapPath
      _
      (isPath_bdEdge hc _)) (by
    rw [← (by grind : (surfAtt hM hvlab helb hc) (spx1 (cV hc (cyc M (2 * k + 1))))
      = iRose w (Rose.mid q.1)), ← (by grind [att_V] : (surfAtt hM hvlab helb hc) (spx1 (cV hc (cyc M (2 * k + 1) + 1)))
      = iRose w Rose.base)]
    exact isPath_mapPath
      _
      (isPath_bdEdge hc _)) (htpy_mapPath_bdEdge hM hvlab helb hc _ Rose.base _
    _ hvert0 hvert1 (by
    simp_all [edgeLab] : edgeLab (w j₀) (cyc M (2 * k)).val = Rose.edg q.1 (!q.2))
    ((iRose_monotone w) (Rose.base_le_edg q.1 _))
    ((iRose_monotone w) (Rose.mid_le_edg q.1 _))) (htpy_mapPath_bdEdge hM hvlab helb hc _ _ Rose.base
    _ (by
    grind) hvert2 (by
    simp_all [edgeLab])
    ((iRose_monotone w) (Rose.mid_le_edg q.1 q.2))
    ((iRose_monotone w) (Rose.base_le_edg q.1 q.2)))
  rw [(by
    obtain ⟨i, b⟩ := q
    cases b <;> rfl : letterLoop w q =
      [ordPos ((iRose_monotone w) (Rose.base_le_edg q.1 (!q.2))),
       ordNeg ((iRose_monotone w) (Rose.mid_le_edg q.1 (!q.2))),
       ordPos ((iRose_monotone w) (Rose.mid_le_edg q.1 q.2)),
       ordNeg ((iRose_monotone w) (Rose.base_le_edg q.1 q.2))])]
  aesop

end Reading

end
/-!
# The marked polygon of the closed surface of genus `q`

This file writes down the standard marked polygon of the closed orientable surface of genus `q`
and checks that it is an instance of the data of `RequestProject/SurfacePoset.lean`:

* `FiniteChains.Davis.surfWord a b q` — the surface word
  `∏_{h<q} a_h b_h a_h⁻¹ b_h⁻¹` of the `4q`-gon, and `FiniteChains.Davis.mk_surfWord`, which
  identifies it in the free group with the product of the commutators;
* `FiniteChains.Davis.gvc`, `FiniteChains.Davis.gec` — the identification of the sides of the
  polygon: all `4q` corners become one vertex, the sides are glued in pairs with reversed
  orientation;
* `FiniteChains.Davis.gvlab`, `FiniteChains.Davis.gelb` — the labels, and
  `FiniteChains.Davis.genus_hvlab`, `FiniteChains.Davis.genus_helb`, which say that the boundary
  of the polygon reads the surface word;
* `FiniteChains.Davis.genus_compat` — the identification is consistent with the identification
  of the endpoints of the sides, so the face poset of the surface is a partial order.
-/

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

@[simp] theorem surfWord_length (n : ℕ) : (surfWord a b n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [surfWord]
                 omega

theorem surfWord_getElem? (n k : ℕ) (hk : k < 4 * n) :
    (surfWord a b n)[k]? = some (sLet a b k) := by
  induction n <;> grind [surfWord, surfWord_length, sLet]

/-! ### The surface word as a product of commutators -/

/-- The two distinguished generators of the block of the genus `h`. -/
def genLw : ℕ × Bool → List (α × Bool) := fun x => if x.2 then [(b x.1, true)] else [(a x.1, true)]

/-- The list of pairs of distinguished generators of the surface block. -/
def genPairs (n : ℕ) : List ((ℕ × Bool) × (ℕ × Bool)) :=
  (List.range n).map (fun h => ((h, false), (h, true)))

theorem commWord_append {ι G : Type} [Group G] (f : ι → G) (l l' : List (ι × ι)) :
    commWord f (l ++ l') = commWord f l * commWord f l' := by
  simp [commWord]

/-- **The surface word is the product of the commutators of the distinguished generators.** -/
theorem mk_surfWord (n : ℕ) :
    FreeGroup.mk (surfWord a b n)
      = commWord (fun x => FreeGroup.mk (genLw a b x)) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrange : List.range (n + 1) = List.range n ++ [n] := by
        ext
        grind
      show FreeGroup.mk (surfWord a b n ++
        _) = _
      rw [← FreeGroup.mul_mk, (by
        simp_all [genPairs] : genPairs _ = genPairs n ++ [((n, false), (n, true))]), commWord_append]
      congr 1

end GenusWord

/-! ### The identification of the boundary of the polygon -/

section GenusData

variable {α : Type} (a b : ℕ → α) (q : ℕ) [NeZero q]

instance neZero_eight_mul : NeZero (8 * q) := ⟨by aesop⟩

/-- The vertices of the surface: the single corner, and the midpoint of each side. -/
abbrev KVtx : Type := Option (Fin q × Bool)

/-- The edges of the surface: for every pair of identified sides, its two halves. -/
abbrev IEdg : Type := Fin q × Bool × Bool

omit [NeZero q] in
theorem genus_hlt (p : Fin (8 * q)) : p.val / 2 / 4 < q := by
  omega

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

omit [NeZero q] in
theorem genus_hM : 8 * q = 2 * (surfWord a b q).length := by
  grind [surfWord_length]

omit [NeZero q] in
/-- **The boundary of the polygon reads the surface word, on the vertices.** -/
theorem genus_hvlab (p : Fin (8 * q)) :
    gvlab a b q (gvc q p) = vertLab (surfWord a b q) p.val := by
  all_goals grind [gvc, sLet, surfWord_getElem?, gvlab, vertLab]

omit [NeZero q] in
/-- **The boundary of the polygon reads the surface word, on the edges.** -/
theorem genus_helb (p : Fin (8 * q)) :
    gelb a b q (gec q p) = edgeLab (surfWord a b q) p.val := by
  set k := p.val with hk
  rw [edgeLab_eq (surfWord_getElem? a b q _ (by omega))]
  show Rose.edg (if decide (k / 2 % 4 % 2 = 1) then b (k / 2 / 4) else a (k / 2 / 4))
      (xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4)))
    = _
  rcases (by omega : k / 2 % 4 = 0 ∨ k / 2 % 4 = 1 ∨ k / 2 % 4 = 2 ∨ k / 2 % 4 = 3) with h | h | h | h <;> rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h2 | h2 <;>
    simp [sLet, h, h2]

end GenusData

end FiniteChains.Davis
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel Cell
/-!
# The boundary of the polygon of genus `q`: the surface relator is filled

The polygon of `RequestProject/GenusData.lean` is the `4q`-gon whose sides are glued in pairs
according to the surface word `∏_{h<q} a_h b_h a_h⁻¹ b_h⁻¹`.  Its boundary loop is
null-homotopic in the subdivision of the triangulation of the closed surface of genus `q`
(`FiniteChains.Davis.htpy_bdLoop_nil`).  This file cuts that loop into the `4q` sides, checks
that the two sides of a pair are inverse to one another as edge paths, and concludes:

* `FiniteChains.Davis.gSig` — the loop of the distinguished generator `(h, i)` of the block:
  the side number `4h + i` of the polygon, a loop at the base vertex `FiniteChains.Davis.gBase`;
* `FiniteChains.Davis.genus_hfilling` — **the product of the commutators of the classes of these
  loops is trivial** in the fundamental group of the surface.

This is the hypothesis `hfilling` of `FiniteChains.Davis.injective_substHomF_of_surfaceW`,
obtained here from the actual filling of the genuine closed surface.
-/

variable (q : ℕ) [NeZero q]

/-- The face poset of the closed surface of genus `q`. -/
abbrev gc : Compat (gvc q) (gec q) := by
  intro i j hij
  have h1 : i.val / 2 / 4 = j.val / 2 / 4 := congrArg Fin.val (congrArg Prod.fst hij)
  have h2 : decide (i.val / 2 % 4 % 2 = 1) = decide _ :=
    congrArg (fun x => x.2.1) hij
  have h3 : xor _ _
      = xor _ _ :=
    congrArg (fun x => x.2.2) hij
  have hsucci  := fin_succ_val i
  have hsuccj  := fin_succ_val j
  by_cases hsame : i.val / 2 % 4 = j.val / 2 % 4
  · -- the same side of the polygon: the same position
    have hpar : i.val % 2 = j.val % 2 := by
      grind
    have hij' : i.val = j.val := by omega
    grind
  · -- the two paired sides: the positions are mirrored
    have hpar : i.val % 2 ≠ j.val % 2 := by
      grind
    refine Or.inr ⟨?_, ?_⟩
    · -- `vc i = vc (j+1)`
      rcases Nat.lt_or_ge (i.val % 2) 1 with hI | hI
      · -- `i` is a corner, `j` is a midpoint, so `j+1` is a corner
        have hJ1 : (j + 1).val % 2 = 0 := by
          rw [hsuccj]
          rcases Nat.lt_or_ge _ (8 * q) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have : j.val + 1 = 8 * q := by omega
            simp_all
        simp_all [gvc]
      · -- `i` is a midpoint, `j` is a corner, so `j+1` is a midpoint of the same pair
        have hJ1v : (j + 1).val = j.val + 1 := by rw [hsuccj, Nat.mod_eq_of_lt (by omega)]
        grind [gvc]
    · -- `vc (i+1) = vc j`
      rcases Nat.lt_or_ge (i.val % 2) 1 with hI | hI
      · -- `i+1` is a midpoint of the same pair as `j`
        have hI1v : (i + 1).val = i.val + 1 := by rw [hsucci, Nat.mod_eq_of_lt (by omega)]
        grind [gvc]
      · -- `i+1` is a corner, and so is `j`
        have hJe : j.val % 2 = 0 := by omega
        have hI1 : (i + 1).val % 2 = 0 := by
          rw [hsucci]
          rcases Nat.lt_or_ge _ (8 * q) with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have : i.val + 1 = 8 * q := by omega
            simp_all
        simp_all [gvc]

/-- The base vertex: the single corner of the polygon. -/
def gBase : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) :=
  spx1 (cV (gc q) (cyc (8 * q) 0))

/-! ### Elementary computations with the identifications -/

theorem cyc_mod_two (k : ℕ) : (cyc (8 * q) k).val % 2 = k % 2 :=
  Nat.mod_mod_of_dvd k ⟨4 * q, by ring⟩

theorem cyc_val_of_lt {k : ℕ} (hk : k < 8 * q) : (cyc (8 * q) k).val = k :=
  Nat.mod_eq_of_lt hk

/-- Every corner of the polygon is the same vertex of the surface. -/
theorem gvc_even {k : ℕ} (hk : k % 2 = 0) : gvc q (cyc (8 * q) k) = none := by
  grind [cyc_mod_two, gvc]

theorem gvc_congr_lt {k k' : ℕ} (hk : k < 8 * q) (hk' : k' < 8 * q) (ho : k % 2 = 1)
    (ho' : k' % 2 = 1) (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1)) :
    gvc q (cyc (8 * q) k) = gvc q (cyc (8 * q) k') := by
  grind [cyc_val_of_lt, gvc]

theorem gec_congr_lt {k k' : ℕ} (hk : k < 8 * q) (hk' : k' < 8 * q)
    (h1 : k / 2 / 4 = k' / 2 / 4)
    (h2 : (k / 2 % 4 % 2 = 1) ↔ (k' / 2 % 4 % 2 = 1))
    (h3 : xor (decide (k % 2 = 1)) (decide (2 ≤ k / 2 % 4))
      = xor (decide (k' % 2 = 1)) (decide (2 ≤ k' / 2 % 4))) :
    gec q (cyc (8 * q) k) = gec q (cyc (8 * q) k') := by
  grind [cyc_val_of_lt, gec]

/-- All the corners of the polygon are one and the same cell. -/
theorem cV_even {k : ℕ} (hk : k % 2 = 0) :
    cV (gc q) (cyc (8 * q) k) = cV (gc q) (cyc (8 * q) 0) :=
  congrArg (fun x => toS _ _ _ _)
    ((gvc_even q hk).trans (gvc_even q  rfl).symm)

/-! ### The sides of the polygon, and the pairing -/

/-- The side of the polygon starting at the position `m`. -/
abbrev gPath (m : ℕ) : List ((sdCx (gc q)).E × Bool) := pPath (gc q) m

theorem isPath_gPath {m : ℕ} (hm : m % 2 = 0) :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gPath q m) (gBase q) (gBase q) := by
  have h1 := isPath_bdEdge (gc q) (cyc _ m)
  rw [← cyc_succ] at h1
  have h2 := isPath_bdEdge (gc q) (cyc _ (m + 1))
  rw [← cyc_succ] at h2
  have h3 := h1.append h2
  rw [cV_even q hm, cV_even q (k := m + 1 + 1) (by omega)] at h3
  exact h3

theorem isPath_bdPath8 (n : ℕ) :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (bdPath (gc q) (8 * n)) (gBase q) (gBase q) := by
  have h := isPath_bdPath (gc q) (8 * n)
  rw [cV_even q (k := 8 * n) (by omega)] at h
  exact h

/-- **The side `4h+2` of the polygon is the side `4h` reversed.** -/
theorem gPath_rev_a {h : ℕ} (hh : h < q) :
    gPath q (8 * h + 4) = revPath (gPath q (8 * h)) := by
  show pPath _ _ = revPath (pPath _ _)
  rw [pPath_eq, pPath_eq, revPath_append, ← (by
    refine bdEdge_rev _ ?_ ?_ ?_
    · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
      grind
    · rw [← cyc_succ]
      grind [gvc_even]
    · rw [← cyc_succ]
      grind [gvc_congr_lt] : bdEdge (gc q) (cyc (8 * q) (8 * h + 4))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 1)))), ← (by
    refine bdEdge_rev _ ?_ ?_ ?_
    · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
      grind
    · rw [← cyc_succ]
      grind [gvc_congr_lt]
    · rw [← cyc_succ]
      grind [gvc_even] : bdEdge (gc q) (cyc (8 * q) (8 * h + 5))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h))))]

/-- **The side `4h+3` of the polygon is the side `4h+1` reversed.** -/
theorem gPath_rev_b {h : ℕ} (hh : h < q) :
    gPath q (8 * h + 6) = revPath (gPath q (8 * h + 2)) := by
  show pPath _ _ = revPath (pPath _ _)
  rw [pPath_eq, pPath_eq, revPath_append, ← (by
    refine bdEdge_rev _ ?_ ?_ ?_
    · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
      grind
    · rw [← cyc_succ]
      grind [gvc_even]
    · rw [← cyc_succ]
      grind [gvc_congr_lt] : bdEdge (gc q) (cyc (8 * q) (8 * h + 6))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 3)))), ← (by
    refine bdEdge_rev _ ?_ ?_ ?_
    · refine gec_congr_lt q (by omega) (by omega) (by omega) (by omega) ?_
      grind
    · rw [← cyc_succ]
      grind [gvc_congr_lt]
    · rw [← cyc_succ]
      grind [gvc_even] : bdEdge (gc q) (cyc (8 * q) (8 * h + 7))
      = revPath (bdEdge (gc q) (cyc (8 * q) (8 * h + 2))))]

/-! ### The classes of the sides in the fundamental group -/

/-- The class of the side of the polygon starting at an even position. -/
def gcl {m : ℕ} (hm : m % 2 = 0) : Pi1 (sdCx (gc q)) (gBase q) :=
  Pi1.mk ⟨gPath q m, isPath_gPath q hm⟩

/-- The class of the first `8n` sides of the polygon. -/
def bcl (n : ℕ) : Pi1 (sdCx (gc q)) (gBase q) :=
  Pi1.mk ⟨bdPath (gc q) (8 * n), isPath_bdPath8 q n⟩

theorem gcl_congr {m m' : ℕ} (hm : m % 2 = 0) (hm' : m' % 2 = 0) (e : m = m') :
    gcl q hm = gcl q hm' := by
  subst e; rfl

theorem gcl_inv {m m' : ℕ} (hm : m % 2 = 0) (hm' : m' % 2 = 0)
    (e : gPath q m' = revPath (gPath q m)) : gcl q hm' = (gcl q hm)⁻¹ := by
  rw [gcl]
  aesop

/-- The generators of the block: the side `4h` (for `i = false`) and the side `4h+1`
(for `i = true`) of the polygon. -/
theorem gIdx_even (x : ℕ × Bool) : (8 * x.1 + (if x.2 then 2 else 0)) % 2 = 0 := by
  all_goals grind

def gGen (x : ℕ × Bool) : Pi1 (sdCx (gc q)) (gBase q) :=
  gcl q (m := 8 * x.1 + (if x.2 then 2 else 0)) (gIdx_even x)

/-- The sides of the block of the genus `h`, concatenated. -/
abbrev gBlock (n : ℕ) : List ((sdCx (gc q)).E × Bool) :=
  ((gPath q (8 * n) ++ gPath q (8 * n + 2)) ++ gPath q (8 * n + 4)) ++ gPath q (8 * n + 6)

theorem bdPath_block (n : ℕ) :
    bdPath (gc q) (8 * (n + 1)) = bdPath (gc q) (8 * n) ++ gBlock q n := by
  rw [(by ring : 8 * (n + 1) = 8 * n + 2 + 2 + 2 + 2), bdPath_add_two, bdPath_add_two, bdPath_add_two, bdPath_add_two]
  simp

/-- **The class of the first `n` blocks of the boundary is the product of the first `n`
commutators.** -/
theorem bcl_eq_commWord {n : ℕ} (hn : n ≤ q) :
    bcl q n = commWord (gGen q) (genPairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [(by
        have h0 : (8 * n) % 2 = 0 := by omega
        have h2 : (8 * n + 2) % 2 = 0 := by omega
        have h4 : (8 * n + 4) % 2 = 0 := by omega
        have h6 : (8 * n + 6) % 2 = 0 := by omega
        have eF : gGen q (n, false) = gcl q h0 := gcl_congr q _ _ (by norm_num)
        have eT : gGen q (n, true) = gcl q h2 := gcl_congr q _ _ (by norm_num)
        rw [bcl, bcl, pi1_mk_congr _
          (((isPath_bdPath8 q n).append ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
            (isPath_gPath q h4)).append (isPath_gPath q h6)))) (bdPath_block q n), pi1_mk_append _ ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
            (isPath_gPath q h4)).append (isPath_gPath q h6)), (by
          rfl : Pi1.mk (⟨gBlock q n, ((((isPath_gPath q h0).append (isPath_gPath q h2)).append
              (isPath_gPath q h4)).append (isPath_gPath q h6))⟩ : Loop (sdCx (gc q)) (gBase q))
            = gcl q h0 * gcl q h2 * gcl q h4 * gcl q h6), eF, eT, (gcl_inv q h0 h4 (gPath_rev_a q (by omega))), (gcl_inv q h2 h6 (gPath_rev_b q (by omega)))] : bcl q (n + 1) = bcl q n * (gGen q (n, false) * gGen q (n, true)
      * (gGen q (n, false))⁻¹ * (gGen q (n, true))⁻¹)), ih (by omega), (by
        simp [genPairs, List.range_succ] : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))]), commWord_append, commWord_cons, commWord_nil,
        mul_one]

/-! ### The filling -/

/-- **The loop of the distinguished generator `(h, i)` of the block**: the side `4h + i` of the
polygon, traversed once. -/
def gSig (x : ℕ × Bool) : List ((sdCx (gc q)).E × Bool) :=
  gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0))

theorem gSig_eq (x : ℕ × Bool) :
    gSig q x = gPath q (8 * (x.1 % q) + (if x.2 then 2 else 0)) := rfl

theorem isPath_gSig (x : ℕ × Bool) :
    IsPath (sdCx (gc q)).src (sdCx (gc q)).tgt (gSig q x) (gBase q) (gBase q) :=
  isPath_gPath q (by grind)

theorem cls_gSig {x : ℕ × Bool} (hx : x.1 < q) :
    Pi1.mk (⟨gSig q x, isPath_gSig q x⟩ : Loop (sdCx (gc q)) (gBase q)) = gGen q x :=
  pi1_mk_congr _ _ (by rw [gSig_eq, Nat.mod_eq_of_lt hx])

/-- **The surface relator is filled**: the product of the commutators of the classes of the
loops of the distinguished generators is trivial in the fundamental group of the surface of
genus `q`. -/
theorem genus_hfilling :
    commWord (fun x => Pi1.mk (⟨gSig q x, isPath_gSig q x⟩ : Loop (sdCx (gc q)) (gBase q)))
      (genPairs q) = 1 := by
  rw [commWord_congr_on (by
    grind [genPairs, cls_gSig] : ∀ p ∈ genPairs q,
      _ ∧
      _ = gGen q p.2), ← bcl_eq_commWord q (le_refl q)]
  exact Quotient.sound (htpy_bdLoop_nil _)

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis
open Cell ASC Relation Genus
/-!
# The nerve of the block of genus `q` is a closed surface

`RequestProject/GenusData.lean` writes down the `4q`-gon whose sides are glued in pairs
according to the surface word `∏_{h<q} a_h b_h a_h⁻¹ b_h⁻¹`, and
`RequestProject/GenusApply.lean` uses the comparability graph of its face poset as the nerve of
the block.  This file checks that this nerve really is a triangulation of a **closed** surface:

* `FiniteChains.Davis.genus_polygonData` — the sides are glued in pairs, no side becomes a loop,
  and every vertex and every edge of the surface occurs;
* `FiniteChains.Davis.genus_cornersConnected` — the `4q` corners of the polygon, which are all
  identified to one vertex, are glued in a **single** cycle, and the two midpoints of a pair of
  identified sides are glued to each other;
* `FiniteChains.Davis.genusClosedSurface` — hence the face poset is a closed surface cell
  structure, so the nerve is a flag triangulation of a closed surface;
* `FiniteChains.Davis.genus_edgeInTwoTriangles` — in particular every edge of the triangulation
  lies in exactly two triangles, the hypothesis used by the collapse of
  `RequestProject/SurfaceBlockCollapse.lean`.

Together with `FiniteChains.Davis.genus_euler_characteristic` (the alternating sum of the numbers
of cells is `2 - 2q`) this identifies the surface as the closed orientable surface of genus `q`.

The corner walk is the classical one: writing the positions of the boundary of the `4q`-gon as
`8h + 2t` with `t < 4` (each side of the polygon is cut into two positions), the side going out
of the corner `8h` is glued to the side coming into the corner `8h + 6`, then `8h + 6` to
`8h + 4`, then `8h + 4` to `8h + 2`, and finally `8h + 2` to the corner `8(h+1)` of the next
commutator.  So all `4q` corners lie on one cycle.
-/

section GenusSurface

variable (q : ℕ) [NeZero q]

/-! ### Reading the labels -/

omit [NeZero q] in
/-- Two positions of the boundary carry the same edge of the surface exactly when they agree on
the commutator, on the letter, and on the half of the side. -/
theorem gec_eq_iff' (m n : Fin (8 * q)) :
    gec q m = gec q n ↔
      (m.val / 2 / 4 = n.val / 2 / 4 ∧
        m.val / 2 % 4 % 2 = n.val / 2 % 4 % 2 ∧
        (m.val % 2 + (if 2 ≤ m.val / 2 % 4 then 1 else 0)) % 2
          = (n.val % 2 + (if 2 ≤ n.val / 2 % 4 then 1 else 0)) % 2) := by
  have hm2 : m.val % 2 = 0 ∨ m.val % 2 = 1 := by omega
  have hn2  := by omega
  by_cases h2 : 2 ≤ m.val / 2 % 4 <;> by_cases h4 : 2 ≤ n.val / 2 % 4 <;> rcases hn2 with h3 | h3 <;>
    simp [gec, h2, h3, h4] <;> omega

/-! ### The polygon data of the surface of genus `q` -/

/-- **The identification of the boundary of the `4q`-gon is a polygon gluing**: the sides are
glued in pairs, no side becomes a loop, and every vertex and every edge occurs. -/
theorem genus_polygonData : PolygonData (gvc q) (gec q) where
  three_le := by have := Nat.pos_of_neZero q; omega
  pairs := by
    intro i
    refine ⟨⟨_, (by
      split_ifs <;> omega : 8 * (i.val / 2 / 4) + 2 * (if i.val / 2 % 4 < 2 then i.val / 2 % 4 + 2
        else i.val / 2 % 4 - 2) + (1 - i.val % 2) < 8 * q)⟩, ?_, ?_, ?_⟩
    · grind
    · grind [gec_eq_iff']
    grind [gec_eq_iff']
  noLoop := by
    intro p
    have hpar : (p + 1).val % 2 = (p.val + 1) % 2 := by
      rw [(fin_succ_val p)]
      rcases Nat.lt_or_ge _ (8 * q) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [(by omega : p.val + 1 = 8 * q), Nat.mod_self]
        omega
    grind [gvc]
  vc_surj := by
    have hq := Nat.pos_of_neZero q
    rintro (_ | ⟨h, i⟩)
    · exact ⟨⟨0, by omega⟩, by rfl⟩
    · refine ⟨⟨2 * (4 * h.val + (if i then 1 else 0)) + 1, by split_ifs <;> omega⟩, ?_⟩
      have hval : (⟨2 * (4 * h.val + (if i then 1 else 0)) + 1, by split_ifs <;> omega⟩ :
          Fin (8 * q)).val = 2 * (4 * h.val + (if i then 1 else 0)) + 1 := rfl
      rw [gvc, if_neg (by rw [hval]; split_ifs <;> omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · apply Fin.ext
        show (2 * (4 * h.val + (if i then 1 else 0)) + 1) / 2 / 4 = h.val
        split_ifs <;> omega
      · have e2 : (2 * (4 * h.val + (if i then 1 else 0)) + 1) / 2 % 4 % 2
            = (if i then 1 else 0) := by
          split_ifs <;> omega
        show decide ((2 * (4 * h.val + (if i then 1 else 0)) + 1) / 2 % 4 % 2 = 1) = i
        rw [e2]
        cases i <;> simp
  ec_surj := by
    rintro ⟨h, i, b⟩
    refine ⟨⟨2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0), by
      split_ifs <;> omega⟩, ?_⟩
    have e1 : (2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0)) / 2 / 4 = h.val := by
      split_ifs <;> omega
    have e2 : (2 * (4 * h.val + (if i then 1 else 0)) + (if b then 1 else 0)) / 2 % 4 =
        (if i then 1 else 0) := by
      split_ifs <;> omega
    simp only [gec, Prod.mk.injEq]
    refine ⟨Fin.ext ?_, ?_, ?_⟩
    · omega
    · aesop
    · show (decide ((2 * (4 * h.val + _) + _) % 2 = 1) ^^
        decide (2 ≤ (2 * (4 * h.val + _) + _) / 2 % 4)) = b
      grind

/-- The triangulation of the surface of genus `q` is two-dimensional. -/
theorem genus_chain_card_le_three {s : Finset (SCell (gvc q) (gec q) (gc q))}
    (hs : s ∈ (orderComplex (SCell (gvc q) (gec q) (gc q))).faces) : s.card ≤ 3 :=
  (surfaceRank_SCell (gc q) (genus_polygonData q)).chain_card_le_three hs

end GenusSurface

end FiniteChains.Davis
namespace FiniteChains.Davis.Genus
open Cell ASC Relation
/-!
# Lemma 3.2 (ii) for the block of genus `q`

`RequestProject/GenusSurface.lean` shows that the face poset of the `4q`-gon with its sides glued
according to the surface word is a closed surface, and `RequestProject/SurfaceDual.lean` proves
the two global conditions — a side joining any two distinct vertices of a triangle, and
connectedness of the triangles through shared edges — which give connectedness of the dual graph
of the triangulation.

This file puts them together for the block of the article:

* `FiniteChains.Davis.Genus.genus_dual_connected` — the dual graph of the triangulation of the
  surface of genus `q` is connected;
* `FiniteChains.Davis.Genus.genus_spine_collapse` — **all three-cubes of the truncated cube
  complex over that triangulation collapse away**, so the block of genus `q` has a
  two-dimensional spine.  This is the geometric input of Lemma 3.2 (ii) for the actual block,
  with no hypothesis left beyond `q ≠ 0`.
-/

variable (q : ℕ) [NeZero q]

/-- **Lemma 3.2 (ii) for the block of genus `q`.**  All three-cubes of the truncated cube complex
over the triangulation of the closed surface of genus `q` are removed by elementary collapses,
leaving a two-dimensional spine. -/
theorem genus_spine_collapse :
    ∃ l : List (Cube (SCell (gvc q) (gec q) (gc q))),
      Collapse.IsCollapse (spineInc (orderComplex (SCell (gvc q) (gec q) (gc q)))) l
        (topCubes (orderComplex (SCell (gvc q) (gec q) (gc q)))) :=
  exists_spine_collapse_SCell _ (genus_polygonData q)

end FiniteChains.Davis.Genus
