module

public import RequestProject.Davis
public import RequestProject.UniversalCover

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.Comb

section
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-! ### A combinatorial criterion for a monotone map to induce a covering of order complexes -/

/-- **A covering of preorders.**  `f` is monotone, onto, and the elements above (resp. below) an
element `a` are carried bijectively onto the elements above (resp. below) `f a`. -/
structure IsPosetCover (f : P → Q) : Prop where
  /-- `f` is monotone. -/
  mono : Monotone f
  /-- `f` is onto. -/
  surj : Function.Surjective f
  /-- Unique lifting of the upper interval. -/
  up : ∀ (a : P) (q : Q), f a ≤ q → ∃! b : P, a ≤ b ∧ f b = q
  /-- Unique lifting of the lower interval. -/
  down : ∀ (a : P) (q : Q), q ≤ f a → ∃! b : P, b ≤ a ∧ f b = q

namespace IsPosetCover

variable {f : P → Q} (hf : IsPosetCover f)
include hf

/-- Two elements above `a` with the same image agree. -/
theorem up_inj {a b b' : P} (hb : a ≤ b) (hb' : a ≤ b') (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.up a (f b) (hf.mono hb)
  grind

/-- Two elements below `a` with the same image agree. -/
theorem down_inj {a b b' : P} (hb : b ≤ a) (hb' : b' ≤ a) (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.down a (f b) (hf.mono hb)
  grind

end IsPosetCover

/-- **The criterion.**  A covering of preorders induces a combinatorial covering of the
two-skeletons of the order complexes. -/
theorem isCovering_orderCxMap {f : P → Q} (hf : IsPosetCover f) :
    IsCovering (orderCxMap f hf.mono) := by
  refine ⟨hf.surj, ?_, ?_⟩
  · -- germs
    intro a
    constructor
    · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
      have hb := congrArg (fun g : Germ (orderCx Q) _ => g.1.2) hEq
      subst hb
      have hE :=
        congrArg (fun g : Germ (orderCx Q) _ => (g.1.1.1.1, g.1.1.1.2)) hEq
      have h1 := congrArg Prod.fst hE
      have h2 := congrArg Prod.snd hE
      refine Subtype.ext (Prod.ext ?_ rfl)
      cases b with
      | false =>
          -- both edges end at `a`
          have hae : e.1.2 = a := he
          have hae' : e'.1.2 = a := he'
          have hfst :=
            hf.down_inj (a := a) (by grind) (by grind) h1
          exact Subtype.ext (Prod.ext hfst (hae.trans hae'.symm))
      | true =>
          have hae : e.1.1 = a := he
          have hae' : e'.1.1 = a := he'
          have hsnd :=
            hf.up_inj (a := a) (by grind) (by grind) h2
          exact Subtype.ext (Prod.ext (hae.trans hae'.symm) hsnd)
    · rintro ⟨⟨d, b⟩, hd⟩
      cases b with
      | true =>
          have hfa : f a = d.1.1 := hd.symm
          have hle : f a ≤ d.1.2 := by grind
          obtain ⟨c, ⟨hac, hfc⟩, -⟩ := hf.up a d.1.2 hle
          refine ⟨⟨(⟨(a, c), hac⟩, true), rfl⟩, ?_⟩
          refine Subtype.ext (Prod.ext ?_ rfl)
          exact Subtype.ext (Prod.ext hfa hfc)
      | false =>
          have hfa : f a = d.1.2 := hd.symm
          have hle : d.1.1 ≤ f a := by grind
          obtain ⟨c, ⟨hca, hfc⟩, -⟩ := hf.down a d.1.1 hle
          refine ⟨⟨(⟨(c, a), hca⟩, false), rfl⟩, ?_⟩
          refine Subtype.ext (Prod.ext ?_ rfl)
          exact Subtype.ext (Prod.ext hfc hfa)
  · -- two-cells
    constructor
    · rintro t t' hEq
      have hbase : t.1.1 = t'.1.1 :=
        congrArg (fun g : {gv : (orderCx Q).F × (orderCx P).V //
          (orderCx Q).base gv.1 = f gv.2} => g.1.2) hEq
      have hT :=
        congrArg (fun g : {gv : (orderCx Q).F × (orderCx P).V //
          (orderCx Q).base gv.1 = f gv.2} => g.1.1.1) hEq
      have h2 := congrArg (fun z : Q × Q × Q => z.2.1) hT
      have h3 := congrArg (fun z : Q × Q × Q => z.2.2) hT
      have hmid :=
        hf.up_inj t.2.1 (by grind) h2
      have htop :=
        hf.up_inj (t.2.1.trans t.2.2) (by grind) h3
      exact Subtype.ext (Prod.ext hbase (Prod.ext hmid htop))
    · rintro ⟨⟨s, a⟩, hs⟩
      have hfa : f a = s.1.1 := hs.symm
      obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (by grind)
      obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2 (by grind)
      refine ⟨⟨(a, b, c), hab, hbc⟩, ?_⟩
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))

end

section
variable (P : Type u) [PartialOrder P]

/-! The genuine simplicial two-skeleton of a partial order: no degenerate edges or triangles. -/

def StrictOrdEdge := {p : P × P // p.1 < p.2}

def StrictOrdTri := {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def strictOrderCx : Complex2 where
  V := P
  E := StrictOrdEdge P
  F := StrictOrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t := [(⟨(t.1.1, t.1.2.1), t.2.1⟩, true),
    (⟨(t.1.2.1, t.1.2.2), t.2.2⟩, true),
    (⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩, false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The inclusion of nondegenerate simplices into the unnormalized cellular model. -/
def strictOrderIncl : Hom (strictOrderCx P) (orderCx P) where
  onV := id
  onE e := ⟨e.1, e.2.le⟩
  onF t := ⟨t.1, t.2.1.le, t.2.2.le⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

instance [Finite P] : Finite (strictOrderCx P).E :=
  inferInstanceAs (Finite {p : P × P // p.1 < p.2})

instance [Finite P] : Finite (strictOrderCx P).F :=
  inferInstanceAs (Finite {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2})

variable {P}

/-- Erase a degenerate germ, retaining each genuine edge with its orientation. -/
def normalizeOrdGerm (e : (orderCx P).E × Bool) :
    List ((strictOrderCx P).E × Bool) := if h : e.1.1.1 = e.1.1.2 then [] else
    [(⟨e.1.1, lt_of_le_of_ne e.1.2 h⟩, e.2)]

def normalizeOrdPath (p : List ((orderCx P).E × Bool)) := p.flatMap normalizeOrdGerm

theorem normalizeOrdGerm_isPath e :
    IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdGerm e)
      (germSrc (orderCx P).src (orderCx P).tgt e)
      (germTgt (orderCx P).src (orderCx P).tgt e) := by
  unfold normalizeOrdGerm
  split_ifs with h
  · obtain ⟨e, b⟩ := e
    cases b with
    | false => exact h.symm
    | true => exact h
  · exact isPath_single _

/-- Normalizing an edge path preserves both endpoints. -/
theorem normalizeOrdPath_isPath {p : List ((orderCx P).E × Bool)} {a b : P}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdPath p) a b := by
  induction p generalizing a with
  | nil => exact hp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    exact (normalizeOrdGerm_isPath e).append (ih hp)

/-- Removing degenerate simplices preserves connectedness. -/
theorem strictOrderCx_isConnected (h : IsConnected (orderCx P)) :
    IsConnected (strictOrderCx P) := by
  intro a b
  obtain ⟨p, hp⟩ := h a b
  exact ⟨normalizeOrdPath p, normalizeOrdPath_isPath hp⟩

/-- The degenerate loop edge is null-homotopic, by its triangular relation. -/
theorem htpy_ordSelf_nil (a : P) :
    Htpy (orderCx P) a a [ordPos (le_refl a)] [] := by
  let e : Loop (orderCx P) a := ⟨[ordPos (le_refl a)], isPath_ordPos _⟩
  have hmul : Pi1.mk e * Pi1.mk e = Pi1.mk e :=
    Quotient.sound (htpy_orderCx_tri (le_refl a) (le_refl a))
  have hone := mul_eq_left.mp hmul
  exact Quotient.exact hone

/-- The normalized single-germ path has the same homotopy class in the weak model. -/
theorem normalizeOrdGerm_htpy e :
    Htpy (orderCx P)
      (germSrc (orderCx P).src (orderCx P).tgt e)
      (germTgt (orderCx P).src (orderCx P).tgt e)
      (mapPath (strictOrderIncl P) (normalizeOrdGerm e)) [e] := by
  unfold normalizeOrdGerm
  split_ifs with h
  · obtain ⟨⟨⟨a, b⟩, hab⟩, o⟩ := e
    change a = b at h
    subst b
    cases o with
    | false =>
      have he := htpy_revPath (isPath_ordPos (le_refl a)) (htpy_ordSelf_nil a)
      exact he.symm
    | true => exact (htpy_ordSelf_nil a).symm
  · exact Htpy.refl _

/-- Erasing degenerate edges does not change an edge path's homotopy class. -/
theorem normalizeOrdPath_htpy {p : List ((orderCx P).E × Bool)} {a b : P}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    Htpy (orderCx P) a b (mapPath (strictOrderIncl P) (normalizeOrdPath p)) p := by
  induction p generalizing a with
  | nil => exact Htpy.refl _
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    erw [mapPath_append]
    exact Htpy.append_congr
      (isPath_mapPath (strictOrderIncl P) (normalizeOrdGerm_isPath e))
      (isPath_mapPath (strictOrderIncl P) (normalizeOrdPath_isPath hp))
      (normalizeOrdGerm_htpy e) (ih hp)

@[simp] theorem normalizeOrdPath_append (p q : List ((orderCx P).E × Bool)) :
    normalizeOrdPath (p ++ q) = normalizeOrdPath p ++ normalizeOrdPath q := by
  simp [normalizeOrdPath]

theorem normalizeOrdGerm_rev (e : (orderCx P).E × Bool) :
    normalizeOrdGerm (revGerm e) = revPath (normalizeOrdGerm e) := by
  grind [normalizeOrdGerm, revGerm, revPath]

/-- Each unnormalized triangular relation becomes a genuine triangular relation or a backtrack. -/
theorem normalizeOrdTri_nullhomotopic f :
    Htpy (strictOrderCx P) ((orderCx P).base f) ((orderCx P).base f)
      (normalizeOrdPath ((orderCx P).att f)) [] := by
  obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := f
  by_cases he : a = b
  · subst b
    by_cases hf : a = c
    · subst c
      simpa [orderCx, normalizeOrdPath, normalizeOrdGerm] using
        (Htpy.refl (X := strictOrderCx P) [])
    · have hg : IsPath (strictOrderCx P).src (strictOrderCx P).tgt
          [(⟨(a, c), lt_of_le_of_ne hbc hf⟩, true)] a c := ⟨rfl, rfl⟩
      simpa [orderCx, normalizeOrdPath, normalizeOrdGerm, hf, revPath, revGerm] using
        htpy_append_revPath hg
  · by_cases hf : b = c
    · subst c
      have hg : IsPath (strictOrderCx P).src (strictOrderCx P).tgt
          [(⟨(a, b), lt_of_le_of_ne hab he⟩, true)] a b := ⟨rfl, rfl⟩
      simpa [orderCx, normalizeOrdPath, normalizeOrdGerm, he, revPath, revGerm] using
        htpy_append_revPath hg
    · have hac := (lt_of_le_of_ne hab he |>.trans (lt_of_le_of_ne hbc hf)).ne
      let t : (strictOrderCx P).F := ⟨(a, b, c), lt_of_le_of_ne hab he, lt_of_le_of_ne hbc hf⟩
      have ht : Htpy (strictOrderCx P) a a ((strictOrderCx P).att t) [] :=
        Htpy.of_step ⟨(strictOrderCx P).att_isLoop t, rfl,
          Or.inr ⟨[], [], t, rfl, rfl⟩⟩
      simpa [t, strictOrderCx, orderCx, normalizeOrdPath, normalizeOrdGerm, he, hf, hac] using ht

/-- Normalize an elementary cancellation while retaining its endpoints. -/
theorem normalizeOrdPath_step {a b : P} {l l' : List ((orderCx P).E × Bool)}
    (h : Step (orderCx P) a b l l') :
    Htpy (strictOrderCx P) a b (normalizeOrdPath l) (normalizeOrdPath l') := by
  obtain ⟨hl, _, hc⟩ := h
  rcases hc with ⟨p, q, e, rfl, rfl⟩ | ⟨p, q, f, rfl, rfl⟩
  · obtain ⟨v, hp, hh⟩ := isPath_append_iff.mp hl
    obtain ⟨hv, hr⟩ := hh
    subst v
    have hq : IsPath (orderCx P).src (orderCx P).tgt q
        (germSrc (orderCx P).src (orderCx P).tgt e) b := by
      simp_all
    have he := htpy_append_revPath (normalizeOrdGerm_isPath e)
    have ht := he.congr_append (normalizeOrdPath_isPath hp) (normalizeOrdPath_isPath hq)
    simpa only [normalizeOrdPath_append, normalizeOrdPath, List.flatMap_append, List.flatMap_cons,
      normalizeOrdGerm_rev, List.append_assoc, List.append_nil] using ht
  · rw [List.append_assoc] at hl
    obtain ⟨v, hp, hh⟩ := isPath_append_iff.mp hl
    have hv := hh.1
    subst v
    have hq := hh.2.2.2
    have ht := (normalizeOrdTri_nullhomotopic f).congr_append
      (normalizeOrdPath_isPath hp) (normalizeOrdPath_isPath hq)
    simp_all

/-- Normalization preserves edge-path homotopy. -/
theorem normalizeOrdPath_homotopic {a b : P} {p q : List ((orderCx P).E × Bool)}
    (h : Htpy (orderCx P) a b p q) :
    Htpy (strictOrderCx P) a b (normalizeOrdPath p) (normalizeOrdPath q) := by
  induction h with
  | refl => exact Htpy.refl _
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact ih.trans (normalizeOrdPath_step hs)
    · exact ih.trans (normalizeOrdPath_step hs).symm

/-- Normalization on edge-loop classes. -/
def strictPi1Normalize a : Pi1 (orderCx P) a →* Pi1 (strictOrderCx P) a where
  toFun := Quotient.map (fun p =>
    ⟨normalizeOrdPath p.1, normalizeOrdPath_isPath p.2⟩)
    fun _ _ h => normalizeOrdPath_homotopic h
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound <;> simp_all

theorem normalizeOrdGerm_strict e :
    normalizeOrdGerm ((strictOrderIncl P).onE e.1, e.2) = [e] := by
  have hn := e.1.2.ne
  simp_all [normalizeOrdGerm, strictOrderIncl]

theorem normalizeOrdPath_map_strict p :
    normalizeOrdPath (mapPath (strictOrderIncl P) p) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change normalizeOrdGerm ((strictOrderIncl P).onE e.1, e.2) ++
      normalizeOrdPath (mapPath (strictOrderIncl P) p) = e :: p
    simp_all [normalizeOrdGerm_strict]

/-- The genuine simplicial two-skeleton has exactly the same edge-path fundamental group
as the weak-chain model. No group comparison is supplied as a hypothesis. -/
def strictOrderPi1Equiv (a : P) :
    Pi1 (strictOrderCx P) a ≃* Pi1 (orderCx P) a where
  toFun := pi1Map (strictOrderIncl P) a
  invFun := strictPi1Normalize a
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound <;> simp_all [normalizeOrdPath_map_strict]
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h p => exact Quotient.sound (normalizeOrdPath_htpy p.2)
  map_mul' := (pi1Map (strictOrderIncl P) a).map_mul

variable {Q : Type u} [PartialOrder Q] in
/-- A strict monotone map induces a cellular map on genuine simplicial two-skeleta. -/
def strictOrderCxMap (f : P → Q) (hf : StrictMono f) :
    Hom (strictOrderCx P) (strictOrderCx Q) where
  onV := f
  onE e := ⟨(f e.1.1, f e.1.2), hf e.2⟩
  onF t := ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

end

section
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

/-! The actual fiber product of a poset covering along a monotone map. -/

def PosetCoverPullback (f : P → Q) (g : R → Q) :=
  {x : P × R // f x.1 = g x.2}

instance (f : P → Q) (g : R → Q) : Preorder (PosetCoverPullback f g) :=
  Subtype.preorder _

instance {P Q R : Type u} [PartialOrder P] [Preorder Q] [PartialOrder R]
    (f : P → Q) (g : R → Q) : PartialOrder (PosetCoverPullback f g) :=
  Subtype.partialOrder _

def posetPullbackProjection (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) := x.1.2

def posetPullbackOriginal (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) := x.1.1

section

omit [Preorder Q]

theorem posetPullbackProjection_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackProjection f g) := fun _ _ h => h.2

theorem posetPullbackOriginal_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackOriginal f g) := fun _ _ h => h.1

end

/-- No injectivity assumption on the map used to pull back the covering is needed. -/
theorem IsPosetCover.pullback {f : P → Q} (hf : IsPosetCover f)
    (g : R → Q) (hg : Monotone g) : IsPosetCover (posetPullbackProjection f g) := by
  refine ⟨posetPullbackProjection_monotone f g, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨p, hp⟩ := hf.surj (g r)
    exact ⟨⟨(p, r), hp⟩, rfl⟩
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.up a.1.1 (g r) (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.down a.1.1 (g r) (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2

end

section
variable (P : Type u) [PartialOrder P]

/-! The order on the genuine path-class universal cover of a partial-order nerve. -/

/-- Actual path classes, with the lifted comparability order rather than any extra data. -/
def UOrder (a : P) := UV (orderCx P) a

variable {P} {a : P}

def uOrderEnd (v : UOrder P a) : P := endV v

def uOrderStep (v : UOrder P a) q (h : uOrderEnd v ≤ q) :
    UOrder P a := extend (ordPos h) v

theorem uOrderStep_end (v : UOrder P a) q h :
    uOrderEnd (uOrderStep v q h) = q := endV_extend rfl

theorem uOrderStep_refl (v : UOrder P a) :
    uOrderStep v (uOrderEnd v) (le_refl _) = v := by
  have h := extendList_htpy
    (isPath_ordPos (le_refl (uOrderEnd v))) (htpy_ordSelf_nil (uOrderEnd v))
  assumption

/-- Triangle homotopy makes successive lifted comparabilities compose. -/
theorem uOrderStep_comp (v : UOrder P a) {q r : P} h hqr :
    uOrderStep (uOrderStep v q h) r ((uOrderStep_end v q h).le.trans hqr) =
      uOrderStep v r (h.trans hqr) := by
  have ht := extendList_htpy
    ((isPath_ordPos h).append (isPath_ordPos hqr))
    (htpy_orderCx_tri h hqr)
  have hg : ordPos ((uOrderStep_end v q h).le.trans hqr) = ordPos hqr := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (uOrderStep_end v q h) rfl
    · rfl
  change extend (ordPos ((uOrderStep_end v q h).le.trans hqr))
    (extend (ordPos h) v) = extend (ordPos (h.trans hqr)) v
  simp_all

def UOrderLe (v w : UOrder P a) :=
  ∃ h : uOrderEnd v ≤ uOrderEnd w, uOrderStep v (uOrderEnd w) h = w

theorem uOrderStep_eq_of_end_eq (v : UOrder P a) q
    h (hq : q = uOrderEnd v) : uOrderStep v q h = v := by
  subst q
  exact uOrderStep_refl v

instance uOrderPartialOrder : PartialOrder (UOrder P a) where
  le := UOrderLe
  le_refl v := ⟨le_refl _, uOrderStep_refl v⟩
  le_trans v w z hvw hwz := by
    obtain ⟨hvw, hew⟩ := hvw
    obtain ⟨hwz, hez⟩ := hwz
    refine ⟨hvw.trans hwz, ?_⟩
    have hc := uOrderStep_comp v hvw hwz
    grind
  le_antisymm v w hvw hwv := by
    obtain ⟨hvw, hew⟩ := hvw
    obtain ⟨hwv, _⟩ := hwv
    have h := le_antisymm hvw hwv
    have he :=
      uOrderStep_eq_of_end_eq v _ hvw h.symm
    exact he.symm.trans hew

theorem uOrderEnd_monotone : Monotone (uOrderEnd (a := a)) :=
  fun _ _ h => h.1

end

variable {P : Type u}

section
variable [PartialOrder P] {a : P}

/-! Unique interval lifts in the genuine path-class universal-cover order. -/

theorem uOrderStep_le (v : UOrder P a) q h :
    v ≤ uOrderStep v q h := by
  change UOrderLe ..
  simp_all [UOrderLe, uOrderStep_end]

theorem uOrderStep_eq_of_target_eq (v : UOrder P a) {q r : P}
    hq hr (he : q = r) :
    uOrderStep v q hq = uOrderStep v r hr := by
  subst r
  rfl

theorem uOrder_unique_up v q (h : uOrderEnd v ≤ q) :
    ∃! w : UOrder P a, v ≤ w ∧ uOrderEnd w = q := by
  refine ⟨uOrderStep v q h, ⟨uOrderStep_le v q h, uOrderStep_end v q h⟩, ?_⟩
  intro w hw
  obtain ⟨hle, he⟩ := hw.1
  simp_all

def uOrderBack (v : UOrder P a) q (h : q ≤ uOrderEnd v) :
    UOrder P a := extend (ordNeg h) v

theorem uOrderBack_end (v : UOrder P a) q h :
    uOrderEnd (uOrderBack v q h) = q := endV_extend rfl

theorem uOrderBack_le (v : UOrder P a) q h :
    uOrderBack v q h ≤ v := by
  let hb :=
    (uOrderBack_end v q h).le.trans h
  refine ⟨hb, ?_⟩
  have hg : ordPos hb = revGerm (ordNeg h) := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (uOrderBack_end v q h) rfl
    · rfl
  change extend (ordPos hb) (extend (ordNeg h) v) = v
  rw [hg]
  exact extend_revGerm rfl

theorem uOrder_unique_down v q (h : q ≤ uOrderEnd v) :
    ∃! w : UOrder P a, w ≤ v ∧ uOrderEnd w = q := by
  refine ⟨uOrderBack v q h, ⟨uOrderBack_le v q h, uOrderBack_end v q h⟩, ?_⟩
  intro w hw
  obtain ⟨hle, he⟩ := hw.1
  have hg : ordNeg hle = ordNeg h := by
    simp_all
  have hr : extend (ordNeg h) (extend (ordPos hle) w) = w := by
    rw [← hg]
    exact extend_revGerm (eb := ordPos hle) rfl
  have ht := congrArg (extend (ordNeg h)) he
  exact hr.symm.trans ht

/-- The endpoint map of actual path classes is a poset covering whenever the base
order complex is connected. -/
theorem uOrderEnd_isPosetCover (hc : IsConnected (orderCx P)) :
    IsPosetCover (uOrderEnd (a := a)) where
  mono := uOrderEnd_monotone
  surj := endV_surjective hc
  up := uOrder_unique_up
  down := uOrder_unique_down

end

variable [Preorder P] {G : Type v} [Group G]

/-! ### Reading homomorphisms out of the fundamental group of an order complex -/
/-! ### Cocycles on a preorder -/

/-- A cocycle on a preorder with values in a group: a value for every ordered pair, required to
be multiplicative along chains.  On comparable pairs this is the same thing as a functor from
`P`, viewed as a category, to `G`; the values on incomparable pairs are irrelevant. -/
structure OrdCocycle (P : Type u) [Preorder P] (G : Type v) [Group G] where
  /-- The value on a pair of elements. -/
  val : P → P → G
  /-- Multiplicativity along a chain. -/
  comp : ∀ {a b c : P}, a ≤ b → b ≤ c → val a b * val b c = val a c

namespace OrdCocycle

variable (c : OrdCocycle P G)

@[simp] theorem val_refl a : c.val a a = 1 := by
  have h := c.comp (le_refl a) (le_refl a)
  simpa using h

/-- The value of the cocycle on an oriented edge of the order complex. -/
def readGerm (g : (orderCx P).E × Bool) :=
  if g.2 then c.val g.1.1.1 g.1.1.2 else (c.val g.1.1.1 g.1.1.2)⁻¹

@[simp] theorem readGerm_ordPos {a b : P} (h : a ≤ b) : c.readGerm (ordPos h) = c.val a b := rfl

@[simp] theorem readGerm_ordNeg {a b : P} (h : a ≤ b) :
    c.readGerm (ordNeg h) = (c.val a b)⁻¹ := rfl

@[simp] theorem readGerm_revGerm g :
    c.readGerm (revGerm g) = (c.readGerm g)⁻¹ := by
  obtain ⟨e, b⟩ := g
  cases b <;> simp [readGerm, revGerm]

/-- The value of the cocycle on an edge path: the product of the values of its edges. -/
def readPath (l : List ((orderCx P).E × Bool)) := (l.map c.readGerm).prod

@[simp] theorem readPath_nil : c.readPath [] = 1 := rfl

@[simp] theorem readPath_cons g l :
    c.readPath (g :: l) = c.readGerm g * c.readPath l := by
  simp [readPath]

@[simp] theorem readPath_append l l' :
    c.readPath (l ++ l') = c.readPath l * c.readPath l' := by
  simp [readPath]

@[simp] theorem readPath_att t : c.readPath ((orderCx P).att t) = 1 := by
  obtain ⟨⟨a, b, d⟩, hab, hbd⟩ := t
  show c.readGerm (ordPos hab) * (c.readGerm (ordPos hbd) *
    (c.readGerm (ordNeg (hab.trans hbd)) * 1)) = 1
  rw [readGerm_ordPos, readGerm_ordPos, readGerm_ordNeg, mul_one, ← mul_assoc, c.comp hab hbd,
    mul_inv_cancel]

/-- An elementary cancellation does not change the value of a path. -/
theorem readPath_cancels {l l' : List ((orderCx P).E × Bool)}
    (h : Cancels (orderCx P) l l') : c.readPath l = c.readPath l' := by
  rcases h with ⟨p, q, g, hl, hl'⟩ | ⟨p, q, t, hl, hl'⟩
  · simp_all
  · simp_all

/-- Homotopic paths have the same value. -/
theorem readPath_htpy {a b : P} {l l' : List ((orderCx P).E × Bool)}
    (h : Htpy (orderCx P) a b l l') : c.readPath l = c.readPath l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (c.readPath_cancels hs.2.2)
      · exact ih.trans (c.readPath_cancels hs.2.2).symm

/-- **The reading homomorphism** attached to a cocycle: the monodromy of the associated flat
bundle, read on edge loops. -/
def monodromy x : Pi1 (orderCx P) x →* G where
  toFun := Quotient.lift (fun p : Loop (orderCx P) x => c.readPath p.1)
    fun _ _ h => c.readPath_htpy h
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact c.readPath_append p.1 q.1

end OrdCocycle

/-! ### The cone lemma -/

/-- **A loop inside a subposet with a largest element is null-homotopic.**  The subposet need
not be an interval: all that is used is an element of `A` above every element of `A`. -/
theorem htpy_nil_of_pathIn_le_top {A : P → Prop} {d : P} (hd : A d)
    (hAd : ∀ x, A x → x ≤ d) {v : P} (hv : A v) {l : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  refine htpy_nil_of_pathIn ?_ hv hp hl
  refine simplyConnected_orderCx ⟨d, hd⟩ id (fun x => le_refl x)
    (fun x => hAd x.1 x.2) ?_
  simp

end FiniteChains.Comb

namespace FiniteChains.Comb.OrdCocycle

section
variable {P : Type u} [Preorder P] {G : Type v} [Group G] (c : OrdCocycle P G) (a : P)

/-- Read an actual universal-cover vertex from its actual path class. -/
def readVertex :=
  Quotient.lift (fun p : PathFrom (orderCx P) a => c.readPath p.val)
    fun _ _ h => c.readPath_htpy h

@[simp] theorem readVertex_base : c.readVertex a (UV.base (orderCx P) a) = 1 := rfl

/-- The actual vertex reading is equivariant for the actual path-class deck action. -/
theorem readVertex_deck g p :
    c.readVertex a (deckV g p) = c.monodromy a g * c.readVertex a p := by
  induction g using Quotient.inductionOn with
  | h g =>
    induction p using Quotient.inductionOn with
    | h p => exact c.readPath_append g.val p.val

/-- Appending an actual oriented edge multiplies the actual vertex reading by its cocycle value. -/
theorem readVertex_extend e p
    (h : endV p = germSrc (orderCx P).src (orderCx P).tgt e) :
    c.readVertex a (extend e p) = c.readVertex a p * c.readGerm e := by
  induction p using Quotient.inductionOn with
  | h p =>
    change c.readPath (extendP e p).val = c.readPath p.val * c.readGerm e
    simp [extendP_pos h, c.readPath_append, c.readPath_cons, c.readPath_nil, mul_one]

/-- Faithful monodromy makes actual vertex reading injective on each actual endpoint fibre. -/
theorem readVertex_fibre_injective (hc : Function.Injective (c.monodromy a))
    p q (he : endV p = endV q)
    (hr : c.readVertex a p = c.readVertex a q) : p = q := by
  obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive p q he
  change deckV g p = q at hg
  have hm := c.readVertex_deck a g p
  rw [hg, ← hr] at hm
  have hone := mul_right_cancel
    (hm.symm.trans (one_mul (c.readVertex a p)).symm)
  have hg1 := hc (hone.trans (map_one (c.monodromy a)).symm)
  rw [hg1, deckV_one] at hg
  exact hg

/-- Surjective monodromy makes vertex reading surjective on every inhabited actual endpoint fibre. -/
theorem readVertex_fibre_surjective (hc : Function.Surjective (c.monodromy a))
    (p : UV (orderCx P) a) z :
    ∃ q : UV (orderCx P) a, endV q = endV p ∧ c.readVertex a q = z := by
  obtain ⟨g, hg⟩ := hc (z * (c.readVertex a p)⁻¹)
  refine ⟨deckV g p, endV_deckV g p, ?_⟩
  simp_all [c.readVertex_deck]

end

section
variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)

/-! A concrete ordered cover from a nonabelian cocycle, and its exact
realization in a universal order cover. -/

/-- The sheet is multiplied on the right when a comparability is traversed. -/
structure Cover (c : OrdCocycle P G) where
  point : P
  sheet : G

instance coverPartialOrder : PartialOrder c.Cover where
  le a b := a.point ≤ b.point ∧ a.sheet * c.val a.point b.point = b.sheet
  le_refl a := ⟨le_rfl, by simp⟩
  le_trans a b d hab hbd := ⟨hab.1.trans hbd.1, by
    grind [c.comp]⟩
  le_antisymm a b hab hba := by
    have hp := le_antisymm hab.1 hba.1
    have hs : a.sheet = b.sheet := by
      simp_all
    cases a with
    | mk ap ag =>
      simp_all

theorem coverProjection_isPosetCover : IsPosetCover (Cover.point (c := c)) := by
  refine ⟨fun _ _ h => h.1, fun p => ⟨⟨p, 1⟩, rfl⟩, ?_, ?_⟩
  · intro a p hp
    refine ⟨⟨p, a.sheet * c.val a.point p⟩, ⟨⟨hp, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨b, g⟩ ⟨h, hb⟩
    change b = p at hb
    subst b
    have hg : a.sheet * c.val a.point p = g := h.2
    cases hg
    rfl

  · intro a p hp
    refine ⟨⟨p, a.sheet * (c.val p a.point)⁻¹⟩,
      ⟨⟨hp, by simp⟩, rfl⟩, ?_⟩
    rintro ⟨b, g⟩ ⟨h, hb⟩
    change b = p at hb
    subst b
    have hg : g = a.sheet * (c.val p a.point)⁻¹ := by
      rw [← h.2]
      group
    cases hg
    rfl

/-- Left translation changes the sheet and preserves every incidence. -/
def coverDeck (g : G) : c.Cover ≃o c.Cover where
  toFun x := ⟨x.point, g * x.sheet⟩
  invFun x := ⟨x.point, g⁻¹ * x.sheet⟩
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    change (x.point ≤ y.point ∧ (g * x.sheet) * c.val x.point y.point = g * y.sheet) ↔
      (x.point ≤ y.point ∧ x.sheet * c.val x.point y.point = y.sheet)
    simp [mul_assoc, mul_left_cancel_iff]

variable (a : P) (hc : IsConnected (orderCx P)) (hm : Function.Bijective (c.monodromy a))

include hc hm in
theorem exists_point_reading p g :
    ∃ v : UOrder P a, uOrderEnd v = p ∧ c.readVertex a v = g := by
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover hc).surj p
  obtain ⟨w, hw, hread⟩ := c.readVertex_fibre_surjective a hm.2 v g
  exact ⟨w, hw.trans hv, hread⟩

/-- Actual path class with the specified endpoint and full group reading. -/
def pointReading p g :=
  Classical.choose (c.exists_point_reading a hc hm p g)

theorem pointReading_end p g :
    uOrderEnd (c.pointReading a hc hm p g) = p :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).1

theorem pointReading_read p g :
    c.readVertex a (c.pointReading a hc hm p g) = g :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).2

/-- Comparable endpoint/read pairs lift to actual comparable vertices. -/
theorem pointReading_le {p r : P} {g h : G} (hpr : p ≤ r)
    (hgh : g * c.val p r = h) :
    c.pointReading a hc hm p g ≤ c.pointReading a hc hm r h := by
  let v := c.pointReading a hc hm p g
  have hv : uOrderEnd v = p := c.pointReading_end a hc hm p g
  have hvp : uOrderEnd v ≤ r := by simp_all
  let w := uOrderStep v r hvp
  have hw : uOrderEnd w = r := uOrderStep_end v r _
  have hr : c.readVertex a w = h := by
    erw [c.readVertex_extend a _ v rfl, c.pointReading_read,
      readGerm_ordPos, hv, hgh]
  have he :=
    c.readVertex_fibre_injective a hm.1 w _
      (hw.trans (c.pointReading_end a hc hm r h).symm)
      (hr.trans (c.pointReading_read a hc hm r h).symm)
  rw [← he]
  exact uOrderStep_le v r _

end

variable {P : Type u}

section
variable [PartialOrder P] {G : Type v} [Group G] (c : OrdCocycle P G) (a : P)

/-- Actual upward edge lifting multiplies actual vertex reading by the actual cocycle value. -/
theorem readVertex_uOrderStep p q h :
    c.readVertex a (uOrderStep p q h) = c.readVertex a p * c.val (uOrderEnd p) q :=
  c.readVertex_extend a (ordPos h) p rfl

/-- Comparable actual universal-cover vertices satisfy the cocycle transport formula. -/
theorem readVertex_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a q = c.readVertex a p * c.val (uOrderEnd p) (uOrderEnd q) := by
  obtain ⟨hle, he⟩ := h
  simpa [he, uOrderStep_end] using c.readVertex_uOrderStep a p (uOrderEnd q) hle

/-- Reading down a genuine lifted comparability multiplies by the inverse cocycle value. -/
theorem readVertex_lower_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a p = c.readVertex a q * (c.val (uOrderEnd p) (uOrderEnd q))⁻¹ := by
  rw [c.readVertex_of_le a p q h]
  simp

end

variable [Preorder P]

section
variable {G : Type v} [Group G]

section
variable (c : OrdCocycle P G)

@[simp] theorem readPath_revPath p :
    c.readPath (revPath p) = (c.readPath p)⁻¹ := by
  induction p <;> simp_all

/-- On a combinatorially simply connected order complex, a cocycle reads one
on every closed edge path. -/
theorem readPath_eq_one_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) : c.readPath p = 1 :=
  c.readPath_htpy (h a p hp)

/-- Cocycle reading is independent of the edge path with prescribed endpoints. -/
theorem readPath_eq_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a b : P} {p q : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hq : IsPath (orderCx P).src (orderCx P).tgt q a b) :
    c.readPath p = c.readPath q := by
  have hr := c.readPath_eq_one_of_simplyConnected h
    (isPath_append_iff.mpr ⟨b, hp, isPath_revPath hq⟩)
  rw [readPath_append, readPath_revPath] at hr
  exact mul_inv_eq_one.mp hr

/-- Every group-valued order cocycle on a connected simply connected order
complex has a normalized potential, with no commutativity assumption on the group. -/
theorem exists_potential_of_simplyConnected (hconn : IsConnected (orderCx P))
    (hsc : SimplyConnected (orderCx P)) a :
    ∃ k : P → G, k a = 1 ∧ ∀ {p q : P}, p ≤ q → k p * c.val p q = k q := by
  choose paths hpaths using hconn a
  let k := fun p => c.readPath (paths p)
  refine ⟨k, c.readPath_eq_one_of_simplyConnected hsc (hpaths a), ?_⟩
  intro p q hpq
  have h := c.readPath_eq_of_simplyConnected hsc
    (isPath_append_iff.mpr ⟨p, hpaths p, isPath_single (ordPos hpq)⟩) (hpaths q)
  simpa only [c.readPath_append, c.readPath_cons, c.readPath_nil, c.readGerm_ordPos, mul_one] using h

end

/-! Flat sections for arbitrary group actions, retaining nonabelian monodromy. -/

variable {Ω : Type w} [MulAction G Ω] (c : OrdCocycle P G) in
def IsFlatSection (s : P → Ω) :=
  ∀ {a b}, a ≤ b → c.val a b • s b = s a

/-! Comparing arbitrary nonabelian cocycles by their action on a torsor. -/

structure ComparisonPoint (G : Type v) where
  val : G

instance : MulAction (G × G) (ComparisonPoint G) where
  smul g x := ⟨g.1 * x.val * g.2⁻¹⟩
  one_smul x := by
    change ⟨(1 : G) * x.val * (1 : G)⁻¹⟩ = x
    simp
  mul_smul g h x := by
    change (⟨(g.1 * h.1) * x.val * (g.2 * h.2)⁻¹⟩ : ComparisonPoint G) =
      ⟨g.1 * (h.1 * x.val * h.2⁻¹) * g.2⁻¹⟩
    congr 1
    group

def comparisonOne : ComparisonPoint G := ⟨1⟩

theorem comparisonOne_fixed_iff (g h : G) :
    (g, h) • (comparisonOne : ComparisonPoint G) = comparisonOne ↔ g = h := by
  erw [ComparisonPoint.mk.injEq, mul_one, mul_inv_eq_one]

def product (c d : OrdCocycle P G) : OrdCocycle P (G × G) where
  val a b := (c.val a b, d.val a b)
  comp hab hbd := Prod.ext (c.comp hab hbd) (d.comp hab hbd)

theorem product_readGerm (c d : OrdCocycle P G) e :
    (product c d).readGerm e = (c.readGerm e, d.readGerm e) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem product_readPath (c d : OrdCocycle P G) p :
    (product c d).readPath p = (c.readPath p, d.readPath p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp_all [readPath_cons, product_readGerm]

end

variable {M : Type v} [AddCommGroup M] (c : OrdCocycle P (Multiplicative M))

/-! Integral cellular cocycles obtained from actual order cocycles. -/

def chain1 : ((orderCx P).E →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ fun e => Multiplicative.toAdd (c.val e.1.1 e.1.2)

theorem chain1_pathChain p :
    c.chain1 (pathChain p) = Multiplicative.toAdd (c.readPath p) := by
  induction p with
  | nil => rfl
  | cons eb p ih =>
      rw [pathChain_cons, map_add, ih, readPath_cons]
      change _ = Multiplicative.toAdd (c.readGerm eb) + _
      apply congrArg₂ (· + ·) _ rfl
      obtain ⟨e, b⟩ := eb
      cases b <;> simp [chain1, readGerm]

theorem chain1_bdry2 d : c.chain1 (bdry2 (orderCx P) d) = 0 := by
  induction d using Finsupp.induction_linear <;> simp_all [bdry2_single, chain1_pathChain, readPath_att]

/-- Pull an actual order cocycle back along a monotone map. -/
def pullback {Q : Type u} [Preorder Q] (f : Q → P) (hf : Monotone f) :
    OrdCocycle Q (Multiplicative M) where
  val a b := c.val (f a) (f b)
  comp hab hbc := c.comp (hf hab) (hf hbc)

theorem pullback_readPath {Q : Type u} [Preorder Q] (f : Q → P) hf
    p :
    (c.pullback f hf).readPath p = c.readPath (mapPath (orderCxMap f hf) p) := by
  induction p <;> aesop

end FiniteChains.Comb.OrdCocycle
