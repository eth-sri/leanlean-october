module

public import RequestProject.TreeCoordinates

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u v
open scoped Classical

namespace FiniteChains.Comb

variable {X Y : Complex2.{u}} {G : Type v} [Group G]

namespace EdgeLabels

/-! Group-valued edge labels and path choices. -/

def germ (w : X.E → G) (e : X.E × Bool) := if e.2 then w e.1 else (w e.1)⁻¹

def read (w : X.E → G) (p : List (X.E × Bool)) := (p.map (germ w)).prod

@[simp] theorem read_cons (w : X.E → G) e p :
    read w (e :: p) = germ w e * read w p := rfl

theorem read_append (w : X.E → G) p q :
    read w (p ++ q) = read w p * read w q := by simp [read]

theorem germ_rev (w : X.E → G) e : germ w (revGerm e) = (germ w e)⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [germ, revGerm]

theorem read_cancels (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {p q : List (X.E × Bool)} (h : Cancels X p q) : read w p = read w q := by
  rcases h with ⟨a, b, e, rfl, rfl⟩ | ⟨a, b, f, rfl, rfl⟩
  · simp [read_append, read_cons, germ_rev]
  · simp_all [read_append]

theorem read_htpy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {a b : X.V} {p q : List (X.E × Bool)} (h : Htpy X a b p q) : read w p = read w q := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rcases hs with hs | hs
      · exact ih.trans (read_cancels w hw hs.2.2)
      · exact ih.trans (read_cancels w hw hs.2.2).symm

def monodromy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1) a : Pi1 X a →* G where
  toFun := Quotient.lift (fun p => read w p.val) fun _ _ h => read_htpy w hw h
  map_one' := rfl
  map_mul' := by rintro ⟨p⟩ ⟨q⟩; exact read_append w p.val q.val

theorem read_mapPath (w : Y.E → G) (f : Hom X Y) p :
    read w (mapPath f p) = read (w ∘ f.onE) p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [mapPath, List.map_cons, read_cons] at *; rw [ih]; rfl

theorem read_potential w (v : X.V → G)
    (hw : ∀ e, w e = (v (X.src e))⁻¹ * v (X.tgt e))
    {p : List (X.E × Bool)} {a b : X.V} (hp : IsPath X.src X.tgt p a b) :
    read w p = (v a)⁻¹ * v b := by
  have hg e : germ w e =
      (v (germSrc X.src X.tgt e))⁻¹ * v (germTgt X.src X.tgt e) := by
    rcases e with ⟨e, b⟩
    cases b <;> simp [germ, germSrc, germTgt, hw, mul_inv_rev]
  induction p generalizing a with
  | nil => cases hp; simp [read]
  | cons e p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst ha
      rw [read_cons, hg, ih hp]
      group

end EdgeLabels

/-- Paths from one root, with the empty path chosen at the root. -/
structure RootPaths (X : Complex2.{u}) (a : X.V) where
  path : X.V → List (X.E × Bool)
  valid : ∀ b, IsPath X.src X.tgt (path b) a b
  at_root : path a = []

namespace RootPaths

variable {a : X.V} (r : RootPaths X a)

def choose (hc : IsConnected X) a : RootPaths X a where
  path b := if b = a then [] else Classical.choose (hc a b)
  valid b := by
    split
    · rename_i h; cases h; rfl
    · grind
  at_root := by simp

def conjugate p b c := r.path b ++ p ++ revPath (r.path c)

theorem conjugate_valid {p : List (X.E × Bool)} {b c : X.V} (hp : IsPath X.src X.tgt p b c) :
    IsPath X.src X.tgt (r.conjugate p b c) a a :=
  isPath_append_iff.mpr ⟨c, isPath_append_iff.mpr ⟨b, r.valid b, hp⟩, isPath_revPath (r.valid c)⟩

def classOf {p : List (X.E × Bool)} {b c : X.V} hp :=
  Pi1.mk ⟨r.conjugate p b c, r.conjugate_valid hp⟩

theorem classOf_htpy {p q : List (X.E × Bool)} {b c : X.V}
    (hp : IsPath X.src X.tgt p b c) (hq : IsPath X.src X.tgt q b c)
    (h : Htpy X b c p q) : r.classOf hp = r.classOf hq :=
  Quotient.sound (h.congr_append (r.valid b) (isPath_revPath (r.valid c)))

@[simp] theorem classOf_nil b : r.classOf (p := []) (c := b) rfl = 1 := by
  apply Quotient.sound
  change Htpy X a a ..
  simpa [loopSetoid, Pi1, Loop, conjugate] using htpy_append_revPath (r.valid b)

theorem classOf_mul {p q : List (X.E × Bool)} {b c d : X.V}
    (hp : IsPath X.src X.tgt p b c) (hq : IsPath X.src X.tgt q c d) :
    r.classOf hp * r.classOf hq = r.classOf (isPath_append_iff.mpr ⟨c, hp, hq⟩) := by
  apply Quotient.sound
  change Htpy X a a ..
  have h := (htpy_revPath_append (r.valid c)).congr_append
    (isPath_append_iff.mpr ⟨b, r.valid b, hp⟩)
    (isPath_append_iff.mpr ⟨d, hq, isPath_revPath (r.valid d)⟩)
  simp_all [loopSetoid, Pi1, Loop, conjugate]

theorem classOf_rev {p : List (X.E × Bool)} {b c : X.V} (hp : IsPath X.src X.tgt p b c) :
    r.classOf (isPath_revPath hp) = (r.classOf hp)⁻¹ := by
  apply Quotient.sound <;> simp_all [conjugate, revPath_append, revPath_revPath]

def edge e := r.classOf (isPath_single (e, true))

theorem germ_classOf e : EdgeLabels.germ r.edge e = r.classOf (isPath_single e) := by
  rcases e with ⟨e, b⟩
  cases b with
  | true => rfl
  | false =>
      exact (r.classOf_rev (isPath_single (e, true))).symm

theorem read_classOf {p : List (X.E × Bool)} {b c : X.V} (hp : IsPath X.src X.tgt p b c) :
    EdgeLabels.read r.edge p = r.classOf hp := by
  induction p generalizing b with
  | nil => cases hp; exact (r.classOf_nil _).symm
  | cons e p ih =>
      obtain ⟨hb, hp⟩ := hp
      subst hb
      rw [EdgeLabels.read_cons, r.germ_classOf, ih]
      exact r.classOf_mul (isPath_single e) hp

theorem edge_rel f : EdgeLabels.read r.edge (X.att f) = 1 := by
  rw [r.read_classOf]
  have h : Htpy X (X.base f) (X.base f) (X.att f) [] :=
    Htpy.of_step ⟨X.att_isLoop f, rfl, Or.inr ⟨[], [], f, by simp, rfl⟩⟩
  exact (r.classOf_htpy (q := []) (X.att_isLoop f) rfl h).trans (r.classOf_nil _)

theorem read_loop p : EdgeLabels.read r.edge p.val = Pi1.mk p := by
  rw [r.read_classOf p.property]
  apply Quotient.sound <;> simp_all [conjugate, r.at_root, revPath_nil]

end RootPaths

end FiniteChains.Comb

namespace FiniteChains.Comb.RegularCoverLabels

variable {D K : Complex2.{u}} {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p)
  (a : DeckAction D Q) (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)

/-! Actual group-valued sheet coordinates of a regular cellular covering. -/

def sectionV v := Classical.choose (hp.surjV v)

theorem sectionV_spec v : p.onV (sectionV p hp v) = v := Classical.choose_spec (hp.surjV v)

def sheet d := Classical.choose
  (hr.simply_transitive (sectionV p hp (p.onV d)) d (sectionV_spec p hp (p.onV d)))

theorem sheet_spec d : a.smulV (sheet p hp a hr d) (sectionV p hp (p.onV d)) = d :=
  (Classical.choose_spec (hr.simply_transitive (sectionV p hp (p.onV d)) d
    (sectionV_spec p hp (p.onV d)))).1

theorem sheet_unique d q
    (hq : a.smulV q (sectionV p hp (p.onV d)) = d) : q = sheet p hp a hr d :=
  (Classical.choose_spec (hr.simply_transitive (sectionV p hp (p.onV d)) d
    (sectionV_spec p hp (p.onV d)))).2 q hq

theorem sheet_deck q d :
    sheet p hp a hr (a.smulV q d) = q * sheet p hp a hr d := by
  symm
  apply sheet_unique
  rw [hr.compat, a.mul_smulV, sheet_spec]

theorem sheet_fibre_injective {d e : D.V} (hf : p.onV d = p.onV e)
    (hs : sheet p hp a hr d = sheet p hp a hr e) : d = e := by
  grind [sheet_spec]

def liftGerm e := Classical.choose
  (exists_unique_liftGerm hp (sectionV p hp (K.src e))
    (eb := (e, true)) (sectionV_spec p hp (K.src e)).symm)

theorem liftGerm_spec e :
    germSrc D.src D.tgt (liftGerm p hp e) = sectionV p hp (K.src e) ∧
      (p.onE (liftGerm p hp e).1, (liftGerm p hp e).2) = (e, true) :=
  (Classical.choose_spec (exists_unique_liftGerm hp (sectionV p hp (K.src e))
    (eb := (e, true)) (sectionV_spec p hp (K.src e)).symm)).1

def liftEdge e := (liftGerm p hp e).1

theorem liftEdge_source e : D.src (liftEdge p hp e) = sectionV p hp (K.src e) := by
  have h := (liftGerm_spec p hp e).1
  have hb := congrArg Prod.snd (liftGerm_spec p hp e).2
  simp_all [liftEdge, germSrc, if_true]

theorem liftEdge_projection e : p.onE (liftEdge p hp e) = e :=
  congrArg Prod.fst (liftGerm_spec p hp e).2

def edge e := sheet p hp a hr (D.tgt (liftEdge p hp e))

include he

theorem lifted_edge_deck e :
    a.smulE (sheet p hp a hr (D.src e)) (liftEdge p hp (p.onE e)) = e := by
  have h := liftGerm_unique hp
    (x := (a.smulE (sheet p hp a hr (D.src e)) (liftEdge p hp (p.onE e)), true))
    (y := (e, true)) (by
      simp [a.src_smul, liftEdge_source, p.src_onE, sheet_spec]) rfl (by
      simp_all [liftEdge_projection])
  exact congrArg Prod.fst h

theorem edge_projection e :
    edge p hp a hr (p.onE e) = (sheet p hp a hr (D.src e))⁻¹ * sheet p hp a hr (D.tgt e) := by
  have h := congrArg (fun e => sheet p hp a hr (D.tgt e)) (lifted_edge_deck p hp a hr he e)
  rw [a.tgt_smul, sheet_deck] at h
  change sheet p hp a hr (D.src e) * edge p hp a hr (p.onE e) =
    sheet p hp a hr (D.tgt e) at h
  rw [← h]
  group

theorem read_projected_path {l : List (D.E × Bool)} {d e : D.V}
    (hl : IsPath D.src D.tgt l d e) :
    EdgeLabels.read (edge p hp a hr) (mapPath p l) =
      (sheet p hp a hr d)⁻¹ * sheet p hp a hr e := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ (sheet p hp a hr) (edge_projection p hp a hr he) hl

theorem edge_rel f : EdgeLabels.read (edge p hp a hr) (K.att f) = 1 := by
  obtain ⟨g, ⟨hg, hb⟩, _⟩ := exists_unique_liftCell hp f
    (sectionV_spec p hp (K.base f)).symm
  have h := read_projected_path p hp a hr he (D.att_isLoop g)
  simp_all [mapPath_att]

end FiniteChains.Comb.RegularCoverLabels

namespace FiniteChains.Comb

variable {D K L : Complex2.{u}}

namespace RootPaths

/-! The upstairs fundamental group embeds in the actual cellular pushout. -/

def relative (i : Hom D L) (hi : Function.Injective i.onV)
    (hD : IsConnected D) (hL : IsConnected L) d₀ : RootPaths L (i.onV d₀) where
  path v := if h : ∃ d, i.onV d = v then
    mapPath i ((choose hD d₀).path h.choose) else (choose hL (i.onV d₀)).path v
  valid v := by
    split
    · rename_i h
      simpa only [h.choose_spec] using isPath_mapPath i ((choose hD d₀).valid h.choose)
    · exact (choose hL (i.onV d₀)).valid v
  at_root := by
    have h : ∃ d, i.onV d = i.onV d₀ := ⟨d₀, rfl⟩
    rw [dif_pos h, hi h.choose_spec, (choose hD d₀).at_root, mapPath_nil]

theorem relative_path i hi
    hD (hL : IsConnected L) (d₀ d : D.V) :
    (relative i hi hD hL d₀).path (i.onV d) = mapPath i ((choose hD d₀).path d) := by
  have h : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
  simp only [relative, dif_pos h, hi h.choose_spec]

theorem relative_edge_core i hi
    hD (hL : IsConnected L) d₀ (ht : Pi1Trivial i) (e : D.E) :
    (relative i hi hD hL d₀).edge (i.onE e) = 1 := by
  apply Quotient.sound
  change Htpy L (i.onV d₀) (i.onV d₀)
    ((relative i hi hD hL d₀).path (L.src (i.onE e)) ++ [(i.onE e, true)] ++
      revPath ((relative i hi hD hL d₀).path (L.tgt (i.onE e)))) []
  rw [i.src_onE, i.tgt_onE, relative_path, relative_path]
  have h := ht d₀ ((choose hD d₀).conjugate [(e, true)] (D.src e) (D.tgt e))
    ((choose hD d₀).conjugate_valid (isPath_single (e, true)))
  simp_all [conjugate, mapPath, revPath, revGerm, List.map_map, Function.comp_def]

end RootPaths

namespace PushoutFundamental

variable (p : Hom D K) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hD : IsConnected D)
  (hL : IsConnected L) (d₀ : D.V) (ht : Pi1Trivial i)

def labels : (pushoutComplex p i hiV hiE).E → Pi1 L (i.onV d₀)
  | Sum.inl _ => 1
  | Sum.inr e => (RootPaths.relative i hiV hD hL d₀).edge e.val

section

include ht

theorem labels_pushE e : labels p i hiV hiE hD hL d₀ (pushE p i e) =
    (RootPaths.relative i hiV hD hL d₀).edge e := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE]
    exact (RootPaths.relative_edge_core i hiV hD hL d₀ ht d).symm
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

theorem read_pushPath l :
    EdgeLabels.read (labels p i hiV hiE hD hL d₀)
      (l.map fun e => (pushE p i e.1, e.2)) =
      EdgeLabels.read (RootPaths.relative i hiV hD hL d₀).edge l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      simp_all [EdgeLabels.read_cons, EdgeLabels.germ, labels_pushE]

theorem labels_rel f :
    EdgeLabels.read (labels p i hiV hiE hD hL d₀) ((pushoutComplex p i hiV hiE).att f) = 1 := by
  cases f with
  | inl f =>
      change EdgeLabels.read (labels p i hiV hiE hD hL d₀)
        ((K.att f).map fun e => (Sum.inl e.1, e.2)) = 1
      have h : ∀ l : List (K.E × Bool), EdgeLabels.read (labels p i hiV hiE hD hL d₀)
          (l.map fun e => (Sum.inl e.1, e.2)) = 1 := by
        intro l
        induction l with
        | nil => rfl
        | cons e l ih => simp_all [EdgeLabels.read_cons, EdgeLabels.germ, labels]
      exact h _
  | inr f =>
      erw [read_pushPath p i hiV hiE hD hL d₀ ht]
      exact (RootPaths.relative i hiV hD hL d₀).edge_rel f.val

end

/-- The actual pushout group retracts onto the group of L. -/
def retraction :
    Pi1 (pushoutComplex p i hiV hiE) ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) →*
      Pi1 L (i.onV d₀) :=
  EdgeLabels.monodromy (labels p i hiV hiE hD hL d₀)
    (labels_rel p i hiV hiE hD hL d₀ ht) _

theorem retraction_leftInverse : Function.LeftInverse
    (retraction p i hiV hiE hiF hD hL d₀ ht)
    (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀)) := by
  intro z
  induction z using Quotient.inductionOn with
  | h l =>
      change EdgeLabels.read (labels p i hiV hiE hD hL d₀)
        (l.val.map fun e => (pushE p i e.1, e.2)) = Pi1.mk l
      rw [read_pushPath p i hiV hiE hD hL d₀ ht]
      exact (RootPaths.relative i hiV hD hL d₀).read_loop l

include hD hL ht in
/-- The factor map is injective for the genuine cellular pushout. -/
theorem pi1_pushoutMap_injective : Function.Injective
    (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀)) :=
  (retraction_leftInverse p i hiV hiE hiF hD hL d₀ ht).injective

end PushoutFundamental

end FiniteChains.Comb

namespace FiniteChains.Comb.EdgeLabels

/-! Actual sheet separation in the universal cover of the descent pushout. -/

variable {X : Complex2.{u}} {G : Type v} [Group G] in
def vertexRead (w : X.E → G) hw a :=
  Quotient.lift (fun p : PathFrom X a => read w p.val) fun _ _ h => read_htpy w hw h

end FiniteChains.Comb.EdgeLabels

namespace FiniteChains.Comb.PushoutSheets

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p)
  (a : DeckAction D Q) (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

def potential v := if h : ∃ d, i.onV d = v then
  RegularCoverLabels.sheet p hp a hr h.choose else 1

include hiV in
theorem potential_core d : potential p hp a hr i (i.onV d) =
    RegularCoverLabels.sheet p hp a hr d := by
  have h : ∃ e, i.onV e = i.onV d := ⟨d, rfl⟩
  simp only [potential, dif_pos h, hiV h.choose_spec]

def labels : (pushoutComplex p i hiV hiE).E → Q
  | Sum.inl e => RegularCoverLabels.edge p hp a hr e
  | Sum.inr e => (potential p hp a hr i (L.src e.val))⁻¹ * potential p hp a hr i (L.tgt e.val)

section

include he

theorem labels_pushE e : labels p hp a hr i hiV hiE (pushE p i e) =
    (potential p hp a hr i (L.src e))⁻¹ * potential p hp a hr i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE]
    change RegularCoverLabels.edge p hp a hr (p.onE d) = _
    simpa [i.src_onE, i.tgt_onE, potential_core p hp a hr i hiV] using RegularCoverLabels.edge_projection p hp a hr he d
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

theorem read_pushPath {l : List (L.E × Bool)} {v w : L.V}
    (hl : IsPath L.src L.tgt l v w) :
    EdgeLabels.read (labels p hp a hr i hiV hiE)
      (mapPath (pushoutMap p i hiV hiE hiF) l) =
      (potential p hp a hr i v)⁻¹ * potential p hp a hr i w := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ (potential p hp a hr i)
    (labels_pushE p hp a hr he i hiV hiE) hl

end

include he hiF in
theorem labels_rel f :
    EdgeLabels.read (labels p hp a hr i hiV hiE) ((pushoutComplex p i hiV hiE).att f) = 1 := by
  cases f with
  | inl f =>
      change EdgeLabels.read _ (mapPath (pushoutInl p i hiV hiE) (K.att f)) = 1
      rw [EdgeLabels.read_mapPath]
      exact RegularCoverLabels.edge_rel p hp a hr he f
  | inr f =>
      have h := read_pushPath p hp a hr he i hiV hiE hiF (L.att_isLoop f.val)
      simp_all [inv_mul_cancel, pushoutComplex, pushoutMap, mapPath, Sum.elim_inr]

include hiV in
/-- An old vertex is determined by its projected vertex together with its
actual deck coordinate. Off-core vertices already retain their labels. -/
theorem pushV_potential_injective {v w : L.V}
    (hv : pushV p i v = pushV p i w)
    (hs : potential p hp a hr i v = potential p hp a hr i w) : v = w := by
  by_cases hvD : ∃ d, i.onV d = v
  · obtain ⟨d, rfl⟩ := hvD
    rw [pushV_of_mem p hiV] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · obtain ⟨e, rfl⟩ := hwD
      rw [pushV_of_mem p hiV] at hv
      rw [potential_core p hp a hr i hiV, potential_core p hp a hr i hiV] at hs
      exact congrArg i.onV (RegularCoverLabels.sheet_fibre_injective p hp a hr
        (Sum.inl.inj hv) hs)
    · simp_all [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩]
  · rw [pushV_of_off p i ⟨v, fun d hd => hvD ⟨d, hd⟩⟩] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · grind [pushV_of_mem]
    · rw [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩] at hv
      grind

theorem read_univLift v₀ v :
    EdgeLabels.vertexRead (labels p hp a hr i hiV hiE)
      (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i v₀)
      (univLiftV v₀ (pushoutMap p i hiV hiE hiF) v) =
      (potential p hp a hr i v₀)⁻¹ * potential p hp a hr i (endV v) := by
  induction v using UV.ind with
  | h l => exact read_pushPath p hp a hr he i hiV hiE hiF l.property

section

include hp hr he

theorem univLift_endpoint_reflect v₀ {v w : UV L v₀}
    (h : univLiftV v₀ (pushoutMap p i hiV hiE hiF) v =
      univLiftV v₀ (pushoutMap p i hiV hiE hiF) w) : endV v = endV w := by
  apply pushV_potential_injective p hp a hr i hiV
  · have hv := congrArg endV h
    simpa only [endV_univLiftV, pushoutMap] using hv
  · have hv := congrArg (EdgeLabels.vertexRead (labels p hp a hr i hiV hiE)
      (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i v₀)) h
    rw [read_univLift p hp a hr he i hiV hiE hiF v₀ v,
      read_univLift p hp a hr he i hiV hiE hiF v₀ w] at hv
    exact mul_left_cancel hv

theorem univLift_vertices_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF)) := by
  intro v w h
  have hv := univLift_endpoint_reflect p hp a hr he i hiV hiE hiF (i.onV d₀) h
  obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive v w hv
  change deckV g v = w at hg
  have hfix : deckV (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀) g)
      (univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF) v) =
      univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF) v := by
    rw [← univLiftV_deckV, hg, h]
  have hgone := PushoutFundamental.pi1_pushoutMap_injective p i hiV hiE hiF hD hL d₀ ht
    ((deckV_free _ _ _ hfix).trans (map_one _).symm)
  simp_all [hgone, deckV_one]

end

/-! The actual L-copy in the universal pushout is injective on all cells. -/

include hp hiV hiE in
theorem pushE_injective_at_source {e f : L.E}
    (hs : L.src e = L.src f) (hf : pushE p i e = pushE p i f) : e = f := by
  by_cases heD : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := heD
    rw [pushE_of_mem p hiE] at hf
    by_cases hfD : ∃ e, i.onE e = f
    · obtain ⟨e, rfl⟩ := hfD
      rw [pushE_of_mem p hiE] at hf
      have hsrc : D.src d = D.src e := hiV (by simp_all [i.src_onE])
      have hproj := Sum.inl.inj hf
      have hh := liftGerm_unique hp (x := (d, true)) (y := (e, true)) rfl hsrc.symm
        (congrArg (fun z => (z, true)) hproj)
      simp_all
    · simp_all [pushE_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩]
  · rw [pushE_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onE d = f
    · grind [pushE_of_mem]
    · rw [pushE_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      grind

include hp hiV hiF in
theorem pushF_injective_at_base {e f : L.F}
    (hs : L.base e = L.base f) (hf : pushF p i e = pushF p i f) : e = f := by
  by_cases heD : ∃ d, i.onF d = e
  · obtain ⟨d, rfl⟩ := heD
    rw [pushF_of_mem p hiF] at hf
    by_cases hfD : ∃ e, i.onF e = f
    · obtain ⟨e, rfl⟩ := hfD
      rw [pushF_of_mem p hiF] at hf
      have hbase : D.base d = D.base e := hiV (by simp_all [i.base_onF])
      have hproj := Sum.inl.inj hf
      have hh := hp.cell.1 (Subtype.ext (Prod.ext hproj hbase))
      exact congrArg i.onF hh
    · simp_all [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩]
  · rw [pushF_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onF d = f
    · grind [pushF_of_mem]
    · rw [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      grind

include hp hr he

theorem univLift_edges_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onE := by
  intro e f h
  have hv :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD hL d₀ ht
      (congrArg (fun e : UE (pushoutComplex p i hiV hiE)
        ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) => e.val.1) h)
  have hs :=
    e.property.symm.trans ((congrArg endV hv).trans f.property)
  have hb := pushE_injective_at_source p hp i hiV hiE hs
    (congrArg (fun e : UE (pushoutComplex p i hiV hiE)
      ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) => e.val.2) h)
  exact Subtype.ext (Prod.ext hv hb)

theorem univLift_faces_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onF := by
  intro e f h
  have hv :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD hL d₀ ht
      (congrArg (fun f : UF (pushoutComplex p i hiV hiE)
        ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) => f.val.1) h)
  have hs :=
    e.property.symm.trans ((congrArg endV hv).trans f.property)
  have hb := pushF_injective_at_base p hp i hiV hiF hs
    (congrArg (fun f : UF (pushoutComplex p i hiV hiE)
      ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀)) => f.val.2) h)
  exact Subtype.ext (Prod.ext hv hb)

end FiniteChains.Comb.PushoutSheets

namespace FiniteChains.Comb

variable {D X : Complex2.{u}} (f : Hom D X) (hV : Function.Injective f.onV)
  (hE : Function.Injective f.onE) (hF : Function.Injective f.onF) (hD : IsAcyclic D)

/-! Genuine copies of the acyclic cover inside the universal cover of
K∪D L, with explicit supported H1 fillings and H2 vanishing. -/

include hV hE hD in
theorem embedded_one_cycle_filling z
    (hs : ∀ e ∉ Set.range f.onE, z e = 0) (hz : bdry1 X z = 0) :
    ∃ y : X.F →₀ ℤ, (∀ g ∉ Set.range f.onF, y g = 0) ∧ bdry2 X y = z := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onE hE z).mpr hs
  change bdry1 X (chain1 f c) = 0 at hz
  have hc : bdry1 D c = 0 := by
    apply Finsupp.mapDomain_injective hV
    change chain0 f (bdry1 D c) = Finsupp.mapDomain f.onV 0
    rw [← bdry1_chain1, hz]
    rfl
  obtain ⟨d, hd⟩ := hD.h1 c hc
  refine ⟨chain2 f d, ?_, ?_⟩
  · intro g hg
    exact Finsupp.mapDomain_notin_range d g hg
  · rw [bdry2_chain2, hd]
    rfl

include hE hF hD in
theorem embedded_two_cycle_zero z
    (hs : ∀ e ∉ Set.range f.onF, z e = 0) (hz : bdry2 X z = 0) : z = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onF hF z).mpr hs
  change bdry2 X (chain2 f c) = 0 at hz
  have hc : bdry2 D c = 0 := by
    apply Finsupp.mapDomain_injective hE
    change chain1 f (bdry2 D c) = Finsupp.mapDomain f.onE 0
    rw [← bdry2_chain2, hz]
    rfl
  have hc0 := hD.h2 (hc.trans (map_zero _).symm)
  rw [hc0, Finsupp.mapDomain_zero]

end FiniteChains.Comb

namespace FiniteChains.Comb.PushoutOldCover

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p)
  (a : DeckAction D Q) (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)

section
variable (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

def oldMap := (pushoutInl p i hiV hiE).comp p

include hiF ht in
theorem oldMap_pi1Trivial : Pi1Trivial (oldMap p i hiV hiE) := by
  change Pi1Trivial ((pushoutInl p i hiV hiE).comp p)
  rw [← pushout_comm p i hiV hiE hiF]
  exact Pi1Trivial.comp_left _ ht

def oldLift :=
  liftHom (d₀ := d₀) hconn
    (oldMap_pi1Trivial p i hiV hiE hiF ht)

theorem oldLift_read d :
    EdgeLabels.vertexRead (PushoutSheets.labels p hp a hr i hiV hiE)
      (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) (Sum.inl (p.onV d₀))
      ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) =
      (RegularCoverLabels.sheet p hp a hr d₀)⁻¹ * RegularCoverLabels.sheet p hp a hr d := by
  change EdgeLabels.read (PushoutSheets.labels p hp a hr i hiV hiE)
    (mapPath (oldMap p i hiV hiE) (cPath hconn d₀ d)) = _
  rw [oldMap, ← mapPath_comp, EdgeLabels.read_mapPath]
  exact RegularCoverLabels.read_projected_path p hp a hr he (cPath_isPath hconn d₀ d)

section

include hp hr he

theorem oldLift_injective_V : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onV := by
  intro d e h
  have hv : p.onV d = p.onV e := by
    have h' := congrArg endV h
    erw [endV_liftV, endV_liftV] at h'
    exact Sum.inl.inj h'
  have hs := congrArg (EdgeLabels.vertexRead (PushoutSheets.labels p hp a hr i hiV hiE)
    (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) (Sum.inl (p.onV d₀))) h
  rw [oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht d,
    oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht e] at hs
  exact RegularCoverLabels.sheet_fibre_injective p hp a hr hv (mul_left_cancel hs)

theorem oldLift_injective_E : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onE := by
  intro e f h
  have hs := oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e : UE (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀)) => e.val.1) h)
  have hp' := Sum.inl.inj
    (congrArg (fun e : UE (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀)) => e.val.2) h)
  have hg := liftGerm_unique hp (x := (e, true)) (y := (f, true)) rfl hs.symm
    (congrArg (fun e => (e, true)) hp')
  exact congrArg Prod.fst hg

theorem oldLift_injective_F : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onF := by
  intro e f h
  have hs := oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e : UF (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀)) => e.val.1) h)
  have hp' := Sum.inl.inj
    (congrArg (fun e : UF (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀)) => e.val.2) h)
  apply hp.cell.1
  exact Subtype.ext (Prod.ext hp' hs)

end

def translatedOldLift g :=
  ((univDeck ..).cellHom g).comp (oldLift p i hiV hiE hiF hconn d₀ ht)

include hp hr he

theorem translatedOldLift_injective_E g :
    Function.Injective (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onE :=
  (deckE_injective g).comp (oldLift_injective_E p hp a hr he i hiV hiE hiF hconn d₀ ht)

theorem translatedOldLift_injective_F g :
    Function.Injective (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF :=
  (deckF_injective g).comp (oldLift_injective_F p hp a hr he i hiV hiE hiF hconn d₀ ht)

end

variable (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hconn : IsConnected D)
  (d₀ : D.V) (ht : Pi1Trivial i)

/-! The actual old copies cover every old cell. -/

theorem translated_projection_V
    g d :
    endV ((translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d) = Sum.inl (p.onV d) := by
  change endV (deckV g (liftV (oldMap p i hiV hiE) hconn d₀ d)) = _
  erw [endV_deckV, endV_liftV]
  rfl

theorem translated_projection_F
    g d :
    ((translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF d).val.2 = Sum.inl (p.onF d) := rfl

section

include hp

theorem old_vertices_covered
    v k
    (hv : endV v = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d = v := by
  obtain ⟨d, hd⟩ := hp.surjV k
  have hend : endV ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) = endV v := by
    erw [hv]
    change endV (liftV (oldMap p i hiV hiE) hconn d₀ d) = Sum.inl k
    erw [endV_liftV]
    exact congrArg Sum.inl hd
  obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive
      ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) v hend
  exact ⟨g, d, hg⟩

theorem old_faces_covered
    f k
    (hf' : f.val.2 = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF d = f := by
  have hv : endV f.val.1 = Sum.inl (K.base k) := by erw [f.property, hf']; rfl
  obtain ⟨g, d, hd⟩ := old_vertices_covered p hp i hiV hiE hiF hconn d₀ ht f.val.1 (K.base k) hv
  have hbase : K.base k = p.onV d := by
    have h := translated_projection_V p i hiV hiE hiF hconn d₀ ht g d
    grind
  obtain ⟨l, ⟨hlp, hl⟩, _⟩ := exists_unique_liftCell hp k hbase
  refine ⟨g, l, Subtype.ext (Prod.ext ?_ ?_)⟩
  · aesop
  · simp_all [translated_projection_F, hf']

end

include hr he hf in
/-- Overlap is an actual deck identification of D, not an arbitrary
identification of chains. -/
theorem copies_identified_of_meet
    (hEconn : IsConnected (pushoutComplex p i hiV hiE))
    g h
    d e
    (hmeet : (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d =
      (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onV e) :
    ∃ q : Q,
      (∀ v, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV v =
        (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onV (a.smulV q v)) ∧
      (∀ l, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onE l =
        (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onE (a.smulE q l)) ∧
      (∀ f, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF f =
        (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onF (a.smulF q f)) := by
  have hpde : p.onV d = p.onV e := by
    have h' := congrArg endV hmeet
    erw [translated_projection_V, translated_projection_V] at h'
    exact Sum.inl.inj h'
  obtain ⟨q, hq, _⟩ := hr.simply_transitive d e hpde
  let F := translatedOldLift p i hiV hiE hiF hconn d₀ ht g
  let G := (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).comp (a.cellHom q)
  have hE : ∀ l, (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onE (F.onE l) =
      (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onE (G.onE l) := by
    intro l
    change Sum.inl (p.onE l) = Sum.inl (p.onE (a.smulE q l))
    erw [he]
  have hF : ∀ l, (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onF (F.onF l) =
      (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onF (G.onF l) := by
    intro l
    change Sum.inl (p.onF l) = Sum.inl (p.onF (a.smulF q l))
    erw [hf]
  have hb : F.onV d = G.onV d := by
    aesop
  have hV := lift_onV_eq (isCovering_univProj hEconn) hconn hE hb
  exact ⟨q, hV, lift_onE_eq (isCovering_univProj hEconn) hE hV,
    lift_onF_eq (isCovering_univProj hEconn) hF hV⟩

end FiniteChains.Comb.PushoutOldCover

namespace FiniteChains.Comb.AcyclicCopies

variable {D X : Complex2.{u}} {G : Type v} (φ : G → Hom D X)
  (hV : ∀ g, Function.Injective (φ g).onV) (hE : ∀ g, Function.Injective (φ g).onE)
  (hF : ∀ g, Function.Injective (φ g).onF) (hD : IsAcyclic D)
  (hmeet : ∀ g h d e, (φ g).onV d = (φ h).onV e →
    Set.range (φ g).onV = Set.range (φ h).onV ∧
    Set.range (φ g).onE = Set.range (φ h).onE ∧
    Set.range (φ g).onF = Set.range (φ h).onF)

/-! Homology of the actual union of embedded acyclic copies. -/

def vertexSet g := Set.range (φ g).onV

def oldEdge e := ∃ g, e ∈ Set.range (φ g).onE

def oldFace f := ∃ g, f ∈ Set.range (φ g).onF

/-- A component label is the literal vertex set of its copy.  This removes
duplicate names for copies without choosing representatives. -/
def label v :=
  {w | ∃ g, v ∈ vertexSet φ g ∧ w ∈ vertexSet φ g}

section

include hmeet

theorem label_on_vertex g d :
    label φ ((φ g).onV d) = vertexSet φ g := by
  ext w
  constructor
  · rintro ⟨h, ⟨e, he⟩, hw⟩
    have hv := (hmeet g h d e he.symm).1
    change w ∈ Set.range (φ g).onV
    rw [hv]
    exact hw
  · intro hw
    exact ⟨g, ⟨d, rfl⟩, hw⟩

theorem label_on_edge g e :
    label φ (X.src ((φ g).onE e)) = vertexSet φ g := by
  rw [(φ g).src_onE]
  exact label_on_vertex φ hmeet g (D.src e)

theorem label_on_face g f :
    label φ (X.base ((φ g).onF f)) = vertexSet φ g := by
  rw [(φ g).base_onF]
  exact label_on_vertex φ hmeet g (D.base f)

theorem edge_range_of_label g e (he : oldEdge φ e)
    (hl : label φ (X.src e) = vertexSet φ g) : e ∈ Set.range (φ g).onE := by
  obtain ⟨h, d, rfl⟩ := he
  have hv :=
    (label_on_edge φ hmeet h d).symm.trans hl
  have hm : (φ h).onV (D.src d) ∈ vertexSet φ g := by
    rw [← hv]
    exact ⟨D.src d, rfl⟩
  obtain ⟨v, hvg⟩ := hm
  grind

theorem face_range_of_label g f (hf : oldFace φ f)
    (hl : label φ (X.base f) = vertexSet φ g) : f ∈ Set.range (φ g).onF := by
  obtain ⟨h, d, rfl⟩ := hf
  have hv :=
    (label_on_face φ hmeet h d).symm.trans hl
  have hm : (φ h).onV (D.base d) ∈ vertexSet φ g := by
    rw [← hv]
    exact ⟨D.base d, rfl⟩
  obtain ⟨v, hvg⟩ := hm
  grind

theorem boundary1_label e (he : oldEdge φ e) v
    (hv : bdry1 X (Finsupp.single e 1) v ≠ 0) :
    label φ v = label φ (X.src e) := by
  obtain ⟨g, d, rfl⟩ := he
  by_cases ht : v = X.tgt ((φ g).onE d)
  · rw [ht, (φ g).tgt_onE, label_on_vertex φ hmeet,
      label_on_edge φ hmeet]
  · by_cases hs : v = X.src ((φ g).onE d) <;> simp_all

theorem boundary2_label f (hf : oldFace φ f) e
    (he : bdry2 X (Finsupp.single f 1) e ≠ 0) :
    label φ (X.src e) = label φ (X.base f) := by
  obtain ⟨g, d, rfl⟩ := hf
  have hm : e ∈ Set.range (φ g).onE := by
    by_contra hn
    apply he
    rw [bdry2_single, one_smul, (φ g).att_onF, pathChain_map]
    exact Finsupp.mapDomain_notin_range (pathChain (D.att d)) e hn
  obtain ⟨l, rfl⟩ := hm
  rw [label_on_edge φ hmeet, label_on_face φ hmeet]

theorem boundary1_filter c
    (hc : ∀ e ∈ c.support, oldEdge φ e) s :
    bdry1 X (c.filter fun e => label φ (X.src e) = s) =
      (bdry1 X c).filter fun v => label φ v = s :=
  supported_label_boundary (bdry1 X) (fun e => label φ (X.src e)) (label φ)
    (oldEdge φ) (boundary1_label φ hmeet) c hc s

theorem boundary2_filter c
    (hc : ∀ f ∈ c.support, oldFace φ f) s :
    bdry2 X (c.filter fun f => label φ (X.base f) = s) =
      (bdry2 X c).filter fun e => label φ (X.src e) = s :=
  supported_label_boundary (bdry2 X) (fun f => label φ (X.base f))
    (fun e => label φ (X.src e)) (oldFace φ) (boundary2_label φ hmeet) c hc s

end

section

include hV hE hD hmeet

/-- The support of every nonzero labelled summand lies in one actual copy. -/
theorem edge_filter_filling c
    (hc : ∀ e ∈ c.support, oldEdge φ e) (hz : bdry1 X c = 0)
    s (hs : s ∈ c.support.image fun e => label φ (X.src e)) :
    ∃ y : X.F →₀ ℤ, (∀ f ∈ y.support, oldFace φ f) ∧
      bdry2 X y = c.filter fun e => label φ (X.src e) = s := by
  obtain ⟨e, he, hes⟩ := Finset.mem_image.mp hs
  obtain ⟨g, d, hd⟩ := hc e he
  have hsg : s = vertexSet φ g := by
    rw [← hes, ← hd]
    exact label_on_edge φ hmeet g d
  have hsupp : ∀ e ∉ Set.range (φ g).onE,
      (c.filter fun e => label φ (X.src e) = s) e = 0 := by
    intro e hn
    by_cases he : c e = 0
    · simp [Finsupp.filter_apply, he]
    · have hold := hc e (Finsupp.mem_support_iff.mpr he)
      have hl : label φ (X.src e) ≠ s := fun hl => hn (edge_range_of_label φ hmeet g e hold (hl.trans hsg))
      simp [hl]
  have hcycle : bdry1 X (c.filter fun e => label φ (X.src e) = s) = 0 := by
    rw [boundary1_filter φ hmeet c hc, hz, Finsupp.filter_zero]
  obtain ⟨y, hy, hb⟩ := embedded_one_cycle_filling (φ g) (hV g) (hE g) hD _ hsupp hcycle
  refine ⟨y, ?_, hb⟩
  intro f hf
  refine ⟨g, ?_⟩
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hf) (hy f hn)

/-- Exact H1 filling in the union. The family of copies can be arbitrary;
only the finitely many labels met by the given chain are summed. -/
theorem one_cycle_filling c
    (hc : ∀ e ∈ c.support, oldEdge φ e) (hz : bdry1 X c = 0) :
    ∃ y : X.F →₀ ℤ, (∀ f ∈ y.support, oldFace φ f) ∧ bdry2 X y = c := by
  let S := c.support.image fun e => label φ (X.src e)
  choose y hy hb using fun s : {s : Set X.V // s ∈ S} =>
    edge_filter_filling φ hV hE hD hmeet c hc hz s.1 s.2
  refine ⟨∑ s : {s : Set X.V // s ∈ S}, y s, ?_, ?_⟩
  · intro f hf
    by_contra hn
    have hz' : (∑ s : {s : Set X.V // s ∈ S}, y s) f = 0 := by
      simp only [Finsupp.finset_sum_apply]
      apply Finset.sum_eq_zero
      intro s _
      by_contra hs
      exact hn (hy s f (Finsupp.mem_support_iff.mpr hs))
    exact (Finsupp.mem_support_iff.mp hf) hz'
  · rw [map_sum]
    simp_rw [hb]
    exact (Finset.sum_coe_sort S fun s : Set X.V =>
      c.filter fun e => label φ (X.src e) = s).trans
        (finsupp_sum_label_filters (fun e => label φ (X.src e)) c)

end

include hE hF hD hmeet in
/-- H2 vanishes in the same actual union, coefficient by coefficient. -/
theorem two_cycle_zero c
    (hc : ∀ f ∈ c.support, oldFace φ f) (hz : bdry2 X c = 0) : c = 0 := by
  ext f
  by_cases hf : c f = 0
  · exact hf
  · obtain ⟨g, d, hd⟩ := hc f (Finsupp.mem_support_iff.mpr hf)
    let c' := c.filter fun f => label φ (X.base f) = vertexSet φ g
    have hsupp : ∀ f ∉ Set.range (φ g).onF, c' f = 0 := by
      intro f hn
      by_cases hf : c f = 0
      · simp [c', Finsupp.filter_apply, hf]
      · have hold := hc f (Finsupp.mem_support_iff.mpr hf)
        have hl : label φ (X.base f) ≠ vertexSet φ g :=
          fun hl => hn (face_range_of_label φ hmeet g f hold hl)
        simp [c', hl]
    have hcycle : bdry2 X c' = 0 := by
      rw [show c' = c.filter fun f => label φ (X.base f) = vertexSet φ g from rfl,
        boundary2_filter φ hmeet c hc, hz, Finsupp.filter_zero]
    have hc' := embedded_two_cycle_zero (φ g) (hE g) (hF g) hD c' hsupp hcycle
    have hl : label φ (X.base f) = vertexSet φ g := by
      rw [← hd]
      exact label_on_face φ hmeet g d
    have hcoeff := congrArg (fun z : X.F →₀ ℤ => z f) hc'
    simpa [c', Finsupp.filter_apply, hl] using hcoeff

end FiniteChains.Comb.AcyclicCopies

namespace FiniteChains.Comb.PushoutOldCover

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p)
  (a : DeckAction D Q) (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hconn : IsConnected D)
  (d₀ : D.V) (ht : Pi1Trivial i) (hEconn : IsConnected (pushoutComplex p i hiV hiE))

/-! Actual global homology of the inverse image of K in the universal
cover of K ∪ D L. -/

include hr he hf hEconn in
theorem copy_ranges_eq_of_meet
    g h d e
    (hmeet : (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d =
      (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onV e) :
    Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV =
      Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onV ∧
    Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onE =
      Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onE ∧
    Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF =
      Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onF := by
  obtain ⟨q, hV, hE, hF⟩ :=
    copies_identified_of_meet p a hr he hf i hiV hiE hiF hconn d₀ ht hEconn g h d e hmeet
  refine ⟨?_, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨a.smulV q d, (hV d).symm⟩
    · rintro ⟨d, rfl⟩
      refine ⟨a.smulV q⁻¹ d, ?_⟩
      simpa only [← a.mul_smulV, mul_inv_cancel, a.one_smulV] using hV (a.smulV q⁻¹ d)
  · ext e
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨a.smulE q d, (hE d).symm⟩
    · rintro ⟨d, rfl⟩
      refine ⟨a.smulE q⁻¹ d, ?_⟩
      simpa only [← a.mul_smulE, mul_inv_cancel, a.one_smulE] using hE (a.smulE q⁻¹ d)
  · ext f
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨a.smulF q d, (hF d).symm⟩
    · rintro ⟨d, rfl⟩
      refine ⟨a.smulF q⁻¹ d, ?_⟩
      simpa only [← a.mul_smulF, mul_inv_cancel, a.one_smulF] using hF (a.smulF q⁻¹ d)

include hp hr he hf hiF hconn ht hEconn in
theorem old_two_cycle_zero (hD : IsAcyclic D)
    z
    (hs : ∀ f ∈ z.support, ∃ k : K.F, f.val.2 = Sum.inl k)
    (hz : bdry2 (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) z = 0) : z = 0 := by
  let φ := translatedOldLift p i hiV hiE hiF hconn d₀ ht
  have hs' : ∀ f ∈ z.support, AcyclicCopies.oldFace φ f := by
    intro f hf'
    obtain ⟨k, hk⟩ := hs f hf'
    obtain ⟨g, d, hd⟩ := old_faces_covered p hp i hiV hiE hiF hconn d₀ ht f k hk
    exact ⟨g, d, hd⟩
  exact AcyclicCopies.two_cycle_zero φ
    (translatedOldLift_injective_E p hp a hr he i hiV hiE hiF hconn d₀ ht)
    (translatedOldLift_injective_F p hp a hr he i hiV hiE hiF hconn d₀ ht)
    hD (copy_ranges_eq_of_meet p a hr he hf i hiV hiE hiF hconn d₀ ht hEconn) z hs' hz

end FiniteChains.Comb.PushoutOldCover

namespace FiniteChains.Comb.AcyclicLiftedSubcomplex

variable {D X : Complex2.{u}} (i : Hom D X) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)
  (hX : IsConnected X)

/-! The inverse image of an acyclic subcomplex whose fundamental group is
killed has vanishing H1 and H2 in an actual universal cover. -/

def lift := liftHom (d₀ := d₀) hconn ht

def copy g :=
  ((univDeck X (i.onV d₀)).cellHom g).comp (lift i hconn d₀ ht)

theorem projection_V g d :
    endV ((copy i hconn d₀ ht g).onV d) = i.onV d := by
  change endV (deckV g (liftV i hconn d₀ d)) = _
  simp

include hiV in
theorem copy_injective_V g :
    Function.Injective (copy i hconn d₀ ht g).onV := by
  intro d e h
  grind [projection_V]

include hiE in
theorem copy_injective_E g :
    Function.Injective (copy i hconn d₀ ht g).onE := fun d e h => hiE (congrArg (fun e : UE X (i.onV d₀) => e.val.2) h)

include hiV hX in
theorem copy_ranges_eq_of_meet g h d e
    (hm : (copy i hconn d₀ ht g).onV d = (copy i hconn d₀ ht h).onV e) :
    Set.range (copy i hconn d₀ ht g).onV = Set.range (copy i hconn d₀ ht h).onV ∧
    Set.range (copy i hconn d₀ ht g).onE = Set.range (copy i hconn d₀ ht h).onE ∧
    Set.range (copy i hconn d₀ ht g).onF = Set.range (copy i hconn d₀ ht h).onF := by
  have hde : d = e := by
    grind [projection_V]
  subst e
  have hE : ∀ e, (univProj X (i.onV d₀)).onE ((copy i hconn d₀ ht g).onE e) =
      (univProj X (i.onV d₀)).onE ((copy i hconn d₀ ht h).onE e) := fun _ => rfl
  have hF : ∀ f, (univProj X (i.onV d₀)).onF ((copy i hconn d₀ ht g).onF f) =
      (univProj X (i.onV d₀)).onF ((copy i hconn d₀ ht h).onF f) := fun _ => rfl
  have hV := lift_onV_eq (isCovering_univProj hX) hconn hE hm
  exact ⟨congrArg Set.range (funext hV),
    congrArg Set.range (funext (lift_onE_eq (isCovering_univProj hX) hE hV)),
    congrArg Set.range (funext (lift_onF_eq (isCovering_univProj hX) hF hV))⟩

theorem vertices_covered v d (hv : endV v = i.onV d) :
    ∃ g, (copy i hconn d₀ ht g).onV d = v := by
  have hend : endV ((lift i hconn d₀ ht).onV d) = endV v := by
    rw [hv]
    exact endV_liftV hconn d
  obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive
    ((lift i hconn d₀ ht).onV d) v hend
  exact ⟨g, hg⟩

theorem edges_covered e d (he : e.val.2 = i.onE d) :
    ∃ g, (copy i hconn d₀ ht g).onE d = e := by
  have hv : endV e.val.1 = i.onV (D.src d) := by
    simp_all [e.property, i.src_onE]
  obtain ⟨g, hg⟩ := vertices_covered i hconn d₀ ht e.val.1 (D.src d) hv
  refine ⟨g, Subtype.ext (Prod.ext ?_ he.symm)⟩
  assumption

include hiV hiE hconn ht hX in
theorem one_cycle_filling (hD : IsAcyclic D) z
    (hs : ∀ e ∈ z.support, e.val.2 ∈ Set.range i.onE) (hz : bdry1 (uCover X (i.onV d₀)) z = 0) :
    ∃ y : UF X (i.onV d₀) →₀ ℤ,
      (∀ f ∈ y.support, f.val.2 ∈ Set.range i.onF) ∧ bdry2 (uCover X (i.onV d₀)) y = z := by
  have hs' : ∀ e ∈ z.support, AcyclicCopies.oldEdge (copy i hconn d₀ ht) e := by
    intro e he
    obtain ⟨d, hd⟩ := hs e he
    obtain ⟨g, hg⟩ := edges_covered i hconn d₀ ht e d hd.symm
    exact ⟨g, d, hg⟩
  obtain ⟨y, hy, hb⟩ := AcyclicCopies.one_cycle_filling (copy i hconn d₀ ht)
    (copy_injective_V i hiV hconn d₀ ht) (copy_injective_E i hiE hconn d₀ ht) hD
    (copy_ranges_eq_of_meet i hiV hconn d₀ ht hX) z hs' hz
  refine ⟨y, ?_, hb⟩
  intro f hf
  obtain ⟨g, d, rfl⟩ := hy f hf
  exact ⟨d, rfl⟩

end FiniteChains.Comb.AcyclicLiftedSubcomplex

namespace FiniteChains.Comb.PushoutRelativeCopies

variable {D K L : Complex2.{u}}

section
variable (p : Hom D K) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (a : L.V)

/-! Outside K every lifted cell has exactly one L-cell label. -/

abbrev target := pushoutComplex p i hiV hiE

abbrev root := (pushoutMap p i hiV hiE hiF).onV a

def oldEdge (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a)) :=
  ∃ k : K.E, e.val.2 = Sum.inl k

def oldFace (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a)) :=
  ∃ k : K.F, t.val.2 = Sum.inl k

def edgeLabel (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a)) :=
  match e.val.2 with
  | Sum.inl _ => ∅
  | Sum.inr l => UniversalCopy.label (pushoutMap p i hiV hiE hiF) a (e.val.1, L.src l.val)

def faceLabel (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a)) :=
  match t.val.2 with
  | Sum.inl _ => ∅
  | Sum.inr l => UniversalCopy.label (pushoutMap p i hiV hiE hiF) a (t.val.1, L.base l.val)

theorem oldEdge_map_iff g e :
    oldEdge p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e) ↔
      e.val.2 ∈ Set.range i.onE := by
  change (∃ k, pushE p i e.val.2 = Sum.inl k) ↔ _
  unfold pushE
  split <;> simp_all [Set.mem_range]

theorem oldFace_map_iff g t :
    oldFace p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t) ↔
      t.val.2 ∈ Set.range i.onF := by
  change (∃ k, pushF p i t.val.2 = Sum.inl k) ↔ _
  unfold pushF
  split <;> simp_all [Set.mem_range]

theorem edgeLabel_on_copy (hT : IsConnected (target p i hiV hiE))
    g e
    (he : ¬ oldEdge p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e)) :
    edgeLabel p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e) =
        UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  have hn := fun d hd =>
    he ((oldEdge_map_iff p i hiV hiE hiF a g e).mpr ⟨d, hd⟩)
  have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e).val.2 =
      Sum.inr (⟨e.val.2, hn⟩ : OffE i) := pushE_of_off p i ⟨e.val.2, hn⟩
  unfold edgeLabel
  rw [hp']
  change UniversalCopy.label _ a
    ((UniversalCopy.map _ a g).onV e.val.1, L.src e.val.2) = _
  rw [← e.property]
  exact UniversalCopy.label_on_pair _ a hT g e.val.1

theorem faceLabel_on_copy (hT : IsConnected (target p i hiV hiE))
    g t
    (ht : ¬ oldFace p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t)) :
    faceLabel p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t) =
        UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  have hn := fun d hd =>
    ht ((oldFace_map_iff p i hiV hiE hiF a g t).mpr ⟨d, hd⟩)
  have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t).val.2 =
      Sum.inr (⟨t.val.2, hn⟩ : OffF i) := pushF_of_off p i ⟨t.val.2, hn⟩
  unfold faceLabel
  rw [hp']
  change UniversalCopy.label _ a
    ((UniversalCopy.map _ a g).onV t.val.1, L.base t.val.2) = _
  rw [← t.property]
  exact UniversalCopy.label_on_pair _ a hT g t.val.1

theorem old_face_boundary_old t
    (ht : oldFace p i hiV hiE hiF a t)
    e
    (he : ¬ oldEdge p i hiV hiE hiF a e) :
    bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a)) (Finsupp.single t 1) e = 0 := by
  obtain ⟨k, hk⟩ := ht
  have hb : endV t.val.1 = (pushoutInl p i hiV hiE).onV (K.base k) := by
    rw [t.property, hk]
    rfl
  obtain ⟨φ, hV, hE, hF, hbase⟩ :=
    exists_lift_univCover (pushoutInl p i hiV hiE) (K.base k) t.val.1 hb
  let k' : UF K (K.base k) := ⟨(UV.base K (K.base k), k), rfl⟩
  have hkt : φ.onF k' = t := by
    apply Subtype.ext
    apply Prod.ext
    · exact (φ.base_onF k').trans hbase
    · exact (hF k').trans hk.symm
  have hnot : e ∉ Set.range φ.onE := by
    rintro ⟨d, rfl⟩
    exact he ⟨d.val.2, hE d⟩
  have hb' := bdry2_chain2 φ (Finsupp.single k' 1)
  have hs : chain2 φ (Finsupp.single k' 1) = Finsupp.single t 1 := by
    change Finsupp.mapDomain φ.onF (Finsupp.single k' 1) = _
    rw [Finsupp.mapDomain_single, hkt]
  rw [← hs, hb']
  exact Finsupp.mapDomain_notin_range _ e hnot

def relativeBoundary :
    (UF (target p i hiV hiE) (root p i hiV hiE hiF a) →₀ ℤ) →ₗ[ℤ]
      (UE (target p i hiV hiE) (root p i hiV hiE hiF a) →₀ ℤ) where
  toFun c := (bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a)) c).filter
    fun e => ¬ oldEdge p i hiV hiE hiF a e
  map_add' c d := by simp
  map_smul' n c := by simp

theorem relative_boundary_label (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t
    e
    (he : relativeBoundary p i hiV hiE hiF a (Finsupp.single t 1) e ≠ 0) :
    edgeLabel p i hiV hiE hiF a e = faceLabel p i hiV hiE hiF a t := by
  have heoff : ¬ oldEdge p i hiV hiE hiF a e := by
    intro heold
    apply he
    simp [relativeBoundary, heold]
  have hb : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a))
      (Finsupp.single t 1) e ≠ 0 := by
    erw [Finsupp.filter_apply, if_pos heoff] at he
    exact he
  have htoff := fun ht =>
    hb (old_face_boundary_old p i hiV hiE hiF a t ht e heoff)
  obtain ⟨l, hl⟩ : ∃ l : OffF i, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => exact False.elim (htoff ⟨k, hh⟩)
    | inr l => exact ⟨l, rfl⟩
  have hlf : t.val.2 = (pushoutMap p i hiV hiE hiF).onF l.val := by
    rw [hl]
    exact (pushF_of_off p i l).symm
  obtain ⟨g, x, hx, _⟩ := UniversalCopy.faces_covered (pushoutMap p i hiV hiE hiF) a hL t l.val hlf
  have hmem : e ∈ Set.range (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE := by
    by_contra hn
    apply hb
    rw [← hx, bdry2_single, one_smul,
      (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).att_onF, pathChain_map]
    exact Finsupp.mapDomain_notin_range _ e hn
  obtain ⟨y, hy⟩ := hmem
  have hyoff : ¬ oldEdge p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE y) := by rwa [hy]
  have hxoff : ¬ oldFace p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF x) := by rwa [hx]
  rw [← hy, edgeLabel_on_copy p i hiV hiE hiF a hT g y hyoff,
    ← hx, faceLabel_on_copy p i hiV hiE hiF a hT g x hxoff]

theorem relative_boundary_filter (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    c
    s :
    relativeBoundary p i hiV hiE hiF a
      (c.filter fun t => faceLabel p i hiV hiE hiF a t = s) =
    (relativeBoundary p i hiV hiE hiF a c).filter
      fun e => edgeLabel p i hiV hiE hiF a e = s :=
  supported_label_boundary (relativeBoundary p i hiV hiE hiF a)
    (faceLabel p i hiV hiE hiF a) (edgeLabel p i hiV hiE hiF a) (fun _ => True)
    (fun t _ e => relative_boundary_label p i hiV hiE hiF a hT hL t e) c (fun _ _ => trivial) s

theorem faceLabel_empty_of_old
    t
    (ht : oldFace p i hiV hiE hiF a t) : faceLabel p i hiV hiE hiF a t = ∅ := by
  obtain ⟨k, hk⟩ := ht
  simp_all [faceLabel]

theorem faceLabel_of_not_old (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t
    (ht : ¬ oldFace p i hiV hiE hiF a t) :
    ∃ g, faceLabel p i hiV hiE hiF a t =
      UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  obtain ⟨l, hl⟩ : ∃ l : OffF i, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => exact False.elim (ht ⟨k, hh⟩)
    | inr l => simp
  have hlf :=
    hl.trans (pushF_of_off p i l).symm
  obtain ⟨g, x, hx, _⟩ := UniversalCopy.faces_covered (pushoutMap p i hiV hiE hiF) a hL t l.val hlf
  refine ⟨g, ?_⟩
  rw [← hx]
  apply faceLabel_on_copy p i hiV hiE hiF a hT
  rwa [hx]

theorem faceLabel_empty_iff (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t :
    faceLabel p i hiV hiE hiF a t = ∅ ↔ oldFace p i hiV hiE hiF a t := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨g, hg⟩ := faceLabel_of_not_old p i hiV hiE hiF a hT hL t hn
    have hn' := UniversalCopy.vertices_nonempty (pushoutMap p i hiV hiE hiF) a g
    simp_all
  · exact faceLabel_empty_of_old p i hiV hiE hiF a t

theorem face_range_of_label (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    g
    t
    (hl : faceLabel p i hiV hiE hiF a t =
      UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g) :
    t ∈ Set.range (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF := by
  have htoff : ¬ oldFace p i hiV hiE hiF a t := by
    intro ht
    have hh := faceLabel_empty_of_old p i hiV hiE hiF a t ht
    rw [hl] at hh
    have hn := UniversalCopy.vertices_nonempty (pushoutMap p i hiV hiE hiF) a g
    simp_all
  obtain ⟨l, he⟩ : ∃ l : OffF i, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => exact False.elim (htoff ⟨k, hh⟩)
    | inr l => simp
  apply UniversalCopy.face_range_of_label (pushoutMap p i hiV hiE hiF) a hT hL g t l.val
  · exact he.trans (pushF_of_off p i l).symm
  · simp_all [faceLabel]

end

variable {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q)
  (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hDconn : IsConnected D)
  (hL : IsConnected L) (d₀ : D.V) (ht : Pi1Trivial i) (hD : IsAcyclic D)
  (hT : IsConnected (target p i hiV hiE))

/-! Actual regular-cover descent in degree two. -/

def oldFaceChains : Submodule ℤ
    (UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ) where
  carrier := {c | ∀ f, ¬ oldFace p i hiV hiE hiF (i.onV d₀) f → c f = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hc hd f hf := by simp_all [Finsupp.add_apply, add_zero]
  smul_mem' n c hc f hf := by simp_all [Finsupp.smul_apply, smul_zero]

include hp hr he hf hDconn ht hD hT in
theorem oldFaceChains_cycle_zero
    c
    (hc : c ∈ oldFaceChains p i hiV hiE hiF d₀)
    (hz : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0) : c = 0 := by
  have hzero : ∀ z : UF (target p i hiV hiE)
      (pushV p i (i.onV d₀)) →₀ ℤ,
      (∀ f ∈ z.support, ∃ k : K.F, f.val.2 = Sum.inl k) →
        bdry2 (uCover (target p i hiV hiE) (pushV p i (i.onV d₀))) z = 0 → z = 0 := by
    rw [pushV_of_mem p hiV]
    exact PushoutOldCover.old_two_cycle_zero p hp a hr he hf i hiV hiE hiF
      hDconn d₀ ht hT hD
  apply hzero c _ hz
  intro f hf'
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hf') (hc f hn)

include hp hr he hDconn hL ht hD hT in
theorem copy_filter_completion
    c
    (hc : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0)
    g :
    ∃ z : UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ,
      z ∈ Pi2FromSub (pushoutMap p i hiV hiE hiF) (root p i hiV hiE hiF (i.onV d₀)) ∧
      bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) z = 0 ∧
      c.filter (fun f => faceLabel p i hiV hiE hiF (i.onV d₀) f =
        UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) (i.onV d₀) g) - z ∈
          oldFaceChains p i hiV hiE hiF d₀ := by
  let φ := UniversalCopy.map (pushoutMap p i hiV hiE hiF) (i.onV d₀) g
  let φ2 : (UF L (i.onV d₀) →₀ ℤ) →ₗ[ℤ]
      (UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ) := chain2 φ
  let s := UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) (i.onV d₀) g
  let d := c.filter (fun f => faceLabel p i hiV hiE hiF (i.onV d₀) f = s)
  have hφE : Function.Injective φ.onE := UniversalCopy.map_injective_E
    (pushoutMap p i hiV hiE hiF) (i.onV d₀)
    (PushoutSheets.univLift_edges_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht) g
  have hφF : Function.Injective φ.onF := UniversalCopy.map_injective_F
    (pushoutMap p i hiV hiE hiF) (i.onV d₀)
    (PushoutSheets.univLift_faces_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht) g
  have hd : ∀ f ∉ Set.range φ.onF, d f = 0 := by
    intro f hf'
    have hn : faceLabel p i hiV hiE hiF (i.onV d₀) f ≠ s := fun hl =>
      hf' (face_range_of_label p i hiV hiE hiF (i.onV d₀) hT hL g f hl)
    simp [d, hn]
  obtain ⟨b, hb⟩ := (Finsupp.mem_range_mapDomain_iff φ.onF hφF d).mpr hd
  change UF L (i.onV d₀) →₀ ℤ at b
  have hb' : φ2 b = d := hb
  have hdr : relativeBoundary p i hiV hiE hiF (i.onV d₀) d = 0 := by
    rw [show d = c.filter (fun f => faceLabel p i hiV hiE hiF (i.onV d₀) f = s) from rfl,
      relative_boundary_filter p i hiV hiE hiF (i.onV d₀) hT hL]
    have hcr : relativeBoundary p i hiV hiE hiF (i.onV d₀) c = 0 := by
      change (bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c).filter _ = 0
      rw [hc, Finsupp.filter_zero]
    rw [hcr, Finsupp.filter_zero]
  have hbs : ∀ e ∈ (Comb.bdry2 (uCover L (i.onV d₀)) b).support, e.val.2 ∈ Set.range i.onE := by
    intro e he'
    by_contra hn
    have hnot :=
      fun hh => hn ((oldEdge_map_iff p i hiV hiE hiF (i.onV d₀) g e).mp hh)
    have hcoeff : Comb.bdry2 (uCover L (i.onV d₀)) b e = 0 := by
      have hh := congrArg (fun z => z (φ.onE e)) hdr
      have hbd : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) d =
          chain1 φ (bdry2 (uCover L (i.onV d₀)) b) := by
        exact (congrArg (bdry2 (uCover (target p i hiV hiE)
          (root p i hiV hiE hiF (i.onV d₀)))) hb'.symm).trans (bdry2_chain2 φ b)
      change ((bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) d).filter
        (fun e => ¬ oldEdge p i hiV hiE hiF (i.onV d₀) e))
        (φ.onE e) = 0 at hh
      rw [Finsupp.filter_apply, if_pos hnot, hbd] at hh
      exact (Finsupp.mapDomain_apply_of_injective hφE _ e).symm.trans hh
    exact (Finsupp.mem_support_iff.mp he') hcoeff
  obtain ⟨w, hw, hwb⟩ := AcyclicLiftedSubcomplex.one_cycle_filling i hiV hiE hDconn d₀ ht hL hD
    (bdry2 (uCover L (i.onV d₀)) b) hbs (bdry1_bdry2 (X := uCover L (i.onV d₀)) b)
  have hcycle : bdry2 (uCover L (i.onV d₀)) (b - w) = 0 := by rw [map_sub, hwb, sub_self]
  refine ⟨φ2 (b - w), UniversalCopy.cycle_image_mem
    (pushoutMap p i hiV hiE hiF) (i.onV d₀) g (b - w) hcycle, ?_, ?_⟩
  · change bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)))
      (chain2 φ (b - w)) = 0
    rw [bdry2_chain2, hcycle, map_zero]
  · have heq : d - φ2 (b - w) = φ2 w := by rw [map_sub, hb']; abel
    change d - φ2 (b - w) ∈ oldFaceChains p i hiV hiE hiF d₀
    rw [heq]
    intro f hf'
    by_contra hn
    have hm : f ∈ (Finsupp.mapDomain φ.onF w).support := Finsupp.mem_support_iff.mpr hn
    obtain ⟨t, ht', htf⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    apply hf'
    rw [← htf]
    exact (oldFace_map_iff p i hiV hiE hiF (i.onV d₀) g t).mpr (hw t ht')

include hp hr he hf hDconn hL ht hD hT in
/-- The actual finite-support spherical generation statement at the core
base point. No `Pi2GeneratedByUpstairs` or exactness input remains. -/
theorem cycle_mem_span_at_core
    (c : UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ)
    (hc : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0) :
    c ∈ Submodule.span ℤ
      (Pi2FromSub (pushoutMap p i hiV hiE hiF) (root p i hiV hiE hiF (i.onV d₀))) := by
  let label := faceLabel p i hiV hiE hiF (i.onV d₀)
  let S := c.support.image label
  let W := oldFaceChains p i hiV hiE hiF d₀
  let P : Submodule ℤ (UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ) := Submodule.span ℤ
    (Pi2FromSub (pushoutMap p i hiV hiE hiF) (root p i hiV hiE hiF (i.onV d₀)))
  have hpiece (s : {s // s ∈ S}) :
      ∃ z, z ∈ P ∧ bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) z = 0 ∧
        c.filter (fun f => label f = s.val) - z ∈ W := by
    by_cases hs : s.val = ∅
    · refine ⟨0, P.zero_mem, map_zero _, ?_⟩
      rw [sub_zero]
      intro f hf'
      have hn : label f ≠ s.val := by
        rw [hs]
        exact fun hh => hf' ((faceLabel_empty_iff p i hiV hiE hiF (i.onV d₀) hT hL f).mp hh)
      simp [hn]
    · obtain ⟨f, hf', hfs⟩ := Finset.mem_image.mp s.property
      have hfoff : ¬ oldFace p i hiV hiE hiF (i.onV d₀) f := fun hh => hs (hfs.symm.trans (faceLabel_empty_of_old p i hiV hiE hiF (i.onV d₀) f hh))
      obtain ⟨g, hg⟩ := faceLabel_of_not_old p i hiV hiE hiF (i.onV d₀) hT hL f hfoff
      obtain ⟨z, hz, hzc, hzd⟩ := copy_filter_completion p hp a hr he i hiV hiE hiF
        hDconn hL d₀ ht hD hT c hc g
      refine ⟨z, Submodule.subset_span hz, hzc, ?_⟩
      have hsg :=
        hfs.symm.trans hg
      simpa only [hsg] using hzd
  choose z hz hzc hzd using hpiece
  let zsum := ∑ s : {s // s ∈ S}, z s
  have hzp : zsum ∈ P := P.sum_mem fun s _ => hz s
  have hzb : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) zsum = 0 := by
    simp only [zsum, map_sum, hzc, Finset.sum_const_zero]
  have hdiff : c - zsum ∈ W := by
    have hh := W.sum_mem fun s (_ : s ∈ (Finset.univ : Finset {s // s ∈ S})) => hzd s
    rw [Finset.sum_sub_distrib] at hh
    have hsum : (∑ s : {s // s ∈ S}, c.filter fun f => label f = s.val) = c := by
      exact (Finset.sum_coe_sort S fun s => c.filter fun f => label f = s).trans
        (finsupp_sum_label_filters label c)
    rw [hsum] at hh
    exact hh
  have hzero := oldFaceChains_cycle_zero p hp a hr he hf i hiV hiE hiF
    hDconn d₀ ht hD hT _ hdiff (by rw [map_sub, hc, hzb, sub_self])
  rw [sub_eq_zero.mp hzero]
  exact hzp

end FiniteChains.Comb.PushoutRelativeCopies
