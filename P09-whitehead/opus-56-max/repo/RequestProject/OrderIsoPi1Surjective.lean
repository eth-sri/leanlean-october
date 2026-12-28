module

public import RequestProject.OrderComplexPi1Transfer
public import RequestProject.FreshLoopTreeStrictness
public import RequestProject.BlockFamilyB1Finsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb.RelativeTreeExtension
open SpanningTree
open scoped Classical
/-! Undo a spanning-tree collapse relative to the original complex.
New generators are actual loops at the original tree root. An old
non-tree generator is read as its edge prefixed and suffixed by tree
paths. Original vertices, edges and two-cells are retained literally.
 -/

variable {D : Complex2} (T : SpanningTree D) {Z S : Type}

def source : D.E ⊕ Z → D.V := Sum.elim D.src (fun _ => T.root)
def target : D.E ⊕ Z → D.V := Sum.elim D.tgt (fun _ => T.root)

def loopGraph : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := PEmpty
  src := source T
  tgt := target T
  base := PEmpty.elim
  att := PEmpty.elim
  att_isLoop f := PEmpty.elim f

def oldPath (l : List (D.E × Bool)) : List ((D.E ⊕ Z) × Bool) :=
  l.map (fun e => (Sum.inl e.1, e.2))

theorem oldPath_isPath {l : List (D.E × Bool)} {a b : D.V}
    (hl : IsPath D.src D.tgt l a b) :
    IsPath (source T) (target T) (oldPath (Z := Z) l) a b :=
  FiniteChains.Comb.isPath_map  
      (fun x  => x)
    Sum.inl (fun _ => rfl) (fun _ => rfl) hl

def generatorLoop : NonTree T ⊕ Z → List ((D.E ⊕ Z) × Bool)
  | Sum.inl e => oldPath (conjPath T [(e.val, true)] (D.src e.val) (D.tgt e.val))
  | Sum.inr z => [(Sum.inr z, true)]

theorem generatorLoop_isPath (a : NonTree T ⊕ Z) :
    IsPath (source T) (target T) (generatorLoop T a) T.root T.root := by
  cases a with
  | inl e => exact oldPath_isPath T (conjPath_isLoop T (isPath_single (e.val, true)))
  | inr z => exact ⟨rfl, rfl⟩

def signedLoop (e : (NonTree T ⊕ Z) × Bool) : List ((D.E ⊕ Z) × Bool) :=
  if e.2 then generatorLoop T e.1 else revPath (X := loopGraph (Z := Z) T) (generatorLoop T e.1)

def readWord (l : List ((NonTree T ⊕ Z) × Bool)) : List ((D.E ⊕ Z) × Bool) :=
  l.flatMap (signedLoop T)

theorem readWord_isPath (l : List ((NonTree T ⊕ Z) × Bool)) :
    IsPath (source T) (target T) (readWord T l) T.root T.root := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (by
    rcases a with ⟨a, b⟩
    cases b
    · exact isPath_revPath (X := loopGraph  T) (generatorLoop_isPath T a)
    · exact generatorLoop_isPath T a : IsPath (source T) (target T) (signedLoop T a) T.root T.root).append ih

variable (extra : S → FreeGroup (NonTree T ⊕ Z))

def complex : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := D.F ⊕ S
  src := source T
  tgt := target T
  base := Sum.elim D.base (fun _ => T.root)
  att := Sum.elim (fun f => oldPath (D.att f)) (fun s => readWord T (extra s).toWord)
  att_isLoop := by
    intro f
    cases f with
    | inl f => exact oldPath_isPath T (D.att_isLoop f)
    | inr s => grind [readWord_isPath]

def oldInclusion : Hom D (complex T extra) where
  onV := id
  onE := Sum.inl
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

def tree : SpanningTree (complex T extra) where
  root := T.root
  ht := T.ht
  isTree := Sum.elim T.isTree (fun _ => False)
  up a ha := (Sum.inl (T.up a ha).1, (T.up a ha).2)
  ht_root := T.ht_root
  ht_eq_zero := T.ht_eq_zero
  up_src := by
    intro a ha
    cases hb : (T.up a ha).2 <;>
      simpa  [germSrc, hb, source, target, complex] using T.up_src a ha
  up_ht := by
    intro a ha
    cases hb : (T.up a ha).2 <;>
      simpa  [germTgt, hb, target, source, complex] using T.up_ht a ha
  isTree_iff := by
    intro e
    cases e with
    | inl e =>
        change T.isTree e ↔ ∃ a ha, Sum.inl (T.up a ha).1 = Sum.inl e
        simpa using T.isTree_iff e
    | inr z =>
        simp

def generatorEquiv : NonTree (tree T extra) ≃ NonTree T ⊕ Z where
  toFun e := match e with
    | ⟨Sum.inl e, he⟩ => Sum.inl ⟨e, he⟩
    | ⟨Sum.inr z, _⟩ => Sum.inr z
  invFun a := match a with
    | Sum.inl e => ⟨Sum.inl e.val, e.property⟩
    | Sum.inr z => ⟨Sum.inr z, not_false⟩
  left_inv e := by rcases e with ⟨e | z, he⟩ <;> rfl
  right_inv a := by cases a <;> rfl

theorem oldPath_collapsed (l : List (D.E × Bool)) :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (oldPath (Z := Z) l)) =
        FreeGroup.map Sum.inl (pathWord T l) := by
  change FreeGroup.map _
    (pathWord _ (mapPath (oldInclusion T extra) l)) = _
  rw [pathWord_mapPath fun e => Iff.rfl, FreeGroup.map.comp]
  rfl

theorem generatorLoop_collapsed (a : NonTree T ⊕ Z) :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (generatorLoop T a)) = FreeGroup.of a := by
  cases a with
  | inl e =>
      rw [generatorLoop, oldPath_collapsed]
      simp [conjPath, pathWord_append, pathWord_revPath, pathWord_cons,
        germWord, e.property]
  | inr z =>
      change FreeGroup.map _
        (pathWord (tree T extra) [(Sum.inr z, true)]) = _
      rw [pathWord_cons]
      simp [germWord, tree, generatorEquiv]

theorem readWord_collapsed (l : List ((NonTree T ⊕ Z) × Bool)) :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (readWord T l)) = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨a, b⟩
      cases b
      · have hpw : pathWord _ (readWord T ((a, false) :: l)) =
            _ *
              pathWord (tree T extra) _ :=
          (pathWord_append (tree T extra)
          _ (readWord T l)).trans (congrArg (fun w => w * _) (pathWord_revPath (tree T extra) _))
        rw [hpw, map_mul, map_inv,
          generatorLoop_collapsed, ih, mk_cons_false]
      · change FreeGroup.map _
          (pathWord (tree T extra) (generatorLoop T a ++ readWord T l)) = _
        rw [pathWord_append, map_mul, generatorLoop_collapsed, ih, mk_cons_true]

/-- Collapsing the retained tree recovers exactly the prescribed relative
presentation; no homotopy classification assumption occurs here. -/
theorem treeRel_equation (f : D.F ⊕ S) :
    FreeGroup.map (generatorEquiv T extra) (treeRel (tree T extra) f) =
      Sum.elim (fun d => FreeGroup.map Sum.inl (treeRel T d)) extra f := by
  cases f with
  | inl f => exact oldPath_collapsed T extra _
  | inr s =>
      change FreeGroup.map _
        (pathWord (tree T extra) (readWord T _)) = extra s
      rw [readWord_collapsed, FreeGroup.mk_toWord]

theorem connected : IsConnected (complex T extra) := fun a b => ⟨_,
    oldPath_isPath T ((isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b))⟩

end FiniteChains.Comb.RelativeTreeExtension
namespace FiniteChains.Comb.RelativeTreeExtension
open SpanningTree
open scoped Classical
/-! Cell inclusions between relative tree extensions with the same
extra generators. Pending final Lean verification. -/

variable {D : Complex2} (T : SpanningTree D) {Z S R : Type}
  (extra : S → FreeGroup (NonTree T ⊕ Z))
  (extra' : R → FreeGroup (NonTree T ⊕ Z))
  (f : S → R) (hf : ∀ s, extra' (f s) = extra s)

def inclusion : Hom (complex T extra) (complex T extra') where
  onV := id
  onE := id
  onF := Sum.map id f
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF := by simp [complex]
  att_onF := by
    simp_all [complex]

end FiniteChains.Comb.RelativeTreeExtension
section
end
namespace FiniteChains.Comb.UniversalCopy
open scoped Classical
/-! Actual components of the pullback of a universal cover to L, described
without choosing coset representatives.  The label keeps the L-vertex as
well as its universal-cover image, which matters when a pushout identifies
distinct old vertices. Unverified source. -/

variable {L E : Complex2.{u}} (f : Hom L E) (a : L.V)

def map (g : Pi1 E (f.onV a)) : Hom (uCover L a) (uCover E (f.onV a)) :=
  ((univDeck E (f.onV a)).cellHom g).comp (univLift L f a)

theorem projection_V (g : Pi1 E (f.onV a)) (v : UV L a) :
    endV ((map f a g).onV v) = f.onV (endV v) := by
  change endV (deckV g (univLiftV a f v)) = _
  simp

theorem projection_E (g : Pi1 E (f.onV a)) (e : UE L a) :
    ((map f a g).onE e).val.2 = f.onE e.val.2 := rfl

theorem projection_F (g : Pi1 E (f.onV a)) (e : UF L a) :
    ((map f a g).onF e).val.2 = f.onF e.val.2 := rfl

/-- A copy which meets another one over the same vertex of `L` is contained in it. -/
theorem faces_subset (hE : IsConnected E) {g h : Pi1 E (f.onV a)} {v w : UV L a}
    (hm : (map f a g).onV v = (map f a h).onV w) (hv : endV v = endV w) (t : UF L a) :
    (map f a g).onF t ∈ Set.range (map f a h).onF := by
  obtain ⟨k, hk, _⟩ := (isRegular_univProj (X := L) (x₀ := a)).simply_transitive v w hv
  let H := (map f a h).comp ((univDeck L a).cellHom k)
  have hV := lift_onV_eq (A := map f a g) (B := H) (isCovering_univProj hE) isConnected_univCover
    (fun _ => rfl) (hm.trans (congrArg (map f a h).onV hk.symm))
  exact ⟨(univDeck L a).smulF k t, (lift_onF_eq (A := map f a g) (B := H) (isCovering_univProj hE)
    (fun _ => rfl) hV t).symm⟩

theorem faces_covered (hL : IsConnected L) (t : UF E (f.onV a)) (l : L.F)
    (ht : t.val.2 = f.onF l) : ∃ g x, (map f a g).onF x = t := by
  obtain ⟨x, hx⟩ := endV_surjective (x₀ := a) hL (L.base l)
  have hv : endV (univLiftV a f x) = endV t.val.1 := by
    rw [t.property, ht, f.base_onF, ← hx]
    simp
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := E) (x₀ := f.onV a)).simply_transitive
    (univLiftV a f x) t.val.1 hv
  exact ⟨g, ⟨(x, l), hx⟩, Subtype.ext (Prod.ext hg ht.symm)⟩

theorem cycle_image_mem (g : Pi1 E (f.onV a)) (c : UF L a →₀ ℤ)
    (hc : bdry2 (uCover L a) c = 0) : chain2 (map f a g) c ∈ Pi2FromSub f (f.onV a) :=
  ⟨a, map f a g, projection_V f a g, projection_E f a g,
    projection_F f a g, c, hc, rfl⟩

end FiniteChains.Comb.UniversalCopy
namespace FiniteChains.Comb.PushoutRelativeCopies
open scoped Classical
/-! Outside K every lifted cell has exactly one L-cell label.  The labels
below make the relative boundary block diagonal over the actual lifted
copies of L. No cycle-generation statement is assumed. Unverified source. -/

variable {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (a : L.V)

abbrev target := pushoutComplex p i hiV hiE
abbrev root := (pushoutMap p i hiV hiE hiF).onV a

theorem pushE_eq_inr_imp (p : Hom D K) (i : Hom D L)
    (hi : Function.Injective i.onE) (e : L.E) (w : OffE i)
    (h : pushE p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := he
    rw [pushE_of_mem p hi] at h
    grind
  · rw [pushE_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    grind

def oldEdge (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a)) : Prop :=
  ∃ k : K.E, e.val.2 = Sum.inl k
def oldFace (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a)) : Prop :=
  ∃ k : K.F, t.val.2 = Sum.inl k

theorem oldEdge_map_iff (g : Pi1 (target p i hiV hiE) (root p i hiV hiE hiF a)) (e : UE L a) :
    oldEdge p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e) ↔
      e.val.2 ∈ Set.range i.onE := by
  by_cases h : ∃ d, i.onE d = e.val.2
  · obtain ⟨d, hd⟩ := h
    have hp' : ((UniversalCopy.map _ a g).onE e).val.2 =
        Sum.inl (p.onE d) := by
      change pushE p i e.val.2 = _
      rw [← hd, pushE_of_mem p hiE]
    grind [oldEdge]
  · have hp' : ((UniversalCopy.map _ a g).onE e).val.2 =
        Sum.inr ⟨e.val.2, fun d hd => h ⟨d, hd⟩⟩ := by
      change pushE p i e.val.2 = _
      simp_all [pushE]
    all_goals simp_all [oldEdge]

theorem oldFace_map_iff (g : Pi1 (target p i hiV hiE) (root p i hiV hiE hiF a)) (t : UF L a) :
    oldFace p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t) ↔
      t.val.2 ∈ Set.range i.onF := by
  by_cases h : ∃ d, i.onF d = t.val.2
  · obtain ⟨d, hd⟩ := h
    have hp' : ((UniversalCopy.map _ a g).onF t).val.2 =
        Sum.inl (p.onF d) := by
      change pushF p i t.val.2 = _
      rw [← hd, pushF_of_mem p hiF]
    grind [oldFace]
  · have hp' : ((UniversalCopy.map _ a g).onF t).val.2 =
        Sum.inr ⟨t.val.2, fun d hd => h ⟨d, hd⟩⟩ := by
      change pushF p i t.val.2 = _
      simp_all [pushF]
    all_goals simp_all [oldFace]

theorem old_face_boundary_old (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a))
    (ht : oldFace p i hiV hiE hiF a t)
    (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a))
    (he : ¬ oldEdge p i hiV hiE hiF a e) :
    bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a)) (Finsupp.single t 1) e = 0 := by
  obtain ⟨k, hk⟩ := ht
  obtain ⟨φ, hV, hE, hF, hbase⟩ :=
    exists_lift_univCover (pushoutInl p i hiV hiE) _ t.val.1 (by
    rw [t.property, hk]
    rfl)
  let k' : UF K _ := ⟨(UV.base K (K.base k), k), rfl⟩
  have hkt  := by
    apply Subtype.ext
    apply Prod.ext
    · exact (φ.base_onF k').trans hbase
    aesop
  rw [← (by
    simp_all : chain2 φ (Finsupp.single k' 1) = Finsupp.single t 1), (bdry2_chain2 φ _)]
  exact Finsupp.mapDomain_notin_range _ e (by
    rintro ⟨d, rfl⟩
    exact he ⟨d.val.2, hE d⟩)

end FiniteChains.Comb.PushoutRelativeCopies
namespace FiniteChains.Comb.PushoutSheets
open scoped Classical
section
/-! The actual L-copy in the universal pushout is injective on all cells.
The base map itself identifies old cells; source/base vertices and the
covering lifting uniqueness recover them. Unverified source. -/

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

include hp hiV hiE in
theorem pushE_injective_at_source {e f : L.E}
    (hs : L.src e = L.src f) (hf : pushE p i e = pushE p i f) : e = f := by
  by_cases heD : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := heD
    rw [pushE_of_mem p hiE] at hf
    by_cases hfD : ∃ e, i.onE e = f
    · obtain ⟨e, rfl⟩ := hfD
      rw [pushE_of_mem p hiE] at hf
      have hh := liftGerm_unique hp (x := (d, true)) (y := (e, true)) rfl (hiV (by simpa  [i.src_onE] using hs)).symm
        (congrArg (fun z => (z, true)) (Sum.inl.inj hf))
      grind
    · rw [pushE_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      grind
  · rw [pushE_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onE d = f
    · obtain ⟨d, rfl⟩ := hfD
      rw [pushE_of_mem p hiE] at hf
      grind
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
      have hh  := hp.cell.1 (Subtype.ext (Prod.ext (Sum.inl.inj hf) (hiV (by simpa  [i.base_onF] using hs) : D.base d = D.base e)))
      grind
    · rw [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      grind
  · rw [pushF_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onF d = f
    · obtain ⟨d, rfl⟩ := hfD
      rw [pushF_of_mem p hiF] at hf
      grind
    · rw [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      grind

include hp hr he in
theorem univLift_edges_injective (hD : IsConnected D) (hL : IsConnected L)
    (d₀ : D.V) (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onE := by
  intro e f h
  have hv  :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD d₀ ht
      (congrArg (fun e  => e.val.1) h)
  exact Subtype.ext (Prod.ext hv (pushE_injective_at_source p hp i hiV hiE (e.property.symm.trans ((congrArg endV hv).trans f.property))
    (congrArg (fun e  => e.val.2) h)))

include hp hr he in
theorem univLift_faces_injective (hD : IsConnected D) (hL : IsConnected L)
    (d₀ : D.V) (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onF := by
  intro e f h
  have hv  :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD d₀ ht
      (congrArg (fun f  => f.val.1) h)
  exact Subtype.ext (Prod.ext hv (pushF_injective_at_base p hp i hiV hiF (e.property.symm.trans ((congrArg endV hv).trans f.property))
    (congrArg (fun f  => f.val.2) h)))

end
end FiniteChains.Comb.PushoutSheets
namespace FiniteChains.Comb.PushoutOldCover
open scoped Classical
section
/-! The actual old copies cover every old cell. Two copies meeting at a
vertex agree after a genuine deck transformation of D, on all cells.
These facts supply the component partition for supported descent chains.
Unverified source. -/

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

theorem translated_projection_V
    (g : Pi1 (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) (d : D.V) :
    endV ((translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d) = Sum.inl (p.onV d) := by
  change endV (deckV g (liftV (oldMap p i hiV hiE) hconn d₀ d)) = _
  aesop

include hp in
theorem old_vertices_covered
    (v : UV (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) (k : K.V)
    (hv : endV v = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d = v := by
  obtain ⟨d, hd⟩ := hp.surjV k
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := pushoutComplex p i hiV hiE)     (x₀ := Sum.inl (p.onV d₀))).simply_transitive       ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) v (by
    erw [hv]
    change endV (liftV (oldMap p i hiV hiE) hconn d₀ d) = Sum.inl k
    aesop : endV ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) = endV v) <;> aesop

include hp in
theorem old_faces_covered
    (f : UF (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) (k : K.F)
    (hf' : f.val.2 = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF d = f := by
  have hv : endV f.val.1 = Sum.inl (K.base k) := by erw [f.property, hf']; rfl
  obtain ⟨g, d, hd⟩ := old_vertices_covered p hp i hiV hiE hiF hconn d₀ ht f.val.1 _ hv
  obtain ⟨l, ⟨hlp, hl⟩, _⟩ := exists_unique_liftCell hp k (by
    grind [translated_projection_V] : K.base k = p.onV d)
  refine ⟨g, l, Subtype.ext (Prod.ext ?_ ?_)⟩
  · aesop
  aesop

include hr he hf in
/-- A copy which meets another one is contained in it. -/
theorem copy_faces_subset
    (hEconn : IsConnected (pushoutComplex p i hiV hiE))
    {g h : Pi1 (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))} {d e : D.V}
    (hmeet : (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d =
      (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onV e) (f : D.F) :
    (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF f ∈
      Set.range (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).onF := by
  obtain ⟨q, hq, _⟩ := hr.simply_transitive d e (by
    grind [translated_projection_V])
  let F := translatedOldLift p i hiV hiE hiF hconn d₀ ht g
  let G := (translatedOldLift p i hiV hiE hiF hconn d₀ ht h).comp (a.cellHom q)
  have hV := lift_onV_eq (A := F) (B := G) (isCovering_univProj hEconn) hconn (by
    intro l
    change Sum.inl _ = Sum.inl (p.onE (a.smulE q l))
    grind) (by aesop : F.onV d = G.onV d)
  exact ⟨a.smulF q f, (lift_onF_eq (isCovering_univProj hEconn) (by
    intro l
    change Sum.inl _ = Sum.inl (p.onF (a.smulF q l))
    grind) hV f).symm⟩

include hp hr he hf hiF hconn ht in
/-- A two-cycle on old cells vanishes: its part in each copy of `D` does. -/
theorem old_two_cycle_zero (hEconn : IsConnected (pushoutComplex p i hiV hiE)) (hD : IsAcyclic D)
    (z : (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).F →₀ ℤ)
    (hs : ∀ f, z f ≠ 0 → ∃ k : K.F, f.val.2 = Sum.inl k)
    (hz : bdry2 (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) z = 0) : z = 0 := by
  by_contra h0
  obtain ⟨f, hf'⟩ := Finsupp.ne_iff.1 h0
  obtain ⟨k, hk⟩ := hs f hf'
  obtain ⟨g, d, rfl⟩ := old_faces_covered p hp i hiV hiE hiF hconn d₀ ht f k hk
  let φ := translatedOldLift p i hiV hiE hiF hconn d₀ ht g
  have hE : Function.Injective φ.onE := ((univDeck _ _).cellHom_injective_E g).comp
    (oldLift_injective_E p hp a hr he i hiV hiE hiF hconn d₀ ht)
  have hF : Function.Injective φ.onF := ((univDeck _ _).cellHom_injective_F g).comp
    (oldLift_injective_F p hp a hr he i hiV hiE hiF hconn d₀ ht)
  obtain ⟨c, hc, hb⟩ := exists_restrict (d' := bdry2 D) (N := fun _ => True) hF (bdry2_chain2 φ)
    (c := z) (fun t ht' hn x _ => by
      by_contra hx
      obtain ⟨k', hk'⟩ := hs t ht'
      obtain ⟨h, y, rfl⟩ := old_faces_covered p hp i hiV hiE hiF hconn d₀ ht t k' hk'
      obtain ⟨w, hw⟩ := bdry2_mem_range _ hx
      exact hn (copy_faces_subset p a hr he hf i hiV hiE hiF hconn d₀ ht hEconn (d := D.src w)
        (e := D.src x) (congrArg (fun e => e.val.1) hw) y)) (by simp [hz])
  have := embedded_two_cycle_zero φ hE hF hD (c.mapDomain φ.onF)
    (fun e he => Finsupp.mapDomain_of_notMem_range _ _ he) (Finsupp.ext fun e => hb e trivial)
  exact hf' ((hc d).symm.trans ((Finsupp.mapDomain_apply_of_injective hF c d).symm.trans
    (congrArg (· (φ.onF d)) this)))

end
end FiniteChains.Comb.PushoutOldCover
namespace FiniteChains.Comb.AcyclicLiftedSubcomplex
section
/-! One-cycles over an acyclic subcomplex with trivial fundamental group bound over it: the
preimage in the universal cover is a disjoint union of copies, removed one at a time. -/

variable {D X : Complex2.{u}} (i : Hom D X)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

def copy (g : Pi1 X (i.onV d₀)) : Hom D (uCover X (i.onV d₀)) :=
  ((univDeck X (i.onV d₀)).cellHom g).comp (liftHom (f := i) (d₀ := d₀) hconn ht)

theorem projection_V (g : Pi1 X (i.onV d₀)) (d : D.V) :
    endV ((copy i hconn d₀ ht g).onV d) = i.onV d := by
  change endV (deckV g (liftV i hconn d₀ d)) = _
  simp

include hiV in
theorem copy_injective_V (g : Pi1 X (i.onV d₀)) :
    Function.Injective (copy i hconn d₀ ht g).onV := by
  intro d e h
  grind [projection_V]

include hiE in
theorem copy_injective_E (g : Pi1 X (i.onV d₀)) :
    Function.Injective (copy i hconn d₀ ht g).onE := fun d e h => hiE (congrArg (fun e => e.val.2) h)

include hiV in
/-- Different copies are disjoint. -/
theorem copy_disjoint {g h : Pi1 X (i.onV d₀)} {d e : D.V}
    (hm : (copy i hconn d₀ ht g).onV d = (copy i hconn d₀ ht h).onV e) : g = h := by
  obtain rfl : d = e := by grind [projection_V]
  have hv : endV (liftV i hconn d₀ d) = endV (deckV h (liftV i hconn d₀ d)) := by simp
  exact ((isRegular_univProj (X := X) (x₀ := i.onV d₀)).simply_transitive (liftV i hconn d₀ d)
    (deckV h (liftV i hconn d₀ d)) hv).unique hm rfl

theorem edges_covered (e : UE X (i.onV d₀)) (d : D.E) (he : e.val.2 = i.onE d) :
    ∃ g, (copy i hconn d₀ ht g).onE d = e := by
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := X) (x₀ := i.onV d₀)).simply_transitive
    (liftV i hconn d₀ (D.src d)) e.val.1 (by
      change endV (liftV i hconn d₀ (D.src d)) = endV e.val.1
      rw [e.property, he, i.src_onE, endV_liftV])
  exact ⟨g, Subtype.ext (Prod.ext hg he.symm)⟩

include hiV hiE hconn ht in
theorem one_cycle_filling (hD : IsAcyclic D) (z : (uCover X (i.onV d₀)).E →₀ ℤ)
    (hs : ∀ e, z e ≠ 0 → e.val.2 ∈ Set.range i.onE) (hz : bdry1 (uCover X (i.onV d₀)) z = 0) :
    ∃ y : (uCover X (i.onV d₀)).F →₀ ℤ,
      (∀ f, y f ≠ 0 → f.val.2 ∈ Set.range i.onF) ∧ bdry2 (uCover X (i.onV d₀)) y = z := by
  classical
  induction hn : z.support.card using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    by_cases h0 : z = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    obtain ⟨e₀, he₀⟩ := Finsupp.ne_iff.1 h0
    obtain ⟨d, hd⟩ := hs e₀ he₀
    obtain ⟨g, rfl⟩ := edges_covered i hconn d₀ ht e₀ d hd.symm
    let φ := copy i hconn d₀ ht g
    have hE := copy_injective_E i hiE hconn d₀ ht g
    obtain ⟨c, hc, hb⟩ := exists_restrict (d' := bdry1 D) (N := fun _ => True) hE (bdry1_chain1 φ)
      (c := z) (fun t ht' hr x _ => by
        by_contra hx
        obtain ⟨d', hd'⟩ := hs t ht'
        obtain ⟨h, rfl⟩ := edges_covered i hconn d₀ ht t d' hd'.symm
        obtain ⟨y, hy⟩ := bdry1_mem_range _ hx
        exact hr ⟨d', by rw [copy_disjoint i hiV hconn d₀ ht hy.symm]⟩) (by simp [hz])
    obtain ⟨y, hy, hy'⟩ := embedded_one_cycle_filling φ (copy_injective_V i hiV hconn d₀ ht g) hE hD
      (c.mapDomain φ.onE) (fun e he => Finsupp.mapDomain_of_notMem_range _ _ he)
      (Finsupp.ext fun e => hb e trivial)
    have hr x : (z - c.mapDomain φ.onE) (φ.onE x) = 0 := by
      simp [Finsupp.mapDomain_apply_of_injective hE, hc, φ]
    have hsub : ∀ e, (z - c.mapDomain φ.onE) e ≠ 0 → z e ≠ 0 := fun e he hz0 => he (by
      by_cases h : e ∈ Set.range φ.onE
      · obtain ⟨x, rfl⟩ := h
        exact hr x
      · simp [hz0, Finsupp.mapDomain_of_notMem_range _ _ h])
    obtain ⟨w, hw, hw'⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun e he => ?_) |>.2 ⟨φ.onE d, ?_⟩)
      · exact Finsupp.mem_support_iff.2 (hsub e (Finsupp.mem_support_iff.1 he))
      · exact ⟨Finsupp.mem_support_iff.2 he₀, fun h => Finsupp.mem_support_iff.1 h (hr d)⟩)
      (z - c.mapDomain φ.onE) (fun e he => hs e (hsub e he)) (by
        rw [map_sub, hz, zero_sub, neg_eq_zero]
        exact Finsupp.ext fun e => hb e trivial) rfl
    refine ⟨w + y, fun f hf => ?_, by rw [map_add, hw', hy', sub_add_cancel]⟩
    by_cases h : w f = 0
    · by_cases h' : f ∈ Set.range φ.onF
      · obtain ⟨x, rfl⟩ := h'
        exact ⟨x, rfl⟩
      · simp [h, hy f h'] at hf
    · exact hw f h

end
end FiniteChains.Comb.AcyclicLiftedSubcomplex
namespace FiniteChains.Comb.PushoutRelativeCopies
open scoped Classical
section
/-! Actual regular-cover descent in degree two. Every universal-cover
two-cycle is a finite sum of images of genuine cycles in copies of the
universal cover of L. The component filters, fillings and old H2 vanishing
are all constructed in the imported files. Unverified source. -/

variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hDconn : IsConnected D) (hL : IsConnected L)
  (d₀ : D.V) (ht : Pi1Trivial i) (hD : IsAcyclic D)
  (hT : IsConnected (target p i hiV hiE))

include hp hr he hf hDconn hL ht hD hT in
/-- The actual finite-support spherical generation statement at the core base point: the new faces
of a cycle are removed copy by copy, and a cycle without new faces vanishes. -/
theorem cycle_mem_span_at_core
    (c : (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))).F →₀ ℤ)
    (hc : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0) :
    c ∈ Submodule.span ℤ
      (Pi2FromSub (pushoutMap p i hiV hiE hiF) (root p i hiV hiE hiF (i.onV d₀))) := by
  classical
  have cover t (ht' : ¬ oldFace p i hiV hiE hiF (i.onV d₀) t) :
      ∃ g x, (UniversalCopy.map (pushoutMap p i hiV hiE hiF) (i.onV d₀) g).onF x = t := by
    cases h : t.val.2 with
    | inl k => exact (ht' ⟨k, h⟩).elim
    | inr l => exact UniversalCopy.faces_covered _ _ hL t l.val (h.trans (pushF_of_off p i l).symm)
  induction hn : (c.support.filter fun t => ¬ oldFace p i hiV hiE hiF (i.onV d₀) t).card using
    Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h0 : ∃ t, c t ≠ 0 ∧ ¬ oldFace p i hiV hiE hiF (i.onV d₀) t
    · obtain ⟨_, ht₀, hto⟩ := h0
      obtain ⟨g, x, rfl⟩ := cover _ hto
      let φ := UniversalCopy.map (pushoutMap p i hiV hiE hiF) (i.onV d₀) g
      have hE : Function.Injective φ.onE := ((univDeck _ _).cellHom_injective_E g).comp
        (PushoutSheets.univLift_edges_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht)
      have hF : Function.Injective φ.onF := ((univDeck _ _).cellHom_injective_F g).comp
        (PushoutSheets.univLift_faces_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht)
      obtain ⟨b, hb, hb'⟩ := exists_restrict (d' := bdry2 (uCover L (i.onV d₀)))
        (N := fun e => ¬ oldEdge p i hiV hiE hiF (i.onV d₀) e) hF (bdry2_chain2 φ) (c := c)
        (fun t ht' hr y hy => by
          by_contra hx
          by_cases hto' : oldFace p i hiV hiE hiF (i.onV d₀) t
          · exact hx (old_face_boundary_old p i hiV hiE hiF _ t hto' _ hy)
          obtain ⟨h, x', rfl⟩ := cover t hto'
          obtain ⟨y', hy'⟩ := bdry2_mem_range _ hx
          have h1 : pushE p i y'.val.2 = pushE p i y.val.2 := congrArg (fun e => e.val.2) hy'
          have h2 : y'.val.2 = y.val.2 := by
            cases hh : pushE p i y.val.2 with
            | inl k => exact (hy ⟨k, hh⟩).elim
            | inr w =>
              exact (pushE_eq_inr_imp p i hiE _ w (h1.trans hh)).trans
                (pushE_eq_inr_imp p i hiE _ w hh).symm
          exact hr (UniversalCopy.faces_subset _ _ hT (v := y'.val.1) (w := y.val.1)
            (congrArg (fun e => e.val.1) hy') (by rw [y'.property, y.property, h2]) x'))
        (by simp [hc])
      obtain ⟨w, hw, hwb⟩ := AcyclicLiftedSubcomplex.one_cycle_filling i hiV hiE hDconn d₀ ht hD
        (bdry2 (uCover L (i.onV d₀)) b) (fun e he => by
          by_contra hn
          have := hb' (φ.onE e) fun h => hn ((oldEdge_map_iff p i hiV hiE hiF (i.onV d₀) g e).1 h)
          change bdry2 _ (chain2 φ b) _ = 0 at this
          rw [bdry2_chain2] at this
          exact he ((Finsupp.mapDomain_apply_of_injective hE _ e).symm.trans this))
        (bdry1_bdry2 (X := uCover L (i.onV d₀)) b)
      have hbw : bdry2 (uCover L (i.onV d₀)) (b - w) = 0 := by rw [map_sub, hwb, sub_self]
      have hr y (hy : ¬ oldFace p i hiV hiE hiF (i.onV d₀) (φ.onF y)) :
          (c - (b - w).mapDomain φ.onF) (φ.onF y) = 0 := by
        have : w y = 0 := by_contra fun h =>
          hy ((oldFace_map_iff p i hiV hiE hiF (i.onV d₀) g y).2 (hw y h))
        simp [Finsupp.mapDomain_apply_of_injective hF, hb, this, φ]
      have hs t (ht : (c - (b - w).mapDomain φ.onF) t ≠ 0)
          (hto : ¬ oldFace p i hiV hiE hiF (i.onV d₀) t) : c t ≠ 0 := fun h => ht (by
        by_cases hh : t ∈ Set.range φ.onF
        · obtain ⟨y, rfl⟩ := hh
          exact hr y hto
        · simp [h, Finsupp.mapDomain_of_notMem_range _ _ hh])
      have := ih _ (by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun t ht => ?_) |>.2
          ⟨φ.onF x, ?_⟩)
        · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at ht ⊢
          exact ⟨hs t ht.1 ht.2, ht.2⟩
        · simp only [Finset.mem_filter, Finsupp.mem_support_iff]
          exact ⟨⟨ht₀, hto⟩, fun h => h.1 (hr x hto)⟩) (c - (b - w).mapDomain φ.onF) (by
        rw [map_sub, hc, zero_sub, neg_eq_zero]
        exact (bdry2_chain2 φ _).trans (by rw [hbw, map_zero])) rfl
      rw [← sub_add_cancel c ((b - w).mapDomain φ.onF)]
      exact add_mem this (Submodule.subset_span
        (UniversalCopy.cycle_image_mem (pushoutMap p i hiV hiE hiF) (i.onV d₀) g (b - w) hbw))
    · have key x (hx : x = Sum.inl (p.onV d₀)) (z : (uCover (target p i hiV hiE) x).F →₀ ℤ)
          (hz : ∀ f, z f ≠ 0 → ∃ k : K.F, f.val.2 = Sum.inl k)
          (hz' : bdry2 (uCover (target p i hiV hiE) x) z = 0) : z = 0 := by
        subst hx
        exact PushoutOldCover.old_two_cycle_zero p hp a hr he hf i hiV hiE hiF hDconn d₀ ht hT hD
          z hz hz'
      rw [key _ (pushV_of_mem p hiV _) c (fun f hf => by_contra fun h => h0 ⟨f, hf, h⟩) hc]
      exact zero_mem _

end
end FiniteChains.Comb.PushoutRelativeCopies
namespace FiniteChains.Comb
section
/-! The geometric generation input for regular-cover descent is now a
theorem. The explicit edge/face compatibility records actual deck maps,
which the older vertex-only `IsRegular` predicate does not encode.
Unverified source. -/

variable {D K : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)

include hp in
theorem isConnected_of_covering (hD : IsConnected D) : IsConnected K := by
  intro x y
  obtain ⟨d, rfl⟩ := hp.surjV x
  obtain ⟨e, rfl⟩ := hp.surjV y
  obtain ⟨l, hl⟩ := hD d e
  exact ⟨mapPath p l, isPath_mapPath p hl⟩

include hp hr he hf in
/-- Every genuine two-cycle of every universal cover of the pushout lies
in the span of actual lifted spherical classes from L. -/
theorem regularCover_cycle_mem_pi2FromSub_span
    (hDconn : IsConnected D) (hD : IsAcyclic D) (d₀ : D.V)
    {L : Complex2.{u}} (i : Hom D L)
    (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
    (hiF : Function.Injective i.onF) (hL : IsConnected L) (ht : Pi1Trivial i)
    (x : (pushoutComplex p i hiV hiE).V)
    (c : UF (pushoutComplex p i hiV hiE) x →₀ ℤ)
    (hc : bdry2 (uCover (pushoutComplex p i hiV hiE) x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub (pushoutMap p i hiV hiE hiF) x) := by
  have hT := isConnected_pushoutComplex p i hiV hiE
    (isConnected_of_covering p hp hDconn) hL d₀
  obtain ⟨l, hl⟩ := hT x ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀))
  apply pi2Generated_changeBase _ hl _ c hc
  exact PushoutRelativeCopies.cycle_mem_span_at_core p hp a hr he hf i hiV hiE hiF
    hDconn hL d₀ ht hD hT

end
end FiniteChains.Comb
