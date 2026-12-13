module

public import RequestProject.Retractions
public import RequestProject.StrictLink

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u v
open scoped Classical

namespace FiniteChains.Comb

section
variable (P : Type u) [Preorder P]

/-! Actual path components of an order complex, as labels of its vertices. -/

def orderComponentSetoid : Setoid P where
  r := Reach (orderCx P)
  iseqv := ⟨reach_self (orderCx P), fun ⟨p, hp⟩ => ⟨revPath p, isPath_revPath hp⟩,
    fun hab ⟨_, hp⟩ => hab.trans_path hp⟩

def OrderComponent := Quotient (orderComponentSetoid P)

def orderComponentLabel (p : P) : OrderComponent P := Quotient.mk _ p

variable {P}

theorem orderComponentLabel_eq_iff a b :
    orderComponentLabel P a = orderComponentLabel P b ↔ Reach (orderCx P) a b :=
  Quotient.eq_iff_equiv

theorem orderComponentLabel_eq_of_le {a b : P} (h : a ≤ b) :
    orderComponentLabel P a = orderComponentLabel P b :=
  Quotient.sound ⟨[ordPos h], isPath_ordPos h⟩

end

 theorem cylP_isConnected {X S : Type u} [Preorder X] [Preorder S]
    (a : S →o X) (hc : IsConnected (orderCx X)) : IsConnected (orderCx (CylP a)) := by
  intro p q
  obtain ⟨l, hl⟩ := hc (cylRetr (X := X) a p) (cylRetr (X := X) a q)
  have hm : Reach (orderCx (CylP a)) (cylCollapse a p) (cylCollapse a q) :=
    ⟨_, isPath_mapPath (orderCxMap (cylIn a) (cylIn_monotone a)) hl⟩
  exact (orderComponentLabel_eq_iff ..).mp
    ((orderComponentLabel_eq_of_le (le_cylIn_cylRetr a p)).trans
      (((orderComponentLabel_eq_iff ..).mpr hm).trans
        (orderComponentLabel_eq_of_le (le_cylIn_cylRetr a q)).symm))

theorem coneAdj_isConnected {P T : Type u} [Preorder P] (S : T → P → Prop)
    (hc : IsConnected (orderCx P)) (hs : ∀ t, ∃ p, S t p) :
    IsConnected (orderCx (ConeAdj S)) := by
  have hv : ∀ v : ConeAdj S, ∃ p : P,
      orderComponentLabel _ v = orderComponentLabel _ (ConeAdj.inc p) := by
    intro v
    cases v with
    | inl p => exact ⟨p, rfl⟩
    | inr t =>
      obtain ⟨p, hp⟩ := hs t
      exact ⟨p, (orderComponentLabel_eq_of_le (ConeAdj.inc_le_apex_of_mem hp)).symm⟩
  intro v w
  obtain ⟨p, hp⟩ := hv v
  obtain ⟨q, hq⟩ := hv w
  obtain ⟨l, hl⟩ := hc p q
  have hm : Reach (orderCx (ConeAdj S)) (ConeAdj.inc (S := S) p) (ConeAdj.inc (S := S) q) :=
    ⟨_, isPath_mapPath (orderCxMap ConeAdj.inc ConeAdj.inc_monotone) hl⟩
  exact (orderComponentLabel_eq_iff ..).mp
    (hp.trans (((orderComponentLabel_eq_iff ..).mpr hm).trans hq.symm))

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb
variable {α J : Type u}

theorem rose_isConnected : IsConnected (orderCx (Rose α)) := by
  have h : ∀ x : Rose α, orderComponentLabel _ x = orderComponentLabel _ Rose.base := by
    intro x
    cases x with
    | base => rfl
    | mid i =>
        exact (orderComponentLabel_eq_of_le (Rose.mid_le_edg i false)).trans
          (orderComponentLabel_eq_of_le (Rose.base_le_edg i false)).symm
    | edg i b => exact (orderComponentLabel_eq_of_le (Rose.base_le_edg i b)).symm
  intro x y
  exact (orderComponentLabel_eq_iff ..).mp ((h x).trans (h y).symm)

/-- Nonempty attaching words give connected genuine presentation poset models. -/
theorem presPos_isConnected (w : J → List (α × Bool)) (hw : ∀ j, w j ≠ []) :
    IsConnected (orderCx (PresPos w)) := by
  apply coneAdj_isConnected (circSet w)
    (cylP_isConnected (aHom w) rose_isConnected)
  intro j
  exact ⟨cylOuter (aHom w) (TCirc.pt w j 0 CPos.cor),
    0, CPos.cor, List.length_pos_iff.mpr (hw j), rfl⟩

variable (w : J → List (α × Bool))

variable (hpos : ∀ j, 0 < (w j).length) in
include hpos in
/-- The actual path-class cover projection of the nonempty-word presentation model. -/
theorem presUniversalEnd_isPosetCover :
    IsPosetCover (uOrderEnd (a := ptBase w)) := by
  apply uOrderEnd_isPosetCover
  apply presPos_isConnected w <;> grind

section
variable (j : J)

/-- Consecutive actual circle corners lie in the same actual edge-path component. -/
theorem relatorCircle_corner_component_next k :
    orderComponentLabel (RelatorCircle w j)
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) =
    orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j k CPos.cor) :=
  (orderComponentLabel_eq_of_le (relatorCircleEdge3 w j k).property.le).trans
    ((orderComponentLabel_eq_of_le (relatorCircleEdge2 w j k).property.le).symm.trans
      ((orderComponentLabel_eq_of_le (relatorCircleEdge1 w j k).property.le).trans
        (orderComponentLabel_eq_of_le (relatorCircleEdge0 w j k).property.le).symm))

/-- Every actual circle corner is connected to the actual initial corner. -/
theorem relatorCircle_corner_component_zero hpos
    k :
    orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j k CPos.cor) =
      orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
  have h : ∀ n hn,
      orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨n, hn⟩ CPos.cor) =
        orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < (w j).length := by omega
      have he : relatorCircleNext w j ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      exact (he ▸ relatorCircle_corner_component_next w j ⟨n, hn'⟩).trans (ih hn')
  exact h k.val k.isLt

/-- Each nonempty genuine relator circle is connected by actual order-complex edge paths. -/
theorem relatorCircle_isConnected (hpos : 0 < (w j).length) :
    IsConnected (orderCx (RelatorCircle w j)) := by
  have h : ∀ x : RelatorCircle w j,
      orderComponentLabel (RelatorCircle w j) x =
        orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
    rintro ⟨⟨j', k, t⟩, hj, hk⟩
    change j' = j at hj
    subst j'
    let n : Fin (w j).length := ⟨k, hk⟩
    have hc := relatorCircle_corner_component_zero w j hpos n
    cases t with
    | cor => exact hc
    | cmid =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge1 w j n).property.le).trans
          ((orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc)
    | cedgL =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc
    | cedgR =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge2 w j n).property.le).symm.trans
          ((orderComponentLabel_eq_of_le (relatorCircleEdge1 w j n).property.le).trans
            ((orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc))
  intro x y
  exact (orderComponentLabel_eq_iff ..).mp ((h x).trans (h y).symm)

def relatorCirclePresInclusion (x : RelatorCircle w j) := iCirc w x.val

theorem relatorCirclePresInclusion_strictMono : StrictMono (relatorCirclePresInclusion w j) :=
  fun _ _ h => iCirc_strictMono w h

theorem relatorCirclePresInclusion_lt_apex x :
    relatorCirclePresInclusion w j x < apexOf w j := (relatorCircleToBelow w j x).property

/-- Actual mapped circle paths remain below their actual presentation apex. -/
theorem relatorCirclePath_below_apex l :
    PathIn (fun p => p ≤ apexOf w j)
      (mapPath (orderCxMap (relatorCirclePresInclusion w j)
        (relatorCirclePresInclusion_strictMono w j).monotone) l) := by
  intro e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
  exact ⟨(relatorCirclePresInclusion_lt_apex w j r.1.val.1).le,
    (relatorCirclePresInclusion_lt_apex w j r.1.val.2).le⟩

/-- Actual mapped circle paths stay in the actual cylinder part of the presentation poset. -/
theorem relatorCirclePath_in_cylinder l :
    PathIn (fun p => p ∈ coneAdjBaseSet)
      (mapPath (orderCxMap (relatorCirclePresInclusion w j)
        (relatorCirclePresInclusion_strictMono w j).monotone) l) := by
  intro e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
  exact ⟨⟨cylOuter (aHom w) r.1.val.1.val, rfl⟩,
    ⟨cylOuter (aHom w) r.1.val.2.val, rfl⟩⟩

/-- An actual two-edge apex excursion can be replaced by an actual path in the cylinder. -/
theorem exists_presCone_excursion_replacement (hpos : 0 < (w j).length)
    x y :
    ∃ l : List ((orderCx (PresPos w)).E × Bool),
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l (iCirc w x.val) (iCirc w y.val) ∧
      PathIn (fun p => p ∈ coneAdjBaseSet) l ∧
      Htpy (orderCx (PresPos w)) (iCirc w x.val) (iCirc w y.val)
        [ordPos (relatorCirclePresInclusion_lt_apex w j x).le,
          ordNeg (relatorCirclePresInclusion_lt_apex w j y).le] l := by
  obtain ⟨l, hl⟩ := relatorCircle_isConnected w j hpos x y
  let I := orderCxMap (relatorCirclePresInclusion w j)
    (relatorCirclePresInclusion_strictMono w j).monotone
  refine ⟨mapPath I l, isPath_mapPath I hl, relatorCirclePath_in_cylinder w j l, ?_⟩
  exact (htpy_path_through_upper_bound (apexOf w j)
    (relatorCirclePresInclusion_lt_apex w j x).le
    (relatorCirclePresInclusion_lt_apex w j y).le
    (isPath_mapPath I hl) (relatorCirclePath_below_apex w j l)).symm

/-- Every genuine apex excursion, with arbitrary actual strict lower endpoints, has a cylinder replacement. -/
theorem exists_presCone_strict_excursion_replacement (hpos : 0 < (w j).length)
    x y (hx : x < apexOf w j) (hy : y < apexOf w j) :
    ∃ l : List ((orderCx (PresPos w)).E × Bool),
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l x y ∧
      PathIn (fun p => p ∈ coneAdjBaseSet) l ∧
      Htpy (orderCx (PresPos w)) x y [ordPos hx.le, ordNeg hy.le] l := by
  obtain ⟨a, ha⟩ := relatorCircleToBelow_surjective w j ⟨x, hx⟩
  obtain ⟨b, hb⟩ := relatorCircleToBelow_surjective w j ⟨y, hy⟩
  have hax : iCirc w a.val = x := congrArg Subtype.val ha
  have hby : iCirc w b.val = y := congrArg Subtype.val hb
  subst x
  subst y
  exact exists_presCone_excursion_replacement w j hpos a b

/-- An actual strict-edge excursion through a relator apex has a genuine cylinder path replacement. -/
theorem exists_presCone_strictEdge_excursion_replacement (hpos : 0 < (w j).length)
    e d (he : e.val.2 = apexOf w j) (hd : d.val.2 = apexOf w j) :
    ∃ l : List ((orderCx (PresPos w)).E × Bool),
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l e.val.1 d.val.1 ∧
      PathIn (fun p => p ∈ coneAdjBaseSet) l ∧
      Htpy (orderCx (PresPos w)) e.val.1 d.val.1
        (mapPath (strictOrderIncl (PresPos w)) [(e, true), (d, false)]) l := by
  have hx := he ▸ e.property
  have hy := hd ▸ d.property
  obtain ⟨l, hl, hc, hh⟩ := exists_presCone_strict_excursion_replacement w j hpos e.val.1 d.val.1 hx hy
  refine ⟨l, hl, hc, ?_⟩
  have hE : (strictOrderIncl (PresPos w)).onE e =
      (⟨(e.val.1, apexOf w j), hx.le⟩ : OrdEdge (PresPos w)) :=
    Subtype.ext (Prod.ext rfl he)
  have hD : (strictOrderIncl (PresPos w)).onE d =
      (⟨(d.val.1, apexOf w j), hy.le⟩ : OrdEdge (PresPos w)) :=
    Subtype.ext (Prod.ext rfl hd)
  simpa only [mapPath, List.map_cons, List.map_nil, hE, hD, ordPos, ordNeg] using hh

end

/-- Every strict lower vertex of an actual relator apex belongs to the actual cylinder. -/
theorem presCone_lower_mem_cylinder j x (hx : x < apexOf w j) :
    x ∈ coneAdjBaseSet := by
  obtain ⟨k, t, _, he⟩ := (presPos_lt_apex_iff w j x).mp hx
  exact ⟨cylOuter (aHom w) (TCirc.pt w j k t), he.symm⟩

/-- An included strict germ with cylinder endpoints lies in the actual cylinder. -/
theorem presStrictGerm_in_cylinder e
    (hs : germSrc (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w))
    (ht : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w)) :
    PathIn (fun p => p ∈ coneAdjBaseSet)
      (mapPath (strictOrderIncl (PresPos w)) [e]) := by
  rcases e with ⟨e, b⟩
  cases b <;> exact pathIn_cons (by constructor <;> assumption) (pathIn_nil _)

/-- Every actual strict presentation path with cylinder endpoints reduces to an actual cylinder path. -/
theorem exists_presStrictPath_cylinder_reduction (hpos : ∀ j, 0 < (w j).length)
    p
    a b (ha : a ∈ coneAdjBaseSet (S := circSet w)) (hb : b ∈ coneAdjBaseSet (S := circSet w))
    (hp : IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt p a b) :
    ∃ q : List ((orderCx (PresPos w)).E × Bool),
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt q a b ∧
      PathIn (fun x => x ∈ coneAdjBaseSet) q ∧
      Htpy (orderCx (PresPos w)) a b (mapPath (strictOrderIncl (PresPos w)) p) q := by
  induction p using (measure List.length).wf.induction generalizing a b with
  | h p ih =>
    cases p with
    | nil =>
      subst b
      exact ⟨[], rfl, pathIn_nil _, Htpy.refl _⟩
    | cons e p =>
      obtain ⟨hea, hp⟩ := hp
      have hsingle : IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt
          [e] a (germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e) := ⟨hea, rfl⟩
      cases ht : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e with
      | inl t =>
        have hm : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w) :=
          ⟨t, ht.symm⟩
        obtain ⟨q, hq, hqc, hh⟩ := ih p (by change p.length < _; simp) _ b hm hb hp
        have hec := presStrictGerm_in_cylinder w e (hea ▸ ha) hm
        refine ⟨mapPath (strictOrderIncl (PresPos w)) [e] ++ q,
          (isPath_mapPath _ hsingle).append hq, pathIn_append hec hqc, ?_⟩
        simpa only [mapPath, List.map_cons, List.map_nil, List.singleton_append, strictOrderIncl, id_eq] using
          Htpy.append_congr (isPath_mapPath (strictOrderIncl (PresPos w)) hsingle)
            (isPath_mapPath (strictOrderIncl (PresPos w)) hp) (Htpy.refl _) hh
      | inr j =>
        cases p with
        | nil =>
          have hbe := hp.symm.trans ht
          obtain ⟨t, htb⟩ := hb
          have hn := htb.trans hbe
          cases hn
        | cons d p =>
          obtain ⟨hds, hp⟩ := hp
          have hed := presCone_strictGerm_to_apex w j e ht
          have hdd := presCone_strictGerm_from_apex w j d (hds.symm.trans ht)
          rcases e with ⟨e, es⟩
          rcases d with ⟨d, ds⟩
          obtain ⟨rfl, he⟩ := hed
          obtain ⟨rfl, hd⟩ := hdd
          have hdc := presCone_lower_mem_cylinder w j d.val.1 (hd ▸ d.property)
          obtain ⟨q, hq, hqc, hh⟩ := ih p (by change p.length < _; simp) d.val.1 b hdc hb hp
          obtain ⟨r, hr, hrc, hhr⟩ := exists_presCone_strictEdge_excursion_replacement w j (hpos j) e d he hd
          subst a
          refine ⟨r ++ q, hr.append hq, pathIn_append hrc hqc, ?_⟩
          simpa only [mapPath, List.map_cons, List.map_nil, List.cons_append, List.nil_append, strictOrderIncl, strictOrderCx, germSrc, if_true, id_eq] using
            Htpy.append_congr
              (isPath_mapPath (strictOrderIncl (PresPos w))
                (show IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt
                  [(e, true), (d, false)] e.val.1 d.val.1 from ⟨rfl, he.trans hd.symm, rfl⟩))
              (isPath_mapPath (strictOrderIncl (PresPos w)) hp) hhr hh

/-- Every actual weak presentation path with cylinder endpoints reduces to an actual cylinder path. -/
theorem exists_presPath_cylinder_reduction (hpos : ∀ j, 0 < (w j).length)
    p
    a b (ha : a ∈ coneAdjBaseSet (S := circSet w))
    (hb : b ∈ coneAdjBaseSet (S := circSet w))
    (hp : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt p a b) :
    ∃ q : List ((orderCx (PresPos w)).E × Bool),
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt q a b ∧
      PathIn (fun x => x ∈ coneAdjBaseSet) q ∧
      Htpy (orderCx (PresPos w)) a b p q := by
  obtain ⟨q, hq, hc, hh⟩ := exists_presStrictPath_cylinder_reduction w hpos
    (normalizeOrdPath p) a b ha hb (normalizeOrdPath_isPath hp)
  exact ⟨q, hq, hc, (normalizeOrdPath_htpy hp).symm.trans hh⟩

variable (hpos : ∀ j, 0 < (w j).length)
include hpos

/-- The actual cylinder inclusion is surjective on the actual presentation fundamental group. -/
theorem presCylinder_pi1_surjective
    a :
    Function.Surjective (pi1Map (subposetHom (coneAdjBaseSet (S := circSet w))) a) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    obtain ⟨q, hq, hqc, hh⟩ := exists_presPath_cylinder_reduction w hpos p.val a.val a.val
      a.property a.property p.property
    let r := liftPathIn q hqc
    have hr :=
      isPath_liftPathIn q hqc a.property a.property hq
    refine ⟨Pi1.mk ⟨r, hr⟩, Quotient.sound ?_⟩
    change Htpy (orderCx (PresPos w)) a.val a.val
      (mapPath (subposetHom coneAdjBaseSet) (liftPathIn q hqc)) p.val
    erw [mapPath_liftPathIn]
    exact hh.symm

/-- The concrete cylinder inclusion surjects onto the presentation fundamental group. -/
theorem presCylinderInclusion_pi1_surjective a :
    Function.Surjective (pi1Map
      (orderCxMap (ConeAdj.inc (S := circSet w)) fun _ _ h => h) a) := by
  let e : coneAdjBaseSet (S := circSet w) ≃o CylP (aHom w) := coneAdjBaseOrderIso
  let b := e.symm a
  intro z
  obtain ⟨q, hq⟩ := presCylinder_pi1_surjective w hpos b z
  obtain ⟨p, hp⟩ := orderIso_pi1_surjective e.symm a q
  refine ⟨p, ?_⟩
  erw [← hp] at hq
  have hmap : pi1Map (orderCxMap ConeAdj.inc fun _ _ h => h) a p =
      pi1Map (subposetHom coneAdjBaseSet) b
        (pi1Map (orderCxMap e.symm e.symm.monotone) a p) := by
    induction p using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      have heq : mapPath (orderCxMap ConeAdj.inc fun _ _ h => h) r.val =
          mapPath (subposetHom coneAdjBaseSet)
            (mapPath (orderCxMap e.symm e.symm.monotone) r.val) := by
        simp only [mapPath, List.map_map, Function.comp_def, orderCxMap, iRose]
        rfl
      change Htpy (orderCx (PresPos w)) (ConeAdj.inc (S := circSet w) a) (ConeAdj.inc (S := circSet w) a)
        (mapPath (orderCxMap ConeAdj.inc fun _ _ h => h) r.val)
        (mapPath (subposetHom coneAdjBaseSet)
          (mapPath (orderCxMap e.symm e.symm.monotone) r.val))
      erw [heq]
      exact Htpy.refl _
  exact hmap.trans hq

/-- Every actual presentation loop class comes from the actual rose. -/
theorem presRoseInclusion_pi1_surjective x :
    Function.Surjective (pi1Map (orderCxMap (iRose w)
      (iRose_monotone w)) x) := by
  intro z
  obtain ⟨q, hq⟩ := presCylinderInclusion_pi1_surjective w hpos (cylIn (aHom w) x) z
  obtain ⟨p, hp⟩ := cylinder_pi1_surjective (aHom w) x q
  refine ⟨p, ?_⟩
  erw [← hp] at hq
  have he : pi1Map (orderCxMap (iRose w)
      (iRose_monotone w)) x p =
      pi1Map (orderCxMap (ConeAdj.inc (S := circSet w)) fun _ _ h => h)
        (cylIn (aHom w) x)
        (pi1Map (orderCxMap (cylIn (aHom w)) (cylIn_monotone (aHom w))) x p) := by
    induction p using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      change Htpy (orderCx (PresPos w)) (iRose w x) (iRose w x)
        (mapPath (orderCxMap (iRose w) _) r.val)
        (mapPath (orderCxMap ConeAdj.inc _)
          (mapPath (orderCxMap (cylIn (aHom w)) _) r.val))
      simpa only [mapPath, List.map_map, Function.comp_def, orderCxMap, iRose] using
        (Htpy.refl
          (mapPath (orderCxMap (iRose w)
            (iRose_monotone w)) r.val))
  exact he.trans hq

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P] {a : P} in
/-- The genuine universal-cover endpoint strictly raises comparable vertices. -/
theorem uOrderEnd_strictMono : StrictMono (uOrderEnd (a := a)) := by
  intro v w h
  apply lt_of_le_of_ne (uOrderEnd_monotone h.le)
  intro he
  exact (ne_of_lt h) (uOrder_up_injective (le_refl v) h.le he)

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb

section
variable {α J : Type u}

/-- Dimension two persists in the actual path-class universal cover. -/
theorem presPos_cover_strict_three_flags_empty (w : J → List (α × Bool)) a :
    IsEmpty (StrictOrdTet (UOrder (PresPos w) a)) := by
  refine ⟨fun t => ?_⟩
  have h01 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.1)
  have h12 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.1)
  have h23 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.2)
  have hb := presPosDimension_le_two w (uOrderEnd t.1.2.2.2)
  omega

theorem presPos_cover_normalized_three_boundary_zero (w : J → List (α × Bool))
    a (y : OrdTet (UOrder (PresPos w) a) →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 y) = 0 := by
  haveI := presPos_cover_strict_three_flags_empty w a
  have hy : normalizeOrdChain3 y = 0 := by
    ext t
    exact isEmptyElim t
  simp_all [normalizeOrdChain2_ordBoundary3]

theorem rose_strict_triangles_empty : IsEmpty (StrictOrdTri (Rose α)) := by
  refine ⟨fun t => ?_⟩
  have h01 := roseDimension_strictMono t.2.1
  have h12 := roseDimension_strictMono t.2.2
  have hlo : 1 ≤ roseDimension t.1.1 := by cases t.1.1 <;> simp [roseDimension]
  have hhi : roseDimension t.1.2.2 ≤ 2 := by cases t.1.2.2 <;> simp [roseDimension]
  omega

theorem cylinder_strict_three_flags_empty (w : J → List (α × Bool)) :
    IsEmpty (StrictOrdTet (CylBase w)) := by
  refine ⟨fun t => ?_⟩
  have h01 := cylinderDimension_strictMono w t.2.1
  have h12 := cylinderDimension_strictMono w t.2.2.1
  have h23 := cylinderDimension_strictMono w t.2.2.2
  have hb := presPosDimension_le_two w (ConeAdj.inc t.1.2.2.2)
  change cylinderDimension w t.1.2.2.2 ≤ 2 at hb
  omega

end

section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

section
variable {f : P → CylBase w} (hf : IsPosetCover f)
include hf

def cylinderCoverCollapse :=
  hf.upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))

theorem cylinderCoverCollapse_monotone : Monotone (cylinderCoverCollapse w hf) :=
  hf.upTransform_monotone _ (cylCollapse_monotone (aHom w)) _

theorem cylinderCoverCollapse_projection p :
    f (cylinderCoverCollapse w hf p) = cylCollapse (aHom w) (f p) :=
  (hf.upTransform_spec _ _ p).2

theorem cylinderCover_strict_three_flags_empty : IsEmpty (StrictOrdTet P) := by
  refine ⟨fun t => ?_⟩
  exact (cylinder_strict_three_flags_empty w).false ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    hf.strictMono t.2.1, hf.strictMono t.2.2.1, hf.strictMono t.2.2.2⟩

theorem cylinderCover_normalized_collapse_triangle_zero t :
    normalizeOrdTriangle
      ((orderCxMap (cylinderCoverCollapse w hf)
        (cylinderCoverCollapse_monotone w hf)).onF t) = 0 := by
  unfold normalizeOrdTriangle
  split
  · rename_i h
    have h01 := hf.strictMono h.1
    have h12 := hf.strictMono h.2
    change f (cylinderCoverCollapse w hf t.1.1) <
      f (cylinderCoverCollapse w hf t.1.2.1) at h01
    erw [cylinderCoverCollapse_projection w hf, cylinderCoverCollapse_projection w hf] at h01 h12
    exact False.elim (rose_strict_triangles_empty.false ⟨(cylRetr (aHom w) (f t.1.1),
      cylRetr (aHom w) (f t.1.2.1), cylRetr (aHom w) (f t.1.2.2)), h01, h12⟩)
  · rfl

theorem cylinderCover_normalized_collapse_zero c :
    normalizedStrictChain2 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c = 0 := by
  induction c using Finsupp.induction_linear <;> simp_all [normalizedStrictChain2_single, cylinderCover_normalized_collapse_triangle_zero]

/-- The genuine preimage of the presentation cylinder has no strict two-cycles
in any actual covering poset. -/
theorem cylinderCover_two_cycle_zero c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) : c = 0 := by
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id (cylinderCoverCollapse w hf)
    monotone_id (cylinderCoverCollapse_monotone w hf)
    (hf.le_upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))) c hc
  haveI := cylinderCover_strict_three_flags_empty w hf
  have hy0 : y = 0 := by
    ext t
    exact isEmptyElim t
  simp_all [cylinderCover_normalized_collapse_zero, normalizedStrictChain2_id]

end

variable (f : P → CylBase w) (hf : IsPosetCover f)

def cylinderCoverRoseSet := {p | ∃ x : Rose α, f p = cylIn (aHom w) x}

theorem cylinderCoverCollapse_mem_rose p :
    cylinderCoverCollapse w hf p ∈ cylinderCoverRoseSet w f :=
  ⟨cylRetr (aHom w) (f p), cylinderCoverCollapse_projection w hf p⟩

/-- Every surviving genuine edge of a collapsed finite chain lies in the actual rose preimage. -/
theorem cylinderCoverCollapsedChain_support_rose c :
    ∀ e ∈ (normalizedStrictChain1 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c).support,
      e.1.1 ∈ cylinderCoverRoseSet w f ∧ e.1.2 ∈ cylinderCoverRoseSet w f := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    intro e he
    rw [map_add] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact hc e h
    · exact hd e h
  | single t n =>
    intro e he
    rw [normalizedStrictChain1_single] at he
    by_cases h : cylinderCoverCollapse w hf t.1.1 = cylinderCoverCollapse w hf t.1.2
    · simp [normalizeOrdEdge, h] at he
    · simp only [normalizeOrdEdge, dif_neg h] at he
      let r : StrictOrdEdge P := ⟨(cylinderCoverCollapse w hf t.1.1,
        cylinderCoverCollapse w hf t.1.2),
        lt_of_le_of_ne (cylinderCoverCollapse_monotone w hf t.2.le) h⟩
      change e ∈ (n • Finsupp.single r 1).support at he
      have hr : e = r := by
        by_contra hn
        have hz : (n • Finsupp.single r (1 : ℤ)) e = 0 := by simp [Ne.symm hn]
        exact (Finsupp.mem_support_iff.mp he) hz
      subst e
      exact ⟨cylinderCoverCollapse_mem_rose w f hf t.1.1,
        cylinderCoverCollapse_mem_rose w f hf t.1.2⟩

end

section
variable {α J : Type u} (w : J → List (α × Bool))

def cylinderRoseSet := {p | ∃ x : Rose α, p = cylIn (aHom w) x}

def cylinderRoseInclusion (x : Rose α) : cylinderRoseSet w :=
  ⟨cylIn (aHom w) x, x, rfl⟩

theorem cylinderRoseInclusion_injective : Function.Injective (cylinderRoseInclusion w) := fun x y h => Sum.inl.inj (congrArg Subtype.val h)

theorem cylinderRoseInclusion_surjective : Function.Surjective (cylinderRoseInclusion w) := by
  rintro ⟨p, x, hx⟩
  exact ⟨x, Subtype.ext hx.symm⟩

/-- The actual inner end of the cylinder is order isomorphic to the actual rose. -/
def cylinderRoseOrderIso : Rose α ≃o cylinderRoseSet w where
  toEquiv := Equiv.ofBijective (cylinderRoseInclusion w)
    ⟨cylinderRoseInclusion_injective w, cylinderRoseInclusion_surjective w⟩
  map_rel_iff' := by intro x y; rfl

variable {P : Type u} [PartialOrder P] (f : P → CylBase w)

/-- The actual projection from the actual rose preimage to the actual rose. -/
def cylinderCoverRoseEnd (p : cylinderCoverRoseSet w f) :=
  (cylinderRoseOrderIso w).symm ⟨f p.val, p.property⟩

theorem cylinderCoverRoseEnd_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (cylinderCoverRoseEnd w f) :=
  (hf.restriction f (cylinderRoseSet w)).postcompose_orderIso (cylinderRoseOrderIso w).symm

omit [PartialOrder P] in
theorem cylinderCoverRoseEnd_projection p :
    cylIn (aHom w) (cylinderCoverRoseEnd w f p) = f p.val := congrArg Subtype.val ((cylinderRoseOrderIso w).apply_symm_apply ⟨f p.val, p.property⟩)

end

variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (f : P → PresPos w)

/-- The actual rose-preimage fibre is exactly the corresponding presentation-cover fibre. -/
def presCoverRoseFibreEquiv x :
    {p : cylinderCoverRoseSet w (coneAdjCoverBaseEnd f) //
      cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f) p = x} ≃
    {p : P // f p = iRose w x} where
  toFun p := ⟨p.val.val.val, by
    have h := cylinderCoverRoseEnd_projection w (coneAdjCoverBaseEnd f) p.val
    rw [p.property] at h
    exact (coneAdjCoverBaseEnd_spec f p.val.val).symm.trans (congrArg ConeAdj.inc h.symm)⟩
  invFun p := by
    let b : {p : P // f p ∈ coneAdjBaseSet} :=
      ⟨p.val, cylIn (aHom w) x, p.property.symm⟩
    have hb :=
      Sum.inl.inj ((coneAdjCoverBaseEnd_spec f b).trans p.property)
    let q : cylinderCoverRoseSet w (coneAdjCoverBaseEnd f) := ⟨b, x, hb⟩
    refine ⟨q, ?_⟩
    exact cylIn_injective (aHom w)
      ((cylinderCoverRoseEnd_projection w (coneAdjCoverBaseEnd f) q).trans hb)
  left_inv p := rfl
  right_inv p := rfl

variable (hf : IsPosetCover f)

section

include hf

/-- The actual preimage of the cylinder has no strict two-cycles. -/
theorem presCover_cylinder_preimage_cycle_zero
    c
    (hc : Comb.bdry2
      (strictOrderCx {p : P // f p ∈ coneAdjBaseSet}) c = 0) : c = 0 :=
  cylinderCover_two_cycle_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) c hc

/-- A genuine presentation-cover cycle whose triangles avoid the relator cone
vertices is zero. Thus relator-cone triangles detect every actual two-cycle. -/
theorem presCover_cycle_zero_of_cylinder_support c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hs : ∀ t ∈ c.support, f t.1.2.2 ∈ coneAdjBaseSet) : c = 0 := by
  let S := {p | f p ∈ coneAdjBaseSet}
  have hsup : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast := hs t ht
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  obtain ⟨d, hd, hdc⟩ := exists_strictSubposet_cycle S c hsup hc
  have hz := presCover_cylinder_preimage_cycle_zero w f hf d hdc
  simp_all

/-- Equality of relator-cone triangle coefficients detects equality of actual cover cycles. -/
theorem presCover_cycles_eq_of_cone_coefficients c d
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ t, f t.1.2.2 ∉ coneAdjBaseSet → c t = d t) : c = d := by
  have hcd : Comb.bdry2 (strictOrderCx P) (c - d) = 0 := by
    simp_all
  have hs : ∀ t ∈ (c - d).support, f t.1.2.2 ∈ coneAdjBaseSet := by
    grind [Finsupp.sub_apply]
  exact sub_eq_zero.mp (presCover_cycle_zero_of_cylinder_support w f hf (c - d) hcd hs)

end

/-- Actual two-cycles are detected by one genuine coefficient at each lifted relator apex. -/
theorem presCover_cycles_eq_of_first_coefficients
    (hpos : ∀ j, 0 < (w j).length) c d
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ v j hv,
      presCoverConeCircleChain w f hf v j hv c
        (relatorCircleEdge0 w j ⟨0, hpos j⟩) =
      presCoverConeCircleChain w f hf v j hv d
        (relatorCircleEdge0 w j ⟨0, hpos j⟩)) : c = d := by
  apply presCover_cycles_eq_of_cone_coefficients w f hf c d hc hd
  intro t ht
  cases hft : f t.1.2.2 with
  | inl x =>
    exfalso
    apply ht
    exact ⟨x, hft.symm⟩
  | inr j =>
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    exact presCoverConeTriangles_eq_of_first_coefficient w f hf t.1.2.2 j hft
      c d hc hd (hpos j) (he _ j hft) e

variable (hpos : ∀ j, 0 < (w j).length)

/-- Actual lifted relator apices, with their actual relator label. -/
def PresCoverRelator := {p : P × J // f p.1 = apexOf w p.2}

/-- The distinguished actual cone triangle over the first left attaching-circle incidence. -/
def presCoverRelatorTriangle (p : PresCoverRelator w f) :=
  strictConeTriangle p.1.1
    ((strictOrderEdgeEquiv
      (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)).symm
      (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))

theorem presCoverRelatorTriangle_injective :
    Function.Injective (presCoverRelatorTriangle w f hf hpos) := by
  intro p q he
  have hv : p.1.1 = q.1.1 := congrArg (fun t : StrictOrdTri P => t.1.2.2) he
  have hj : p.1.2 = q.1.2 := by
    apply Sum.inr_injective <;> exact p.2.symm.trans ((congrArg f hv).trans q.2)
  apply Subtype.ext <;> grind

/-- A genuine finite triangle chain yields a genuine finitely supported relator chain. -/
def presCoverRelatorChain :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PresCoverRelator w f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom
    (presCoverRelatorTriangle_injective w f hf hpos)).toIntLinearMap

theorem presCoverRelatorChain_apply c
    p :
    presCoverRelatorChain w f hf hpos c p = c (presCoverRelatorTriangle w f hf hpos p) := rfl

theorem presCoverRelatorChain_circle c
    p :
    presCoverRelatorChain w f hf hpos c p =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
        (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩) := by
  let e := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2 c
    (e.symm (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))
  change _ = c (presCoverRelatorTriangle w f hf hpos p) at he
  rw [presCoverRelatorChain_apply]
  rw [← he]
  change presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
    (e (e.symm (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))) = _
  rw [e.apply_symm_apply]

/-- The actual relator coordinates detect genuine two-cycles. -/
theorem presCoverRelatorChain_cycle_injective c d
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : presCoverRelatorChain w f hf hpos c = presCoverRelatorChain w f hf hpos d) :
    c = d := by
  apply presCover_cycles_eq_of_first_coefficients w f hf hpos c d hc hd
  intro v j hv
  have h := congrArg (fun z => z ⟨(v, j), hv⟩) he
  simpa only [presCoverRelatorChain_circle] using h

/-- The genuine strict two-cycle module embeds linearly in actual lifted-relator chains. -/
def presCoverCycleRelatorLinear :=
  (presCoverRelatorChain w f hf hpos).comp
    (LinearMap.ker (Comb.bdry2 (strictOrderCx P))).subtype

theorem presCoverCycleRelatorLinear_injective :
    Function.Injective (presCoverCycleRelatorLinear w f hf hpos) := by
  intro c d he
  simpa using presCoverRelatorChain_cycle_injective w f hf hpos c.val d.val (LinearMap.mem_ker.mp c.property) (LinearMap.mem_ker.mp d.property) he

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P] in
theorem strictBelowCongr_val {a b : P} (h : a = b) p :
    (strictBelowCongr h p).val = p.val := by
  cases h
  rfl

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb

section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

section
variable (f : P → PresPos w) (hf : IsPosetCover f)

section
variable (v : P) (j : J) (hv : f v = apexOf w j)

/-- The actual inverse circle coordinates project to the actual attaching-circle vertex. -/
theorem presCoverConeCircleOrderIso_symm_projection x :
    f ((presCoverConeCircleOrderIso w f hf v j hv).symm x).val = iCirc w x.val := by
  have hx := congrArg (fun y => (relatorCircleOrderIso w j y).val)
    ((presCoverConeCircleOrderIso w f hf v j hv).apply_symm_apply x)
  erw [OrderIso.apply_symm_apply, strictBelowCongr_val] at hx
  exact hx

/-- The actual first incidence triangle of a nonempty presentation relator. -/
def presRelatorFirstTriangle (hpos : ∀ j, 0 < (w j).length) j :=
  strictConeTriangle (apexOf w j)
    ((strictOrderEdgeEquiv (relatorCircleOrderIso w j))
      (relatorCircleEdge0 w j ⟨0, hpos j⟩))

/-- The coordinate triangle lies over the genuine first relator incidence triangle. -/
theorem presCoverRelatorTriangle_projection hpos
    p :
    (strictOrderCxMap f hf.strictMono).onF (presCoverRelatorTriangle w f hf hpos p) =
      presRelatorFirstTriangle w hpos p.1.2 := by
  apply Subtype.ext
  apply Prod.ext
  · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
      (relatorCirclePoint w p.1.2 ⟨0, hpos p.1.2⟩ CPos.cor)
  · apply Prod.ext
    · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
        (relatorCirclePoint w p.1.2 ⟨0, hpos p.1.2⟩ CPos.cedgL)
    · exact p.2

end

def presCoverCircleInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).val

theorem presCoverCircleInclusion_strictMono p :
    StrictMono (presCoverCircleInclusion w f hf p) :=
  fun _ _ h => (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.strictMono h

theorem presCoverCircleInclusion_injective p :
    Function.Injective (presCoverCircleInclusion w f hf p) := fun x y h => (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.injective (Subtype.ext h)

theorem presCoverCircleInclusion_lt_apex p
    x : presCoverCircleInclusion w f hf p x < p.1.1 :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).property

/-- The genuine finite triangle fan at an actual lifted relator apex. -/
def presCoverRelatorFan (p : PresCoverRelator w f) : StrictOrdTri P →₀ ℤ :=
  strictTopConeEdgeChain (presCoverCircleInclusion w f hf p)
    (presCoverCircleInclusion_strictMono w f hf p) p.1.1
    (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverRelatorFan_boundary p :
    Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) =
      chain1 (strictOrderCxMap (presCoverCircleInclusion w f hf p)
        (presCoverCircleInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2) :=
  strictTopConeEdgeChain_cycle_boundary _ _ _ _ _
    (relatorCircleFundamentalChain_cycle w p.1.2)

theorem presCoverRelatorFan_first hpos
    p :
    presCoverRelatorFan w f hf p (presCoverRelatorTriangle w f hf hpos p) = 1 := by
  erw [presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  have he := Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (presCoverCircleInclusion_injective w f hf p))
    (relatorCircleFundamentalChain w p.1.2)
    (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩)
  exact he.trans (relatorCircleFundamentalChain_edge0 w p.1.2 _)

/-- A genuine lifted fan has precisely the corresponding single relator coordinate. -/
theorem presCoverRelatorChain_fan hpos
    p :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFan w f hf p) = Finsupp.single p 1 := by
  ext q
  erw [presCoverRelatorChain_apply]
  by_cases h : q = p
  · simp_all [presCoverRelatorFan_first]
  · have hv : q.1.1 ≠ p.1.1 := by
      intro he
      apply h
      apply Subtype.ext
      apply Prod.ext he
      apply Sum.inr_injective <;> exact q.2.symm.trans ((congrArg f he).trans p.2)
    have hz := strictTopConeEdgeChain_eq_zero_off_top (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)
      (presCoverRelatorTriangle w f hf hpos q) hv
    erw [show presCoverRelatorFan w f hf p (presCoverRelatorTriangle w f hf hpos q) = 0 from hz]
    simp [h]

/-- A genuine integer-linear realization of finite lifted-relator chains by actual cone fans. -/
def presCoverRelatorFanChain :=
  Finsupp.linearCombination ℤ (presCoverRelatorFan w f hf)

/-- Actual finite cone-fan realization is a section of actual relator coordinates. -/
theorem presCoverRelatorChain_fanChain hpos
    c :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFanChain w f hf c) = c := by
  induction c using Finsupp.induction_linear <;> simp_all [presCoverRelatorFanChain, presCoverRelatorChain_fan]

theorem presCoverRelatorFan_circle p :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 (presCoverRelatorFan w f hf p) =
      relatorCircleFundamentalChain w p.1.2 := by
  ext e
  let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he : (presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE (E.symm e) = e :=
    E.apply_symm_apply e
  have hc := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2
    (presCoverRelatorFan w f hf p) (E.symm e)
  erw [he] at hc
  erw [hc]
  erw [presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (presCoverCircleInclusion_injective w f hf p))
    (relatorCircleFundamentalChain w p.1.2) e

theorem presCoverRelatorFan_circle_off p q (h : q ≠ p) :
    presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p) = 0 := by
  have hv : q.1.1 ≠ p.1.1 := by
    intro he
    apply h
    apply Subtype.ext
    apply Prod.ext he
    apply Sum.inr_injective <;> exact q.2.symm.trans ((congrArg f he).trans p.2)
  ext e
  let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf q.1.1 q.1.2 q.2)
  have he : (presCoverConeCircleHom w f hf q.1.1 q.1.2 q.2).onE (E.symm e) = e :=
    E.apply_symm_apply e
  have hc := presCoverConeCircleChain_apply w f hf q.1.1 q.1.2 q.2
    (presCoverRelatorFan w f hf p) (E.symm e)
  erw [he] at hc
  erw [hc, Finsupp.zero_apply]
  exact strictTopConeEdgeChain_eq_zero_off_top (presCoverCircleInclusion w f hf p)
    (presCoverCircleInclusion_strictMono w f hf p) p.1.1
    (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)
    (strictConeTriangle q.1.1 (E.symm e)) hv

/-- Every finite sum of genuine relator fans has its prescribed actual circle link. -/
theorem presCoverRelatorFanChain_circle c
    q :
    presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf c) =
      c q • relatorCircleFundamentalChain w q.1.2 := by
  induction c using Finsupp.induction_linear with
  | zero => simp [presCoverConeCircleChain]
  | add c d hc hd =>
    simp_all [presCoverConeCircleChain, map_add, Finsupp.add_apply, add_smul]
  | single p n =>
    erw [presCoverRelatorFanChain, Finsupp.linearCombination_single]
    have hs : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2
        (n • presCoverRelatorFan w f hf p) =
        n • presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p) := by
      simp only [presCoverConeCircleChain, map_smul]
    erw [hs]
    by_cases h : p = q
    · subst p
      erw [presCoverRelatorFan_circle]
      simp
    · erw [presCoverRelatorFan_circle_off w f hf p q (Ne.symm h)]
      simp [h]

variable (hpos : ∀ j, 0 < (w j).length)

/-- The genuine relator-fan realization recovers every cone link of an actual two-cycle. -/
theorem presCover_cycle_fan_circle c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) (p : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
        (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  rw [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle]
  exact relatorCircle_cycle_eq_smul_fundamental w p.1.2 _
    (presCoverConeCircleChain_cycle w f hf p.1.1 p.1.2 p.2 c hc) (hpos p.1.2)

/-- Subtracting the explicit fan realization of its coordinates leaves a genuine
finite chain entirely in the cylinder preimage. -/
theorem presCover_cycle_minus_fans_cylinder_support (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∀ t ∈ (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)).support,
      f t.1.2.2 ∈ coneAdjBaseSet := by
  intro t ht
  by_contra hn
  cases hft : f t.1.2.2 with
  | inl x => exact hn ⟨x, hft.symm⟩
  | inr j =>
    let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    have he := congrArg
      (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
      (presCover_cycle_fan_circle w f hf hpos c hc p)
    erw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
    have hz : (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) t = 0 := by
      erw [Finsupp.sub_apply]
      exact sub_eq_zero.mpr he
    exact (Finsupp.mem_support_iff.mp ht) hz

/-- Every actual cover two-cycle is its explicit finite relator fan plus an actual
finite triangle chain in the cylinder preimage. -/
theorem exists_presCover_cycle_cone_cylinder_decomposition (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ,
      Finsupp.mapDomain
        (fun t : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} =>
          (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF t) d =
      c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) := by
  let S := {p | f p ∈ coneAdjBaseSet}
  let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
  have hs : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast := presCover_cycle_minus_fans_cylinder_support w f hf hpos c hc t ht
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  let d := Finsupp.comapDomain (strictSubposetIncl S).onF r
    (strictSubposetIncl_onF_injective S).injOn
  refine ⟨d, ?_⟩
  exact Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
    fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht)

/-- The actual finite cylinder remainder has boundary equal to the negative actual
attaching-circle boundary of the coordinate fans. -/
theorem exists_presCover_cycle_cylinder_boundary (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ,
      chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) d =
        c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) ∧
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet})
        (Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet}) d) =
          -Comb.bdry2 (strictOrderCx P)
            (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  obtain ⟨d, hd⟩ := exists_presCover_cycle_cone_cylinder_decomposition w f hf hpos c hc
  refine ⟨d, hd, ?_⟩
  exact (bdry2_chain2
    (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) d).symm.trans (by
      change Comb.bdry2 (strictOrderCx P)
        (Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}).onF d) = _
      simp_all)

end

/-- The actual cylinder collapse kills the boundary of every genuine finite triangle chain. -/
theorem cylinderCover_collapse_boundary_zero {f : P → CylBase w}
    (hf : IsPosetCover f) c :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
      (Comb.bdry2 (strictOrderCx P) c) = 0 := by
  erw [← bdry2_normalizedStrictChain2, cylinderCover_normalized_collapse_zero, map_zero]

variable (f : P → PresPos w) (hf : IsPosetCover f)

/-- The genuine collapse on the actual cylinder preimage in a presentation cover. -/
def presCoverCylinderCollapse :=
  cylinderCoverCollapse w (coneAdjCoverBaseEnd_isPosetCover f hf)

theorem presCoverCylinderCollapse_monotone : Monotone (presCoverCylinderCollapse w f hf) :=
  cylinderCoverCollapse_monotone w (coneAdjCoverBaseEnd_isPosetCover f hf)

/-- The actual fan boundary of an actual cover two-cycle has a genuine cylinder
edge-chain lift whose actual collapsed chain is zero. -/
theorem exists_presCover_cycle_collapsed_fan_boundary
    hpos c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ,
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) b =
        Comb.bdry2 (strictOrderCx P)
          (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) ∧
      normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
        (presCoverCylinderCollapse_monotone w f hf) b = 0 := by
  obtain ⟨d, _, hb⟩ := exists_presCover_cycle_cylinder_boundary w f hf hpos c hc
  refine ⟨-Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet}) d,
    ?_, ?_⟩
  · simp_all
  · have hz := cylinderCover_collapse_boundary_zero w
      (coneAdjCoverBaseEnd_isPosetCover f hf) d
    exact (map_neg ..).trans ((congrArg Neg.neg hz).trans neg_zero)

/-- Each actual lifted attaching circle lies in the actual cylinder preimage. -/
def presCoverCircleCylinderInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : {p : P // f p ∈ coneAdjBaseSet} :=
  ⟨presCoverCircleInclusion w f hf p x,
    ⟨Sum.inr x.val, (presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2 x).symm⟩⟩

theorem presCoverCircleCylinderInclusion_strictMono p :
    StrictMono (presCoverCircleCylinderInclusion w f hf p) :=
  fun _ _ h => presCoverCircleInclusion_strictMono w f hf p h

/-- The actual attaching-circle boundary as a genuine chain in the cylinder preimage. -/
def presCoverCylinderRelatorBoundary (p : PresCoverRelator w f) :
    StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ :=
  chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverCylinderRelatorBoundary_inclusion p :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet})
      (presCoverCylinderRelatorBoundary w f hf p) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) := by
  erw [presCoverRelatorFan_boundary]
  change Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}).onE
    (Finsupp.mapDomain (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
      (presCoverCircleCylinderInclusion_strictMono w f hf p)).onE
      (relatorCircleFundamentalChain w p.1.2)) = _
  erw [← Finsupp.mapDomain_comp]
  rfl

/-- The actual attaching-boundary map on genuine finite lifted-relator chains. -/
def presCoverCylinderRelatorBoundaryChain :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ) :=
  Finsupp.linearCombination ℤ (presCoverCylinderRelatorBoundary w f hf)

theorem presCoverCylinderRelatorBoundaryChain_inclusion c :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet})
      (presCoverCylinderRelatorBoundaryChain w f hf c) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFanChain w f hf c) := by
  induction c using Finsupp.induction_linear <;> simp_all [presCoverCylinderRelatorBoundaryChain, presCoverCylinderRelatorBoundary_inclusion, presCoverRelatorFanChain]

/-- Actual cover two-cycle coordinates satisfy the actual collapsed attaching-boundary equation. -/
theorem presCover_cycle_collapsed_relator_boundary_zero
    hpos c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) = 0 := by
  obtain ⟨b, hb, hz⟩ := exists_presCover_cycle_collapsed_fan_boundary w f hf hpos c hc
  have he :=
    Finsupp.mapDomain_injective
      (strictSubposetIncl_onE_injective {p : P | f p ∈ coneAdjBaseSet})
      ((presCoverCylinderRelatorBoundaryChain_inclusion w f hf _).trans hb.symm)
  simp_all

section
variable (hpos : ∀ j, 0 < (w j).length)

/-! Cone-coordinate reduction for chains whose boundary lies in the cylinder.
This is a relative statement: the chain itself need not be a cycle. -/

theorem presCoverConeCircleChain_cycle_of_cylinder_boundary
    c
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) b)
    (p : PresCoverRelator w f) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w p.1.2))
      (presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c) = 0 := by
  have hr : strictRayChain p.1.1
      (chain1 (strictSubposetIncl {q : P | f q ∈ coneAdjBaseSet}) b) = 0 := by
    clear hb
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b d hb hd => simp only [map_add, hb, hd, add_zero]
    | single e n =>
      have hn : e.1.2.val ≠ p.1.1 := by
        intro he
        have hm := e.1.2.property
        erw [he, p.2] at hm
        rcases hm with ⟨a, ha⟩
        cases ha
      simp [chain1, strictSubposetIncl, strictOrderCxMap, strictRayChain, strictRayEdge, hn]
  change Comb.bdry1 _ (chain1 (presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2)
    (strictTopLinkChain p.1.1 c)) = 0
  erw [bdry1_chain1, ← strictTopLink_boundary p.1.1
    (presCover_apex_maximal w f hf p.1.1 p.1.2 p.2), hb, hr, map_zero]

/-- A chain with boundary in the cylinder has exactly one coefficient at each
actual relator apex, just as an absolute two-cycle does. -/
theorem presCover_relative_fan_circle
    c
    b
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) b)
    (p : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
        (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  rw [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle]
  exact relatorCircle_cycle_eq_smul_fundamental w p.1.2 _
    (presCoverConeCircleChain_cycle_of_cylinder_boundary w f hf c b hb p) (hpos p.1.2)

/-- Subtracting the actual coordinate fans leaves an actual finite cylinder chain. -/
theorem exists_presCover_relative_cone_cylinder_decomposition
    (c : StrictOrdTri P →₀ ℤ)
    b
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) b) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ,
      chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) d =
        c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) := by
  let S := {p | f p ∈ coneAdjBaseSet}
  let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
  have hs : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast : t.1.2.2 ∈ S := by
      by_contra hn
      cases hft : f t.1.2.2 with
      | inl x => tauto
      | inr j =>
        let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
        let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
          ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
        have he := congrArg
          (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
          (presCover_relative_fan_circle w f hf hpos c b hb p)
        erw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
        exact (Finsupp.mem_support_iff.mp ht) (sub_eq_zero.mpr he)
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  refine ⟨Finsupp.comapDomain (strictSubposetIncl S).onF r
    (strictSubposetIncl_onF_injective S).injOn, ?_⟩
  exact Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
    fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht)

/-- Relative fillings recover exactly the collapsed attaching boundary of their
actual relator coefficients. -/
theorem presCover_relative_collapsed_boundary
    c
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) b) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf) b =
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  obtain ⟨d, hd⟩ := exists_presCover_relative_cone_cylinder_decomposition w f hf hpos c b hb
  have he : Comb.bdry2 (strictOrderCx _) d =
      b - presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c) := by
    apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective
      {p : P | f p ∈ coneAdjBaseSet})
    change chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet})
      (Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet}) d) =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) _
    calc
      _ = Comb.bdry2 (strictOrderCx P)
          (chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) d) :=
        (bdry2_chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) d).symm
      _ = _ := by
        simp_all [presCoverCylinderRelatorBoundaryChain_inclusion]
  have hz := cylinderCover_collapse_boundary_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) d
  rw [he, map_sub] at hz
  exact sub_eq_zero.mp hz

end

theorem presCoverCylinderRelatorBoundary_cycle p :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet})
      (presCoverCylinderRelatorBoundary w f hf p) = 0 := by
  change Comb.bdry1 _ (chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)) _) = 0
  simp [bdry1_chain1, relatorCircleFundamentalChain_cycle]

theorem presCoverCylinderRelatorBoundaryChain_cycle c :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet})
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0 := by
  induction c using Finsupp.induction_linear <;> simp_all [presCoverCylinderRelatorBoundaryChain, presCoverCylinderRelatorBoundary_cycle]

/-- A relator vector with actual collapsed boundary zero has an actual finite cylinder filling. -/
theorem exists_presCover_relator_cylinder_filling c
    (hc : normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ,
      Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet}) d =
        presCoverCylinderRelatorBoundaryChain w f hf c := by
  obtain ⟨d, hd⟩ := strict_oneCycle_comparable_boundary id (presCoverCylinderCollapse w f hf)
    monotone_id (presCoverCylinderCollapse_monotone w f hf)
    ((coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
      (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)))
    (presCoverCylinderRelatorBoundaryChain w f hf c)
    (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)
  erw [hc, normalizedStrictChain1_id, zero_sub] at hd
  exact ⟨-d, by simp_all⟩

/-- Actual cylinder triangle chains have zero genuine relator coordinates. -/
theorem presCoverRelatorChain_cylinder_zero hpos
    (c : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet} →₀ ℤ) :
    presCoverRelatorChain w f hf hpos
      (chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    change presCoverRelatorChain w f hf hpos
      (Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}).onF
        (Finsupp.single t n)) = 0
    erw [Finsupp.mapDomain_single]
    ext p
    erw [presCoverRelatorChain_apply, Finsupp.zero_apply]
    have hn : (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}).onF t ≠
        presCoverRelatorTriangle w f hf hpos p := by
      intro he
      have hv := congrArg (fun r : StrictOrdTri P => f r.1.2.2) he
      change f t.1.2.2.val = f p.1.1 at hv
      have hp := t.1.2.2.property
      simp_all [hv, p.2, coneAdjBaseSet, ConeAdj.inc, apexOf, ConeAdj.apex]
    simp [hn]

/-- Actual collapsed-boundary cycles are realized by genuine finite cover two-cycles. -/
theorem exists_presCover_cycle_of_collapsed_relator_boundary
    hpos c
    (hc : normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0) :
    ∃ z : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) z = 0 ∧
      presCoverRelatorChain w f hf hpos z = c := by
  obtain ⟨d, hd⟩ := exists_presCover_relator_cylinder_filling w f hf c hc
  let I := strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet}
  let L : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} → StrictOrdTri P :=
    fun t => ⟨(t.1.1.val, t.1.2.1.val, t.1.2.2.val), t.2⟩
  let u := Finsupp.mapDomain L d
  have hb : Comb.bdry2 (strictOrderCx P) u =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFanChain w f hf c) :=
    (bdry2_chain2 I d).trans ((congrArg (chain1 I) hd).trans
      (presCoverCylinderRelatorBoundaryChain_inclusion w f hf c))
  have hu : presCoverRelatorChain w f hf hpos u = 0 :=
    presCoverRelatorChain_cylinder_zero w f hf hpos d
  refine ⟨presCoverRelatorFanChain w f hf c - u, ?_, ?_⟩
  · simp_all
  · simp_all [presCoverRelatorChain_fanChain]

variable (hpos : ∀ j, 0 < (w j).length)

/-- The genuine collapsed attaching-boundary linear map on actual finite lifted relators. -/
def presCoverCollapsedRelatorBoundary :=
  (normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
    (presCoverCylinderCollapse_monotone w f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Actual genuine two-cycle coordinates take values in the proved collapsed-boundary kernel. -/
def presCoverCycleRelatorKernelMap :=
  (presCoverCycleRelatorLinear w f hf hpos).codRestrict
    (LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf))
    fun c => LinearMap.mem_ker.mpr
      (presCover_cycle_collapsed_relator_boundary_zero w f hf hpos c.val
        (LinearMap.mem_ker.mp c.property))

theorem presCoverCycleRelatorKernelMap_injective :
    Function.Injective (presCoverCycleRelatorKernelMap w f hf hpos) := by
  intro c d he
  apply presCoverCycleRelatorLinear_injective w f hf hpos
  exact congrArg Subtype.val he

theorem presCoverCycleRelatorKernelMap_surjective :
    Function.Surjective (presCoverCycleRelatorKernelMap w f hf hpos) := by
  intro c
  obtain ⟨z, hz, he⟩ := exists_presCover_cycle_of_collapsed_relator_boundary w f hf hpos c.val
    (LinearMap.mem_ker.mp c.property)
  exact ⟨⟨z, LinearMap.mem_ker.mpr hz⟩, Subtype.ext he⟩

/-- Genuine presentation-cover two-cycles are linearly equivalent to the kernel of
its actual collapsed attaching-boundary map, with no assumed comparison premise. -/
def presCoverCycleRelatorKernelEquiv :=
  LinearEquiv.ofBijective (presCoverCycleRelatorKernelMap w f hf hpos)
    ⟨presCoverCycleRelatorKernelMap_injective w f hf hpos,
      presCoverCycleRelatorKernelMap_surjective w f hf hpos⟩

end

section
variable {α J : Type u} {G : Type v} [Group G] (w : J → List (α × Bool))
  (hpos : ∀ j, 0 < (w j).length) (gen : α → G) (hrel : ∀ j, wordVal gen (w j) = 1)

/-- Reading the actual midpoint of an actual lifted relator gives its actual signed prefix. -/
theorem presUniversalRelator_midpoint_reading
    p
    k :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCircleInclusion (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p
        (relatorCirclePoint w p.val.2 k CPos.cmid)) =
      (presCoc w gen hrel).readVertex (ptBase w) p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹)) := by
  apply presUniversal_midpoint_reading w gen hrel (ptBase w) p.val.2 k.val _
    (List.getElem?_eq_getElem k.isLt)
  · exact (presCoverCircleInclusion_lt_apex w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos) p _).le
  · exact presCoverConeCircleOrderIso_symm_projection w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos) p.val.1 p.val.2 p.property _
  · exact p.property

/-- The actual collapse in the universal presentation cover preserves actual vertex reading. -/
theorem presUniversalCylinderCollapse_reading
    p :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCylinderCollapse w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p).val =
        (presCoc w gen hrel).readVertex (ptBase w) p.val := by
  let f := uOrderEnd (a := ptBase w)
  let hf := presUniversalEnd_isPosetCover w hpos
  let q := presCoverCylinderCollapse w f hf p
  have hle :=
    (coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
      (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)) p
  erw [(presCoc w gen hrel).readVertex_of_le (ptBase w) p.val q.val hle]
  change (presCoc w gen hrel).readVertex (ptBase w) p.val *
    (presCoc w gen hrel).val (f p.val) (f q.val) = _
  rw [← coneAdjCoverBaseEnd_spec f p, ← coneAdjCoverBaseEnd_spec f q]
  change (presCoc w gen hrel).readVertex (ptBase w) p.val *
    roseVal gen (cylRetr (aHom w) (coneAdjCoverBaseEnd f p))
      (cylRetr (aHom w) (coneAdjCoverBaseEnd f q)) = _
  have hq : coneAdjCoverBaseEnd f q = cylCollapse (aHom w) (coneAdjCoverBaseEnd f p) :=
    cylinderCoverCollapse_projection w (coneAdjCoverBaseEnd_isPosetCover f hf) p
  rw [hq]
  change (presCoc w gen hrel).readVertex (ptBase w) p.val *
    roseVal gen (cylRetr (aHom w) (coneAdjCoverBaseEnd f p))
      (cylRetr (aHom w) (coneAdjCoverBaseEnd f p)) = _
  simp

/-- The actual collapsed lifted-relator midpoint has the same signed prefix reading. -/
theorem presUniversalRelator_collapsed_midpoint_reading
    p
    k :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCylinderCollapse w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos)
        (presCoverCircleCylinderInclusion w uOrderEnd
          (presUniversalEnd_isPosetCover w hpos) p
          (relatorCirclePoint w p.val.2 k CPos.cmid))).val =
      (presCoc w gen hrel).readVertex (ptBase w) p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹)) := by
  rw [presUniversalCylinderCollapse_reading w hpos gen hrel]
  exact presUniversalRelator_midpoint_reading w hpos gen hrel p k

end

variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (f : P → PresPos w)
  (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- An actual single coordinate triangle has exactly its single lifted-apex coefficient. -/
theorem presCoverRelatorChain_single_triangle p n :
    presCoverRelatorChain w f hf hpos
      (Finsupp.single (presCoverRelatorTriangle w f hf hpos p) n) = Finsupp.single p n := Finsupp.comapDomain_single (presCoverRelatorTriangle w f hf hpos) p n
    (presCoverRelatorTriangle_injective w f hf hpos).injOn

/-- Actual triangles outside all coordinate-triangle fibres contribute no relator coefficients. -/
theorem presCoverRelatorChain_single_off_coordinates t n
    (ht : ∀ j, (strictOrderCxMap f hf.strictMono).onF t ≠ presRelatorFirstTriangle w hpos j) :
    presCoverRelatorChain w f hf hpos (Finsupp.single t n) = 0 := by
  ext p
  rw [presCoverRelatorChain_apply]
  have hn : t ≠ presCoverRelatorTriangle w f hf hpos p := by
    intro he
    apply ht p.val.2
    rw [he]
    exact presCoverRelatorTriangle_projection w f hf hpos p
  simp [hn]

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] in
theorem strictOrderCxMap_onF_injective (k : P → Q) hm
    (hi : Function.Injective k) : Function.Injective (strictOrderCxMap k hm).onF := by
  intro t s he
  apply Subtype.ext
  apply Prod.ext
  · exact hi (congrArg (fun r : StrictOrdTri Q => r.1.1) he)
  · apply Prod.ext
    · exact hi (congrArg (fun r : StrictOrdTri Q => r.1.2.1) he)
    · exact hi (congrArg (fun r : StrictOrdTri Q => r.1.2.2) he)

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb in
variable {α J P Q : Type u} [PartialOrder P] [PartialOrder Q] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length) in
/-- The distinguished coordinate triangle is the unique triangle over its actual
first incidence with its actual apex. -/
theorem presCoverRelatorTriangle_unique p t
    (ht : (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hpos p.1.2)
    (hv : t.1.2.2 = p.1.1) : t = presCoverRelatorTriangle w f hf hpos p := by
  let r := presCoverRelatorTriangle w f hf hpos p
  have he :=
    ht.trans (presCoverRelatorTriangle_projection w f hf hpos p).symm
  have hfa := congrArg (fun s : StrictOrdTri (PresPos w) => s.1.1) he
  have hfb := congrArg (fun s : StrictOrdTri (PresPos w) => s.1.2.1) he
  have ha := hf.down_inj (a := p.1.1)
    (hv ▸ (t.2.1.le.trans t.2.2.le)) (r.2.1.le.trans r.2.2.le) hfa
  have hb := hf.down_inj (a := p.1.1) (hv ▸ t.2.2.le) r.2.2.le hfb
  exact Subtype.ext (Prod.ext ha (Prod.ext hb hv))

end FiniteChains.PresModel

namespace FiniteChains.PresModel.PresWordEmbedding

open Comb
variable {α β J K P Q : Type u} [PartialOrder P] [PartialOrder Q] {w : J → List (α × Bool)}
  {v : K → List (β × Bool)} (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length)
  (hv : ∀ j, 0 < (v j).length)

/-- Renaming a presentation preserves its distinguished relator triangle. -/
theorem firstTriangle_map j :
    (strictOrderCxMap h.posMap h.posMap.strictMono).onF (presRelatorFirstTriangle w hw j) =
      presRelatorFirstTriangle v hv (h.cell j) := rfl

/-- A triangle mapped to a distinguished relator triangle was already one,
with the corresponding original relator label. -/
theorem firstTriangle_preimage t j
    (ht : (strictOrderCxMap h.posMap h.posMap.strictMono).onF t = presRelatorFirstTriangle v hv j) :
    ∃ i : J, h.cell i = j ∧ t = presRelatorFirstTriangle w hw i := by
  have he : h.posFun t.val.2.2 = apexOf v j := congrArg (fun s => s.val.2.2) ht
  have hj : ∃ i : J, h.cell i = j := by
    cases hp : t.val.2.2 with
    | inr i => grind [posFun, apexOf, ConeAdj.apex]
    | inl p => cases p <;> simp only [hp, posFun] at he <;> cases he
  obtain ⟨i, rfl⟩ := hj
  refine ⟨i, rfl, ?_⟩
  apply strictOrderCxMap_onF_injective h.posMap h.posMap.strictMono h.posMap.injective
  exact ht.trans (h.firstTriangle_map hw hv i).symm

variable (f : P → PresPos w) (hf : IsPosetCover f) (g : Q → PresPos v) (hg : IsPosetCover g)
  (k : P → Q) (hk : StrictMono k) (hc : ∀ p, g (k p) = h.posMap (f p))

/-- The actual map of lifted relator apices, with labels renamed by the inclusion. -/
def coverRelatorMap (p : PresCoverRelator w f) : PresCoverRelator v g :=
  ⟨(k p.val.1, h.cell p.val.2), (hc p.val.1).trans (congrArg h.posMap p.property)⟩

include hc in
theorem coverTriangle_projection t :
    (strictOrderCxMap g hg.strictMono).onF ((strictOrderCxMap k hk).onF t) =
      (strictOrderCxMap h.posMap h.posMap.strictMono).onF
        ((strictOrderCxMap f hf.strictMono).onF t) := by
  apply Subtype.ext
  exact Prod.ext (hc _) (Prod.ext (hc _) (hc _))

/-- The lift respects the distinguished triangles even when the induced group
map, and hence the map of universal-cover vertices, is not injective. -/
theorem coverRelatorTriangle_map p :
    (strictOrderCxMap k hk).onF (presCoverRelatorTriangle w f hf hw p) =
      presCoverRelatorTriangle v g hg hv (h.coverRelatorMap f g k hc p) := by
  apply presCoverRelatorTriangle_unique v g hg hv
  · erw [h.coverTriangle_projection f hf g hg k hk hc,
      presCoverRelatorTriangle_projection, h.firstTriangle_map]
    rfl
  · rfl

/-- Every finite relator-coordinate chain transforms by the actual lifted map.
No injectivity or surjectivity of the map between covers is assumed. -/
theorem coverRelatorChain_map c :
    presCoverRelatorChain v g hg hv (chain2 (strictOrderCxMap k hk) c) =
      Finsupp.mapDomain (h.coverRelatorMap f g k hc) (presCoverRelatorChain w f hf hw c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc' hd' =>
    simp only [map_add, Finsupp.mapDomain_add, hc', hd']
  | single t n =>
    change presCoverRelatorChain v g hg hv
      (Finsupp.mapDomain (strictOrderCxMap k hk).onF (Finsupp.single t n)) = _
    erw [Finsupp.mapDomain_single]
    by_cases ht : ∃ j, (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hw j
    · obtain ⟨j, hj⟩ := ht
      let p : PresCoverRelator w f :=
        ⟨(t.val.2.2, j), congrArg (fun s : StrictOrdTri (PresPos w) => s.val.2.2) hj⟩
      have he : t = presCoverRelatorTriangle w f hf hw p :=
        presCoverRelatorTriangle_unique w f hf hw p t hj rfl
      erw [he, h.coverRelatorTriangle_map hw hv f hf g hg k hk hc,
        presCoverRelatorChain_single_triangle, presCoverRelatorChain_single_triangle,
        Finsupp.mapDomain_single]
    · erw [presCoverRelatorChain_single_off_coordinates w f hf hw t n
        (fun j hj => ht ⟨j, hj⟩), Finsupp.mapDomain_zero]
      apply presCoverRelatorChain_single_off_coordinates
      intro j hj
      erw [h.coverTriangle_projection f hf g hg k hk hc] at hj
      obtain ⟨i, _, hi⟩ := h.firstTriangle_preimage hw hv _ j hj
      exact ht ⟨i, hi⟩

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.PresModel

open Comb in
variable {α J : Type u} (w : J → List (α × Bool)) (j : J) in
/-- The actual attaching map preserves strict comparability on each valid relator circle. -/
theorem relatorCircleAttaching_strictMono :
    StrictMono fun x : RelatorCircle w j => aFun w x.val := by
  have he : ∀ e : StrictOrdEdge (RelatorCircle w j),
      aFun w e.val.1.val < aFun w e.val.2.val := by
    intro e
    obtain ⟨k, he⟩ := relatorCircle_edge_cases w j e
    obtain ⟨a, ha⟩ := exists_get_of_lt w k.isLt
    rcases he with rfl | rfl | rfl | rfl
    · erw [aFun_pt_cor, aFun_pt_cedgL_of_get w ha]
      solve_by_elim
    · erw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgL_of_get w ha]
      solve_by_elim
    · erw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgR_of_get w ha]
      solve_by_elim
    · erw [aFun_pt_cor, aFun_pt_cedgR_of_get w ha]
      solve_by_elim
  intro x y h
  exact he ⟨(x, y), h⟩

section
variable {α β J K : Type u} [DecidableEq α] [DecidableEq β]

/-- Reduced words with a cancelling pair. Choosing a compatible generator makes
these nonempty representatives commute literally with generator embeddings. -/
def presCanonicalWords (ρ : J → FreeGroup α) a j :=
  (ρ j).toWord ++ [(a, true), (a, false)]

theorem presCanonicalWords_ne_nil ρ (a : α) (j : J) :
    presCanonicalWords ρ a j ≠ [] := by
  simp [presCanonicalWords]

theorem presCanonicalWords_positive ρ (a : α) (j : J) :
    0 < (presCanonicalWords ρ a j).length := by
  simp [presCanonicalWords]

theorem mk_presCanonicalWords ρ (a : α) (j : J) :
    FreeGroup.mk (presCanonicalWords ρ a j) = ρ j := by
  have hc : FreeGroup.mk [(a, true), (a, false)] = 1 := by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    exact mul_inv_cancel _
  rw [presCanonicalWords, ← FreeGroup.mul_mk, hc, mul_one, FreeGroup.mk_toWord]

theorem presCanonicalWords_map ρ σ
    (f : α ↪ β) (g : J ↪ K) (h : ∀ j, σ (g j) = FreeGroup.map f (ρ j))
    a j :
    presCanonicalWords σ (f a) (g j) =
      (presCanonicalWords ρ a j).map fun p => (f p.1, p.2) := by
  grind [presCanonicalWords, FiniteChains.toWord_map]

/-- A labelled inclusion of group presentations now gives a literal word embedding,
with no independent compatibility assumption on the representatives. -/
def canonicalPresWordEmbedding ρ σ
    (f : α ↪ β) (g : J ↪ K) (h : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) a :
    PresWordEmbedding (presCanonicalWords ρ a) (presCanonicalWords σ (f a)) where
  gen := f
  cell := g
  word := presCanonicalWords_map ρ σ f g h a

end

open Comb
variable {α P : Type u} [PartialOrder P] (f : P → Rose α) (hf : IsPosetCover f)

/-- Exactly the two actual lifted incidences enter each actual rose edge-end vertex. -/
theorem roseCover_incoming_edge_cases q i b hq
    e (ht : e.1.2 = q) :
    e = hf.strictEdgeLiftTo (roseBaseEdge i b) q hq ∨
      e = hf.strictEdgeLiftTo (roseMidEdge i b) q hq := by
  obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hp :=
      (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.2) he).symm.trans
        ((congrArg f ht).trans hq)
    obtain ⟨hk, hs⟩ := Rose.edg.inj hp
    subst k
    subst s
    exact Or.inl (hf.strictEdgeLiftTo_unique (roseBaseEdge i b) q hq e he ht)
  · have hp :=
      (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.2) he).symm.trans
        ((congrArg f ht).trans hq)
    obtain ⟨hk, hs⟩ := Rose.edg.inj hp
    subst k
    subst s
    exact Or.inr (hf.strictEdgeLiftTo_unique (roseMidEdge i b) q hq e he ht)

/-- Exactly the two actual lifted midpoint incidences leave an actual midpoint vertex. -/
theorem roseCover_mid_outgoing_edge_cases v i hv
    e (hs : e.1.1 = v) :
    e = hf.strictEdgeLiftFrom (roseMidEdge i false) v hv ∨
      e = hf.strictEdgeLiftFrom (roseMidEdge i true) v hv := by
  obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hp :=
      (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.1) he).symm.trans
        ((congrArg f hs).trans hv)
    cases hp
  · have hp :=
      (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.1) he).symm.trans
        ((congrArg f hs).trans hv)
    have hk := Rose.mid.inj hp
    subst k
    have hl := hf.strictEdgeLiftFrom_unique (roseMidEdge i b) v hv e he hs
    cases b <;> simp_all

section

include hf

/-- No actual strict edge enters a lifted rose midpoint. -/
theorem roseCover_mid_no_incoming v i (hv : f v = Rose.mid i)
    (e : StrictOrdEdge P) : e.1.2 ≠ v := by
  intro ht
  obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he <;>
    have hp := (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.2) he).symm.trans
      ((congrArg f ht).trans hv) <;> cases hp

/-- No actual strict edge leaves a lifted rose edge-end. -/
theorem roseCover_end_no_outgoing q i b
    (hq : f q = Rose.edg i b) (e : StrictOrdEdge P) : e.1.1 ≠ q := by
  intro hs
  obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he <;>
    have hp := (congrArg (fun r : StrictOrdEdge (Rose α) => r.1.1) he).symm.trans
      ((congrArg f hs).trans hq) <;> cases hp

end

/-- The midpoint boundary equation for the actual finite chain complex of a rose cover. -/
theorem roseCover_boundary_mid v i hv
    c :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c v =
      -c (hf.strictEdgeLiftFrom (roseMidEdge i false) v hv) -
        c (hf.strictEdgeLiftFrom (roseMidEdge i true) v hv) := by
  let l := hf.strictEdgeLiftFrom (roseMidEdge i false) v hv
  let r := hf.strictEdgeLiftFrom (roseMidEdge i true) v hv
  have hl : l.1.1 = v := rfl
  have hr : r.1.1 = v := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg (strictOrderCxMap f hf.strictMono).onE h
    rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
    have hb := congrArg (fun e : StrictOrdEdge (Rose α) => e.1.2) hp
    cases hb
  change FiniteChains.Comb.bdry1 (strictOrderCx P) c v = -c l - c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    rw [bdry1_single]
    have ht := roseCover_mid_no_incoming f hf v i hv e
    by_cases he : e = l
    · subst e
      simp [strictOrderCx, ht, hl, hne.symm]
    · by_cases her : e = r
      · subst e
        simp [strictOrderCx, ht, hr, hne]
      · have hs : e.1.1 ≠ v := fun h => (roseCover_mid_outgoing_edge_cases f hf v i hv e h).elim he her
        simp [strictOrderCx, ht, hs, he, her]

/-- The edge-end boundary equation for the actual finite chain complex of a rose cover. -/
theorem roseCover_boundary_end q i b hq
    c :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c q =
      c (hf.strictEdgeLiftTo (roseBaseEdge i b) q hq) +
        c (hf.strictEdgeLiftTo (roseMidEdge i b) q hq) := by
  let l := hf.strictEdgeLiftTo (roseBaseEdge i b) q hq
  let r := hf.strictEdgeLiftTo (roseMidEdge i b) q hq
  have hl : l.1.2 = q := rfl
  have hr : r.1.2 = q := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg (strictOrderCxMap f hf.strictMono).onE h
    rw [hf.strictEdgeLiftTo_projection, hf.strictEdgeLiftTo_projection] at hp
    have hb := congrArg (fun e : StrictOrdEdge (Rose α) => e.1.1) hp
    cases hb
  change FiniteChains.Comb.bdry1 (strictOrderCx P) c q = c l + c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    rw [bdry1_single]
    have hs := roseCover_end_no_outgoing f hf q i b hq e
    by_cases he : e = l
    · subst e
      simp [strictOrderCx, hs, hl, hne.symm]
    · by_cases her : e = r
      · subst e
        simp [strictOrderCx, hs, hr, hne]
      · have ht : e.1.2 ≠ q := fun h => (roseCover_incoming_edge_cases f hf q i b hq e h).elim he her
        simp [strictOrderCx, ht, hs, he, her]

/-- Selected coordinates detect finite chains whose boundary is supported on the base fibre. -/
theorem roseCover_chain_eq_zero_of_boundary_off_base (c : StrictOrdEdge P →₀ ℤ)
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0)
    (hz : ∀ e i,
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true → c e = 0) : c = 0 := by
  have hm : ∀ e i b,
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i b → c e = 0 := by
    intro e i b he
    cases b with
    | true => exact hz e i he
    | false =>
      have hv : f e.1.1 = Rose.mid i :=
        congrArg (fun r : StrictOrdEdge (Rose α) => r.1.1) he
      have hl := hf.strictEdgeLiftFrom_unique (roseMidEdge i false) e.1.1 hv e he rfl
      have hr := hz (hf.strictEdgeLiftFrom (roseMidEdge i true) e.1.1 hv) i
        (hf.strictEdgeLiftFrom_projection ..)
      have hb := roseCover_boundary_mid f hf e.1.1 i hv c
      have hn : f e.1.1 ≠ Rose.base := by rw [hv]; intro h; cases h
      erw [hc e.1.1 hn, ← hl, hr] at hb
      omega
  ext e
  obtain ⟨i, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hq : f e.1.2 = Rose.edg i b :=
      congrArg (fun r : StrictOrdEdge (Rose α) => r.1.2) he
    have hl := hf.strictEdgeLiftTo_unique (roseBaseEdge i b) e.1.2 hq e he rfl
    have hr := hm (hf.strictEdgeLiftTo (roseMidEdge i b) e.1.2 hq) i b
      (hf.strictEdgeLiftTo_projection ..)
    have hb := roseCover_boundary_end f hf e.1.2 i b hq c
    have hn : f e.1.2 ≠ Rose.base := by rw [hq]; intro h; cases h
    erw [hc e.1.2 hn, ← hl, hr] at hb
    simpa using! hb.symm
  · exact hm e i b he

/-- Realize arbitrary finite selected coefficients by genuine generator chains. -/
def roseCoverRealizeGeneratorCoordinates :=
  Finsupp.linearCombination ℤ fun e =>
    roseCoverGeneratorChain f hf ((roseCoverMidpointEdgeEquiv f hf).symm e)

/-- Realization recovers exactly the prescribed actual selected coefficients. -/
theorem roseCoverRealizeGeneratorCoordinates_coordinates
    c :
    roseCoverGeneratorCoordinates f hf (roseCoverRealizeGeneratorCoordinates f hf c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_coordinates]
    change n • Finsupp.single ((roseCoverMidpointEdgeEquiv f hf)
      ((roseCoverMidpointEdgeEquiv f hf).symm e)) 1 = _
    simp

/-- Every realized finite generator chain has zero boundary outside the actual base fibre. -/
theorem roseCoverRealizeGeneratorCoordinates_boundary_off_base
    c v (hv : f v ≠ Rose.base) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) (roseCoverRealizeGeneratorCoordinates f hf c) v = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, add_zero]
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_boundary]
    let p := (roseCoverMidpointEdgeEquiv f hf).symm e
    have hn : ∀ b, v ≠ (roseCoverMidpointBaseEdge f hf p b).val.1 := by
      intro b he
      apply hv
      have hp := hf.strictEdgeLiftTo_projection (roseBaseEdge p.val.2 b)
        (roseCoverMidpointEndEdge f hf p b).val.2
        (congrArg (fun r : StrictOrdEdge (Rose α) => r.val.2)
          (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 b) p.val.1 p.property))
      exact (congrArg f he).trans (congrArg (fun r : StrictOrdEdge (Rose α) => r.val.1) hp)
    simp only [Finsupp.smul_apply, Finsupp.sub_apply]
    erw [Finsupp.single_eq_of_ne (hn true), Finsupp.single_eq_of_ne (hn false)]
    simp

/-- Every finite chain with boundary supported on the base fibre is reconstructed from its actual coordinates. -/
theorem roseCover_chain_reconstruct c
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0) :
    roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c := by
  apply sub_eq_zero.mp
  apply roseCover_chain_eq_zero_of_boundary_off_base f hf
  · intro v hv
    rw [map_sub, Finsupp.sub_apply,
      roseCoverRealizeGeneratorCoordinates_boundary_off_base f hf _ v hv, hc v hv, sub_self]
  · intro e i he
    have h := congrArg (fun z : roseCoverGeneratorEdges f hf →₀ ℤ => z ⟨e, i, he⟩)
      (roseCoverRealizeGeneratorCoordinates_coordinates f hf (roseCoverGeneratorCoordinates f hf c))
    rw [Finsupp.sub_apply]
    exact sub_eq_zero.mpr h

/-- Genuine finite one-cycles are reconstructed from their actual selected incidence coefficients. -/
theorem roseCover_cycle_reconstruct c
    (hc : FiniteChains.Comb.bdry1 (strictOrderCx P) c = 0) :
    roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c := by
  apply roseCover_chain_reconstruct f hf c <;> simp_all

/-- For genuine cycles the actual selected coordinate equation is equivalent to chain vanishing. -/
theorem roseCover_cycle_eq_zero_iff_coordinates c
    (hc : FiniteChains.Comb.bdry1 (strictOrderCx P) c = 0) :
    c = 0 ↔ roseCoverGeneratorCoordinates f hf c = 0 := by
  constructor
  · simp_all
  · intro h
    have hr := roseCover_cycle_reconstruct f hf c hc
    simp_all

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P] in
/-- Actual collapse normalization commutes with the edge boundary. -/
theorem bdry1_normalizedStrictChain1 g hg
    c :
    Comb.bdry1 (strictOrderCx P) (normalizedStrictChain1 g hg c) =
      Finsupp.mapDomain g (Comb.bdry1 (strictOrderCx P) c) := by
  change Comb.bdry1 (strictOrderCx P)
    (normalizeOrdChain1 (chain1 (orderCxMap g hg) (chain1 (strictOrderIncl P) c))) = _
  erw [bdry1_normalizeOrdChain1, bdry1_chain1, bdry1_chain1]
  change Finsupp.mapDomain g (Finsupp.mapDomain id _) = _
  erw [Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

section
variable (f : P → CylBase w) (hf : IsPosetCover f)

/-- The actual collapsed finite edge chain, linearly pulled back to the actual rose preimage. -/
def cylinderCoverCollapsedRoseChain :=
  (Finsupp.lcomapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
    (strictSubposetIncl_onE_injective _)).comp
      (normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf))

/-- Including the actual rose chain recovers exactly the genuine normalized collapsed chain. -/
theorem cylinderCoverCollapsedRoseChain_inclusion c :
    chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c) =
        normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf) c := by
  change Finsupp.mapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
    (Finsupp.comapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
      _ (strictSubposetIncl_onE_injective _).injOn) = _
  apply Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onE_injective _)
  intro e he
  have hs := cylinderCoverCollapsedChain_support_rose w f hf c e he
  exact ⟨⟨(⟨e.val.1, hs.1⟩, ⟨e.val.2, hs.2⟩), e.property⟩, Subtype.ext rfl⟩

/-- An actual collapsed one-cycle is a genuine one-cycle on the actual rose preimage. -/
theorem cylinderCoverCollapsedRoseChain_cycle c
    (hc : Comb.bdry1 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c) = 0 := by
  apply Finsupp.mapDomain_injective Subtype.val_injective
  change chain0 (strictSubposetIncl (cylinderCoverRoseSet w f))
    (Comb.bdry1 (strictOrderCx (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c)) = _
  erw [← bdry1_chain1, cylinderCoverCollapsedRoseChain_inclusion,
    bdry1_normalizedStrictChain1, hc, Finsupp.mapDomain_zero]

/-- The actual surviving generator-incidence coordinates of a collapsed cylinder chain. -/
def cylinderCoverCollapsedGeneratorCoordinates :=
  (roseCoverGeneratorCoordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf)).comp
      (cylinderCoverCollapsedRoseChain w f hf)

/-- For genuine one-cycles the collapsed chain vanishes exactly when its actual generator coordinates vanish. -/
theorem cylinderCoverCollapsedChain_eq_zero_iff_coordinates c
    (hc : Comb.bdry1 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf) c = 0 ↔
      cylinderCoverCollapsedGeneratorCoordinates w f hf c = 0 := by
  have hi := cylinderCoverCollapsedRoseChain_inclusion w f hf c
  have he : normalizedStrictChain1 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c = 0 ↔ cylinderCoverCollapsedRoseChain w f hf c = 0 := by
    constructor
    · intro h
      apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective (cylinderCoverRoseSet w f))
      change chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
        (cylinderCoverCollapsedRoseChain w f hf c) = Finsupp.mapDomain _ 0
      erw [hi, h, Finsupp.mapDomain_zero]
    · intro h
      erw [← hi, h, map_zero]
  exact he.trans (roseCover_cycle_eq_zero_iff_coordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf) (cylinderCoverCollapsedRoseChain w f hf c)
      (cylinderCoverCollapsedRoseChain_cycle w f hf c hc))

end

section
variable (f : P → PresPos w) (hf : IsPosetCover f)

/-- Actual generator-incidence coefficients of the genuine collapsed attaching-boundary map. -/
def presCoverRelatorGeneratorBoundary :=
  (cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Vanishing of the genuine collapsed relator boundary is equivalent to its actual generator equation. -/
theorem presCoverCollapsedRelatorBoundary_eq_zero_iff_generator
    c :
    presCoverCollapsedRelatorBoundary w f hf c = 0 ↔
      presCoverRelatorGeneratorBoundary w f hf c = 0 :=
  cylinderCoverCollapsedChain_eq_zero_iff_coordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCylinderRelatorBoundaryChain w f hf c)
      (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)

/-- Equality of the two genuine kernels is proved from actual cycle-coordinate detection. -/
theorem presCoverCollapsedRelatorBoundary_ker_eq_generator :
    LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf) =
      LinearMap.ker (presCoverRelatorGeneratorBoundary w f hf) := by
  ext c
  exact presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w f hf c

/-- Genuine presentation-cover two-cycles are equivalent to the actual generator-boundary kernel. -/
def presCoverCycleRelatorGeneratorKernelEquiv hpos :=
  (presCoverCycleRelatorKernelEquiv w f hf hpos).trans
    (LinearEquiv.ofEq _ _ (presCoverCollapsedRelatorBoundary_ker_eq_generator w f hf))

end

variable (j : J) (f : P → CylBase w) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = cylOuter (aHom w) x.val)

/-- The actual collapsed attaching-circle vertices in the actual rose preimage. -/
def cylinderCoverCollapsedCircle (x : RelatorCircle w j) : cylinderCoverRoseSet w f :=
  ⟨cylinderCoverCollapse w hf (m x), cylinderCoverCollapse_mem_rose w f hf (m x)⟩

include hp in
/-- Actual collapse projects to the actual letter attaching map. -/
theorem cylinderCoverCollapsedCircle_projection x :
    cylinderCoverRoseEnd w f (cylinderCoverCollapsedCircle w j f hf m x) = aFun w x.val := by
  have h := cylinderCoverRoseEnd_projection w f (cylinderCoverCollapsedCircle w j f hf m x)
  change cylIn (aHom w) _ = f (cylinderCoverCollapse w hf (m x)) at h
  erw [cylinderCoverCollapse_projection w hf (m x), hp] at h
  exact Sum.inl.inj h

include hm hp

/-- The actual collapsed circle map is strict because its actual attaching projection is strict. -/
theorem cylinderCoverCollapsedCircle_strictMono :
    StrictMono (cylinderCoverCollapsedCircle w j f hf m) := by
  intro x y h
  apply lt_of_le_of_ne ((cylinderCoverCollapse_monotone w hf) (hm h).le)
  intro he
  have hs : cylinderCoverCollapsedCircle w j f hf m x = cylinderCoverCollapsedCircle w j f hf m y := Subtype.ext he
  have hp' := congrArg (cylinderCoverRoseEnd w f) hs
  erw [cylinderCoverCollapsedCircle_projection w j f hf m hp,
    cylinderCoverCollapsedCircle_projection w j f hf m hp] at hp'
  exact (relatorCircleAttaching_strictMono w j h).ne hp'

/-- Actual collapsed circle chains include as the normalized collapse of the original lifted chains. -/
theorem cylinderCoverCollapsedCircle_chain_inclusion
    c :
    chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
      (chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c) =
      normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
        (chain1 (strictOrderCxMap m hm) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    change Finsupp.mapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
      (Finsupp.mapDomain (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)).onE (Finsupp.single e n)) =
      normalizedStrictChain1 _ _ (Finsupp.mapDomain (strictOrderCxMap m hm).onE (Finsupp.single e n))
    erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      normalizedStrictChain1_single]
    have hn : cylinderCoverCollapse w hf (m e.val.1) ≠ cylinderCoverCollapse w hf (m e.val.2) :=
      fun he => (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp e.property).ne
        (Subtype.ext he)
    change Finsupp.single _ n = n • normalizeOrdEdge
      ⟨(cylinderCoverCollapse w hf (m e.val.1), cylinderCoverCollapse w hf (m e.val.2)), _⟩
    simp only [normalizeOrdEdge, dif_neg hn, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- The actual linear rose pullback equals the actual collapsed circle chain map. -/
theorem cylinderCoverCollapsedCircle_chain
    c :
    cylinderCoverCollapsedRoseChain w f hf (chain1 (strictOrderCxMap m hm) c) =
      chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c := by
  apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective (cylinderCoverRoseSet w f))
  exact (cylinderCoverCollapsedRoseChain_inclusion w f hf _).trans
    (cylinderCoverCollapsedCircle_chain_inclusion w j f hf m hm hp c).symm

end FiniteChains.PresModel
