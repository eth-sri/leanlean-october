module

public import RequestProject.Bundle01
public import RequestProject.Bundle00
public import Mathlib

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains
namespace Comb


/-! ### Functoriality of the order complex -/

section Map

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- A monotone map induces a cellular map of order complexes. -/
def orderCxMap (f : P → Q) (hf : Monotone f) : Hom (orderCx P) (orderCx Q) where
  onV := f
  onE e := (⟨(f e.1.1, f e.1.2), hf e.2⟩ : OrdEdge Q)
  onF t := (⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩ : OrdTri Q)
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

@[simp] theorem orderCxMap_onV (f : P → Q) hf p :
    (orderCxMap f hf).onV p = f p := rfl

end Map

/-! ### Paths inside a subposet -/

section PathIn

variable {P : Type u} [Preorder P]

/-- Every edge of the path `l` has both endpoints in `A`. -/
def PathIn (A : P → Prop) (l : List ((orderCx P).E × Bool)) : Prop :=
  ∀ e ∈ l, A e.1.1.1 ∧ A e.1.1.2

theorem pathIn_nil (A : P → Prop) : PathIn A ([] : List ((orderCx P).E × Bool)) := by tauto

theorem pathIn_cons {A : P → Prop} {e}
    {l} (he : A e.1.1.1 ∧ A e.1.1.2) (hl : PathIn A l) :
    PathIn A (e :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · exact he
  · exact hl x h

theorem pathIn_of_cons {A : P → Prop} {e}
    {l} (h : PathIn A (e :: l)) :
    (A e.1.1.1 ∧ A e.1.1.2) ∧ PathIn A l :=
  ⟨h e (by simp), fun x hx => h x (by simp [hx])⟩

theorem pathIn_append {A : P → Prop} {l l'}
    (h : PathIn A l) (h' : PathIn A l') : PathIn A (l ++ l') := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem pathIn_of_append_left {A : P → Prop} {l l'}
    (h : PathIn A (l ++ l')) : PathIn A l := fun x hx => h x (by simp [hx])

theorem pathIn_of_append_right {A : P → Prop} {l l'}
    (h : PathIn A (l ++ l')) : PathIn A l' := fun x hx => h x (by simp [hx])

theorem pathIn_revPath {A : P → Prop} {l} (h : PathIn A l) :
    PathIn A (revPath l) := by
  intro x hx
  simp only [revPath, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

theorem pathIn_mono {A B : P → Prop} (hAB : ∀ p, A p → B p)
    {l} (h : PathIn A l) : PathIn B l :=
  fun x hx => ⟨hAB _ (h x hx).1, hAB _ (h x hx).2⟩

end PathIn

/-! ### Lifting a path to a subposet -/

section Lift

variable {P : Type u} [Preorder P] {A : P → Prop}

/-- The inclusion of a subposet. -/
theorem monotone_subtypeVal : Monotone (fun p : {p : P // A p} => (p : P)) :=
  fun _ _ h => h

/-- The cellular map induced by the inclusion of a subposet. -/
def subposetHom (A : P → Prop) : Hom (orderCx {p : P // A p}) (orderCx P) :=
  orderCxMap (fun p : {p : P // A p} => (p : P)) monotone_subtypeVal

/-- The lift of one oriented edge with endpoints in `A`. -/
def liftGermIn (e : (orderCx P).E × Bool) (h : A e.1.1.1 ∧ A e.1.1.2) :
    (orderCx {p : P // A p}).E × Bool :=
  ((⟨(⟨e.1.1.1, h.1⟩, ⟨e.1.1.2, h.2⟩), e.1.2⟩ : OrdEdge {p : P // A p}), e.2)

/-- The lift of a path all of whose edges have endpoints in `A`. -/
def liftPathIn : (l : List ((orderCx P).E × Bool)) → PathIn A l →
    List ((orderCx {p : P // A p}).E × Bool)
  | [], _ => []
  | e :: t, h => liftGermIn e (pathIn_of_cons h).1 :: liftPathIn t (pathIn_of_cons h).2

theorem mapPath_liftPathIn : ∀ (l : List ((orderCx P).E × Bool)) (h : PathIn A l),
    mapPath (subposetHom A) (liftPathIn l h) = l
  | [], _ => rfl
  | e :: t, h => by
      simp only [liftPathIn, mapPath, List.map_cons]
      rw [show (List.map (fun eb => ((subposetHom A).onE eb.1, eb.2)) (liftPathIn t
        (pathIn_of_cons h).2)) = t from mapPath_liftPathIn t (pathIn_of_cons h).2]
      rfl

theorem isPath_liftPathIn : ∀ (l : List ((orderCx P).E × Bool)) (h : PathIn A l) {u v : P}
    (hu : A u) (hv : A v), IsPath (orderCx P).src (orderCx P).tgt l u v →
    IsPath (orderCx {p : P // A p}).src (orderCx {p : P // A p}).tgt (liftPathIn l h)
      ⟨u, hu⟩ ⟨v, hv⟩
  | [], _, u, v, hu, hv, hp => by
      have : u = v := hp
      subst this
      rfl
  | e :: t, h, u, v, hu, hv, hp => by
      obtain ⟨hstart, hrest⟩ := hp
      obtain ⟨e, tag⟩ := e
      cases tag with
      | false =>
          refine ⟨Subtype.ext hstart, ?_⟩
          exact isPath_liftPathIn t (pathIn_of_cons h).2 ((pathIn_of_cons h).1).1 hv hrest
      | true =>
          refine ⟨Subtype.ext hstart, ?_⟩
          exact isPath_liftPathIn t (pathIn_of_cons h).2 ((pathIn_of_cons h).1).2 hv hrest

/-- **A loop inside a simply connected subposet is null-homotopic in the ambient complex.** -/
theorem htpy_nil_of_pathIn (hA : SimplyConnected (orderCx {p : P // A p}))
    {v} (hv : A v) {l}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  have hlift := isPath_liftPathIn l hl hv hv hp
  have hnull := hA ⟨v, hv⟩ (liftPathIn l hl) hlift
  have := mapPath_htpy (subposetHom A) hnull
  rw [mapPath_liftPathIn l hl] at this
  simpa [mapPath, subposetHom] using this

end Lift

/-! ### The gluing lemma -/

section VanKampen

variable {P : Type u} [Preorder P]

/-- Every loop of the ambient order complex all of whose edges lie in `A` is null-homotopic in
the ambient complex. -/
def NullIn (A : P → Prop) : Prop :=
  ∀ (v : P) (l : List ((orderCx P).E × Bool)), A v →
    IsPath (orderCx P).src (orderCx P).tgt l v v → PathIn A l → Htpy (orderCx P) v v l []

/-- Any two elements of `A` are joined by a path all of whose edges lie in `A`. -/
def ConnectedIn (A : P → Prop) : Prop :=
  ∀ u v : P, A u → A v → ∃ l, IsPath (orderCx P).src (orderCx P).tgt l u v ∧ PathIn A l

/-- A simply connected subposet gives `NullIn`. -/
theorem nullIn_of_simplyConnected {A : P → Prop}
    (hA : SimplyConnected (orderCx {p : P // A p})) : NullIn A :=
  fun _ _ hv hp hl => htpy_nil_of_pathIn hA hv hp hl


/-- A connected subposet gives `ConnectedIn`. -/
theorem connectedIn_of_isConnected {A : P → Prop} (h : IsConnected (orderCx {p : P // A p})) :
    ConnectedIn A := by
  intro u v hu hv
  obtain ⟨l, hl⟩ := h ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨mapPath (subposetHom A) l, isPath_mapPath (subposetHom A) hl, (fun A l => by
      intro e he
      simp only [mapPath, List.mem_map] at he
      obtain ⟨x, _, rfl⟩ := he
      exact ⟨x.1.1.1.2, x.1.1.2.2⟩) A l⟩

theorem pathIn_congr {A A' : P → Prop} (h : ∀ p, A p ↔ A' p)
    {l} (hl : PathIn A l) : PathIn A' l :=
  pathIn_mono (fun p hp => (h p).1 hp) hl

theorem nullIn_congr {A A' : P → Prop} (h : ∀ p, A p ↔ A' p) (hA : NullIn A) : NullIn A' :=
  fun v l hv hp hl => hA v l ((h v).2 hv) hp (pathIn_congr (fun p => (h p).symm) hl)

theorem connectedIn_congr {A A' : P → Prop} (h : ∀ p, A p ↔ A' p) (hA : ConnectedIn A) :
    ConnectedIn A' := by
  intro u v hu hv
  obtain ⟨l, hl, hlin⟩ := hA u v ((h u).2 hu) ((h v).2 hv)
  grind [pathIn_congr]

/-- **Cutting a path at its first return to the intersection.**  A path that starts on the `S`
side runs inside `S` until it first meets `S ∩ S'`. -/
theorem split_side {S S' U : P → Prop}
    (hmix : ∀ a b, a ≤ b → U a → U b → (S a ∧ S b) ∨ (S' a ∧ S' b)) :
    ∀ (t : List ((orderCx P).E × Bool)) (w v : P),
      IsPath (orderCx P).src (orderCx P).tgt t w v → PathIn U t → (S v ∧ S' v) → S w →
      ∃ (t₁ t₂ : List ((orderCx P).E × Bool)) (z : P), t = t₁ ++ t₂ ∧
        IsPath (orderCx P).src (orderCx P).tgt t₁ w z ∧
        IsPath (orderCx P).src (orderCx P).tgt t₂ z v ∧ (S z ∧ S' z) ∧ PathIn S t₁ := by
  intro t
  induction t with
  | nil => simp_all [pathIn_nil]
  | cons e t ih =>
      intro w v hp hUl hv hw
      by_cases hJ : S w ∧ S' w
      · exact ⟨[], e :: t, w, rfl, rfl, hp, hJ, pathIn_nil S⟩
      · obtain ⟨hstart, hrest⟩ := hp
        obtain ⟨hUe, hUt⟩ := pathIn_of_cons hUl
        have hS' := fun h => hJ ⟨hw, h⟩
        have hSe : S e.1.1.1 ∧ S e.1.1.2 := by
          rcases hmix e.1.1.1 e.1.1.2 e.1.2 hUe.1 hUe.2 with h | h
          · exact h
          · exfalso
            obtain ⟨ee, tag⟩ := e
            cases tag with
            | false =>
                exact hS' (by rw [hstart]; exact h.2)
            | true =>
                exact hS' (by rw [hstart]; exact h.1)
        have hSw : S (germTgt (orderCx P).src (orderCx P).tgt e) := by
          obtain ⟨ee, tag⟩ := e
          cases tag with
          | false => exact hSe.1
          | true => exact hSe.2
        obtain ⟨t₁, t₂, z, hteq, hp1, hp2, hz, hin1⟩ :=
          ih (germTgt (orderCx P).src (orderCx P).tgt e) v hrest hUt hv hSw
        exact ⟨e :: t₁, t₂, z, by simp [hteq], ⟨hstart, hp1⟩, hp2, hz, pathIn_cons hSe hin1⟩

/-- **The gluing lemma at the level of `π₁`.**  Let `U` be covered by two subposets `A` and `B`
such that no comparability inside `U` is mixed, let loops inside `A` and inside `B` be
null-homotopic in the ambient order complex, let `A`, `B` and their intersection `J = A ∩ B` be
connected and let `J` be nonempty.  Then every loop inside `U` is null-homotopic in the ambient
order complex.  This is the van Kampen step of the chamber induction, written so that its
conclusion is again a hypothesis of the same shape. -/
theorem htpy_nil_of_pathIn_union {A B U : P → Prop}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : NullIn A) (hB : NullIn B)
    (hAconn : ConnectedIn A) (hBconn : ConnectedIn B)
    (hJconn : ConnectedIn (fun p => A p ∧ B p))
    {j} (hj : A j ∧ B j) :
    NullIn U := by
  have hex : ∀ u, ∃ g, ((A u ∧ B u) → IsPath (orderCx P).src (orderCx P).tgt g j u ∧
      PathIn (fun p => A p ∧ B p) g) ∧ (u = j → g = []) := fun u => by
    by_cases hu : u = j
    · simp_all [pathIn_nil]
    · by_cases h : A u ∧ B u <;> aesop
  choose γ hγ hγj using hex
  have key : ∀ (n : ℕ) (l : List ((orderCx P).E × Bool)) (u v : P), l.length ≤ n →
      IsPath (orderCx P).src (orderCx P).tgt l u v → PathIn U l →
      (A u ∧ B u) → (A v ∧ B v) →
      Htpy (orderCx P) j j (γ u ++ l ++ revPath (γ v)) [] := by
    intro n; induction n with
    | zero =>
        intro l u v hlen hp _ hu _
        obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
        obtain rfl : u = v := hp
        grind [htpy_append_revPath]
    | succ n ih =>
        intro l u v hlen hp hUl hu hv
        cases l with
        | nil => grind
        | cons e t =>
            obtain ⟨hstart, hrest⟩ := hp
            obtain ⟨hUe, hUt⟩ := pathIn_of_cons hUl
            have side (S S' : P → Prop)
                (hmixS : ∀ a b, a ≤ b → U a → U b → (S a ∧ S b) ∨ (S' a ∧ S' b))
                (hNullS : NullIn S) (hJS : ∀ p, S p ∧ S' p → A p ∧ B p)
                (hJS' : ∀ p, A p ∧ B p → S p ∧ S' p) (hSe : S e.1.1.1 ∧ S e.1.1.2) :
                Htpy (orderCx P) j j (γ u ++ (e :: t) ++ revPath (γ v)) [] := by
              have hSw : S (germTgt (orderCx P).src (orderCx P).tgt e) := by
                rcases e with ⟨ee, _ | _⟩ <;> [exact hSe.1; exact hSe.2]
              obtain ⟨t₁, t₂, z, hteq, hp1, hp2, hz, hin1⟩ :=
                split_side hmixS t _ v hrest hUt (hJS' v hv) hSw
              have hJz := hJS z hz
              have hpath1 : IsPath (orderCx P).src (orderCx P).tgt (γ u ++ (e :: t₁)) j z :=
                (hγ u hu).1.append ⟨hstart, hp1⟩
              have hpathY := hp2.append (isPath_revPath (hγ v hv).1)
              have hX := hpath1.append (isPath_revPath (hγ z hJz).1)
              have hY := (hγ z hJz).1.append hpathY
              have hloop1 := hNullS j _ (hJS' j hj).1 hX
                (pathIn_append (pathIn_append (pathIn_mono (fun p h => (hJS' p h).1) (hγ u hu).2)
                  (pathIn_cons hSe hin1))
                  (pathIn_revPath (pathIn_mono (fun p h => (hJS' p h).1) (hγ z hJz).2)))
              have hloop2 : Htpy (orderCx P) j j (γ z ++ (t₂ ++ revPath (γ v))) [] := by
                simpa [List.append_assoc] using ih t₂ z v (by rw [hteq] at hlen; simp at hlen; omega)
                  hp2 (pathIn_of_append_right (hteq ▸ hUt)) hJz hv
              have hcancel := (htpy_revPath_append (hγ z hJz).1).symm.congr_append hpath1 hpathY
              have hfinal := Htpy.append_congr hX hY hloop1 hloop2
              simpa [hteq, List.append_assoc] using hcancel.trans (by simpa [List.append_assoc] using hfinal)
            rcases hmix e.1.1.1 e.1.1.2 e.1.2 hUe.1 hUe.2 with hside | hside
            · exact side A B hmix hA (fun _ h => h) (fun _ h => h) hside
            · exact side B A (fun a b hab ha hb => (hmix a b hab ha hb).symm) hB
                (fun _ h => ⟨h.2, h.1⟩) (fun _ h => ⟨h.2, h.1⟩) hside
  intro v l hUv hp hUl
  cases l with
  | nil => exact Htpy.refl _
  | cons e t =>
      have hcase (S : P → Prop) (hNullS : NullIn S) (hconnS : ConnectedIn S)
          (hSU : ∀ p, S p → U p) (hSv : S v) (hSj : S j) : Htpy (orderCx P) v v (e :: t) [] := by
        obtain ⟨d, hd, hdin⟩ := hconnS v j hSv hSj
        have hdU := pathIn_mono hSU hdin
        have hq := (isPath_revPath hd).append (hp.append hd)
        have hkey := key _ _ j j le_rfl hq (pathIn_append (pathIn_revPath hdU) (pathIn_append hUl hdU)) hj hj
        rw [hγj j rfl] at hkey
        have hq0 : Htpy (orderCx P) j j (revPath d ++ ((e :: t) ++ d)) [] := by simpa [revPath] using hkey
        have hdd := hd.append (isPath_revPath hd)
        have f1 := Htpy.append_congr hp (isPath_nil' v) (Htpy.refl _) (htpy_append_revPath hd).symm
        have f2 := Htpy.append_congr (isPath_nil' v) (hp.append hdd)
          (htpy_append_revPath hd).symm (Htpy.refl _)
        exact ((show Htpy (orderCx P) v v (e :: t) (d ++ (revPath d ++ ((e :: t) ++ d)) ++ revPath d) by
          simpa [List.append_assoc] using f1.trans f2).trans
          (hq0.congr_append hd (isPath_revPath hd))).trans (by simpa using htpy_append_revPath hd)
      rcases (hU v).1 hUv with hv | hv
      · exact hcase A hA hAconn (fun p h => (hU p).2 (Or.inl h)) hv hj.1
      · exact hcase B hB hBconn (fun p h => (hU p).2 (Or.inr h)) hv hj.2

/-- Under the hypotheses of the gluing lemma the union is connected. -/
theorem connectedIn_union {A B U : P → Prop} (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hAconn : ConnectedIn A) (hBconn : ConnectedIn B) {j} (hj : A j ∧ B j) :
    ConnectedIn U := by
  have hAU := fun p h => (hU p).2 (Or.inl h)
  have hBU := fun p h => (hU p).2 (Or.inr h)
  have hside : ∀ u, U u → ∃ l, IsPath (orderCx P).src (orderCx P).tgt l u j ∧ PathIn U l := by
    intro u hu
    rcases (hU u).1 hu with h | h
    · obtain ⟨l, hl, hlin⟩ := hAconn u j h hj.1
      exact ⟨l, hl, pathIn_mono hAU hlin⟩
    · obtain ⟨l, hl, hlin⟩ := hBconn u j h hj.2
      exact ⟨l, hl, pathIn_mono hBU hlin⟩
  intro u v hu hv
  obtain ⟨l, hl, hlin⟩ := hside u hu
  obtain ⟨m, hm, hmin⟩ := hside v hv
  exact ⟨l ++ revPath m, isPath_append_iff.mpr ⟨j, hl, isPath_revPath hm⟩,
    pathIn_append hlin (pathIn_revPath hmin)⟩

end VanKampen

end Comb

namespace Davis

open RACG Mirror Comb


variable {V : Type u} [DecidableEq V] {A : CommRel V}

/-- **Chambers are upward closed**: a cell above a cell of `F_x` lies in `F_x`. -/
theorem inChamber_of_le {x : CayGroup A} {p q : Sph A} (hpq : p ≤ q) (hp : InChamber x p) :
    InChamber x q := by
  have h1 :=
    specialSub_mono (by exact_mod_cast hpq.1) hp
  have h2 : q.rep⁻¹ * x = (p.rep⁻¹ * q.rep)⁻¹ * (p.rep⁻¹ * x) := by group
  rw [InChamber, h2]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hpq.2) h1

/-- Every loop of the Davis complex inside one chamber is null-homotopic there. -/
theorem nullIn_chamber x : NullIn (InChamber (A := A) x) :=
  nullIn_of_simplyConnected (chamber_simplyConnected x)

/-- A chamber is connected. -/
theorem connectedIn_chamber x : ConnectedIn (InChamber (A := A) x) :=
  connectedIn_of_isConnected (chamber_isConnected x)

section Inter

variable [Fintype V]


/-- **The inductive step of the chamber argument.**  If the union `Prev` of the earlier chambers
is upward closed, kills its loops and is connected, and if its intersection with the chamber
`F_x` is the union of the descending mirrors — which is the content of
`FiniteChains.Davis.mem_earlier_chamber_iff` — then `Prev ∪ F_x` again kills its loops and is
connected. -/
theorem nullIn_union_chamber {x : CayGroup A} (hx : x ≠ 1) (Prev : Sph A → Prop)
    (hup : ∀ p q, p ≤ q → Prev p → Prev q)
    (hPrevNull : NullIn Prev) (hPrevConn : ConnectedIn Prev)
    (hinter : ∀ p, (Prev p ∧ InChamber x p) ↔
      (InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty)) :
    NullIn (fun p => Prev p ∨ InChamber x p) ∧
      ConnectedIn (fun p => Prev p ∨ InChamber x p) := by
  have hjmem := (interTop hx).2
  have hj := (hinter _).2 hjmem
  have hJconn :=
    connectedIn_congr (fun p => (hinter p).symm) ((fun hx => connectedIn_of_isConnected (chamberInter_isConnected hx)) hx)
  have hmix : ∀ a b, a ≤ b → (Prev a ∨ InChamber x a) → (Prev b ∨ InChamber x b) →
      ((Prev a ∧ Prev b) ∨ (InChamber x a ∧ InChamber x b)) := by
    intro a b hab ha _
    rcases ha with h | h
    · tauto
    · grind [inChamber_of_le]
  exact ⟨htpy_nil_of_pathIn_union (fun _ => Iff.rfl) hmix hPrevNull (nullIn_chamber x)
      hPrevConn (connectedIn_chamber x) hJconn hj,
    connectedIn_union (fun _ => Iff.rfl) hPrevConn (connectedIn_chamber x) hj⟩

end Inter

end Davis

namespace Davis

open RACG Mirror Comb


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The sharp intersection formula -/

omit [Fintype V] in
/-- Every coset contains its own representative, so every cell lies in a chamber. -/
theorem inChamber_rep (p : Sph A) : InChamber p.rep p := by
  rw [InChamber, inv_mul_cancel]
  simp_all

/-- **The intersection formula with strict length.**  A cell of `F_x` lies in a strictly shorter
chamber exactly when its mirror type meets `D(x)`. -/
theorem mem_shorter_chamber_iff {x} {p} (hp : InChamber x p) :
    (∃ y, RACG.clen A y < RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  constructor
  · grind [mem_earlier_chamber_iff, le_of_lt]
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨h1, -, h3⟩ := earlier_of_rdesc A (T := (p.spx : Set V)) (Finset.mem_coe.2 hsσ)
      ((mem_rdescFinset A).1 hsd)
    refine ⟨x * gen A s, h3, ?_⟩
    have h2 : p.rep⁻¹ * (x * gen A s) = (p.rep⁻¹ * x) * (x⁻¹ * (x * gen A s)) := by group
    rw [InChamber, h2]
    exact Subgroup.mul_mem _ hp h1

/-! ### The filtration by length -/

/-- The union of the chambers `F_y` with `ℓ(y) ≤ n`. -/
def Upto (n : ℕ) (p : Sph A) : Prop := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InChamber y p

theorem upto_up {n : ℕ} {p q : Sph A} (hpq : p ≤ q) (hp : Upto n p) : Upto n q := by
  obtain ⟨y, hy, hyp⟩ := hp
  exact ⟨y, hy, inChamber_of_le hpq hyp⟩

theorem upto_zero_iff (p : Sph A) : Upto 0 p ↔ InChamber 1 p := by
  constructor
  · rintro ⟨y, hy, hyp⟩
    have := (RACG.clen_eq_zero_iff A).1 (Nat.le_zero.1 hy)
    rwa [this] at hyp
  · intro h
    exact ⟨1, by simp, h⟩

/-- The ball of radius `n` in the word metric is finite. -/
theorem ball_finite (A : CommRel V) (n : ℕ) : {x : CayGroup A | RACG.clen A x ≤ n}.Finite := by
  refine Set.Finite.subset ((List.finite_length_le V n).image (cword A)) ?_
  intro x hx
  obtain ⟨l, hl, hlx⟩ := exists_cword A x
  refine ⟨l, ?_, hlx⟩
  have : l.length = RACG.clen A x := by rw [← hlx, clen_cword A hl]
  simp_all

/-- The elements of length exactly `n` form a finite set. -/
theorem level_finite (A : CommRel V) (n : ℕ) : {x : CayGroup A | RACG.clen A x = n}.Finite :=
  (ball_finite A n).subset (fun _ hx => le_of_eq hx)

/-! ### Adding the chambers of one length level -/

/-- Adding, one at a time, finitely many chambers of length `n + 1` to the union of the chambers
of length at most `n`. -/
theorem nullIn_upto_insert (n : ℕ) (hnull : NullIn (Upto (A := A) n))
    (hconn : ConnectedIn (Upto (A := A) n)) :
    ∀ (S : Set (CayGroup A)), S.Finite → (∀ y ∈ S, RACG.clen A y = n + 1) →
      NullIn (fun p : Sph A => Upto n p ∨ ∃ y ∈ S, InChamber y p) ∧
        ConnectedIn (fun p : Sph A => Upto n p ∨ ∃ y ∈ S, InChamber y p) := by
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => simp_all
  | @insert x S hxS hSfin ih =>
      intro hlen
      obtain ⟨hprevNull, hprevConn⟩ := ih (fun y hy => hlen y (Set.mem_insert_of_mem _ hy))
      have hxlen := hlen x (Set.mem_insert _ _)
      have hx1 : x ≠ 1 := by
        intro h
        rw [h] at hxlen
        simp at hxlen
      set Prev := fun p => Upto n p ∨ ∃ y ∈ S, InChamber y p with hPrev
      have hup : ∀ p q : Sph A, p ≤ q → Prev p → Prev q := by
        rintro p q hpq (h | ⟨y, hy, hyp⟩)
        · exact Or.inl (upto_up hpq h)
        · exact Or.inr ⟨y, hy, inChamber_of_le hpq hyp⟩
      have hinter : ∀ p : Sph A, (Prev p ∧ InChamber x p) ↔
          (InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty) := by
        intro p
        constructor
        · rintro ⟨hprev, hpx⟩
          refine ⟨hpx, ?_⟩
          rcases hprev with ⟨y, hy, hyp⟩ | ⟨y, hyS, hyp⟩
          · exact (mem_shorter_chamber_iff hpx).1 ⟨y, by omega, hyp⟩
          · refine (mem_earlier_chamber_iff hpx).1 ⟨y, ?_, ?_, hyp⟩
            · grind
            · rw [hlen y (Set.mem_insert_of_mem _ hyS), hxlen]
        · rintro ⟨hpx, hne⟩
          obtain ⟨y, hylt, hyp⟩ := (mem_shorter_chamber_iff hpx).2 hne
          refine ⟨Or.inl ⟨y, ?_, hyp⟩, hpx⟩
          omega
      obtain ⟨hN, hC⟩ := nullIn_union_chamber hx1 Prev hup hprevNull hprevConn hinter
      have hiff : ∀ p : Sph A, (Prev p ∨ InChamber x p) ↔
          (Upto n p ∨ ∃ y ∈ insert x S, InChamber y p) := by
        intro p
        constructor
        · grind
        · grind
      simp_all

/-- **Every loop inside the first `n` length levels of chambers is null-homotopic, and these
unions are connected.** -/
theorem nullIn_upto (A : CommRel V) : ∀ n : ℕ,
    NullIn (Upto (A := A) n) ∧ ConnectedIn (Upto (A := A) n) := by
  intro n
  induction n with
  | zero =>
      exact ⟨nullIn_congr (fun p => (upto_zero_iff p).symm) (nullIn_chamber 1), connectedIn_congr (fun p => (upto_zero_iff p).symm) (connectedIn_chamber 1)⟩
  | succ n ih =>
      obtain ⟨hN, hC⟩ :=
        nullIn_upto_insert n ih.1 ih.2 {x : CayGroup A | RACG.clen A x = n + 1} (level_finite A (n + 1))
          (fun _ hy => hy)
      have hiff : ∀ p : Sph A,
          (Upto n p ∨ ∃ y ∈ {x : CayGroup A | RACG.clen A x = n + 1}, InChamber y p) ↔ Upto (n + 1) p := by
        intro p
        constructor
        · rintro (⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩)
          · exact ⟨y, by omega, hyp⟩
          · exact ⟨y, le_of_eq hy, hyp⟩
        · rintro ⟨y, hy, hyp⟩
          rcases Nat.lt_or_ge (RACG.clen A y) (n + 1) with h | h
          · exact Or.inl ⟨y, by omega, hyp⟩
          · exact Or.inr ⟨y, le_antisymm hy h, hyp⟩
      simp_all

/-! ### Simple connectivity of the whole complex -/

/-- A bound on the lengths of the representatives occurring along an edge path. -/
def pathBound (l : List ((orderCx (Sph A)).E × Bool)) : ℕ :=
  (l.map (fun e => RACG.clen A (e.1.1.1).rep + RACG.clen A (e.1.1.2).rep)).sum

theorem pathIn_upto_pathBound (l : List ((orderCx (Sph A)).E × Bool)) :
    PathIn (Upto (A := A) (pathBound l)) l := by
  intro e he
  have hmem : RACG.clen A (e.1.1.1).rep + RACG.clen A (e.1.1.2).rep ∈
      l.map (fun e => RACG.clen A (e.1.1.1).rep + RACG.clen A (e.1.1.2).rep) := List.mem_map_of_mem he
  have hle : RACG.clen A (e.1.1.1).rep + RACG.clen A (e.1.1.2).rep ≤ pathBound l :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  exact ⟨⟨(e.1.1.1).rep, by omega, inChamber_rep _⟩,
    ⟨(e.1.1.2).rep, by omega, inChamber_rep _⟩⟩

/-- **The Davis complex is simply connected.** -/
theorem simplyConnected_davis (A : CommRel V) : SimplyConnected (orderCx (Sph A)) := by
  intro v l hp
  cases l with
  | nil => exact Htpy.refl _
  | cons e t =>
      have hin := pathIn_upto_pathBound (A := A) (e :: t)
      have hv : Upto (pathBound (e :: t)) v := by
        obtain ⟨hstart, -⟩ := hp
        obtain ⟨he, -⟩ := pathIn_of_cons hin
        obtain ⟨ee, tag⟩ := e
        cases tag <;> aesop
      exact (nullIn_upto A (pathBound (e :: t))).1 v (e :: t) hv hp hin

/-- The Davis complex is connected. -/
theorem isConnected_davis (A : CommRel V) : IsConnected (orderCx (Sph A)) := by
  intro p q
  obtain ⟨l, hl, -⟩ :=
    (nullIn_upto A (RACG.clen A p.rep + RACG.clen A q.rep)).2 p q
      ⟨p.rep, by omega, inChamber_rep _⟩ ⟨q.rep, by omega, inChamber_rep _⟩
  exact ⟨l, hl⟩

end Davis

namespace Davis

open RACG Mirror


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- **The marked mirror `(F_s)_w`** of the chamber `F_w`: the cells of `F_w` whose mirror type
contains the generator `s`. -/
def MarkedMirror (w : CayGroup A) (s : V) (p : Sph A) : Prop :=
  InChamber w p ∧ s ∈ p.spx

/-- **`J_w = ⋃_{s ∈ D(w)} (F_s)_w`**: the union of the *descending* marked mirrors of the
chamber `F_w`. -/
def JSet (w : CayGroup A) (p : Sph A) : Prop :=
  ∃ s ∈ rdescFinset A w, MarkedMirror w s p

theorem jSet_iff {w} {p} :
    JSet w p ↔ (InChamber w p ∧ (p.spx ∩ rdescFinset A w).Nonempty) := by
  constructor
  · rintro ⟨s, hs, hp, hsp⟩
    exact ⟨hp, ⟨s, Finset.mem_inter.2 ⟨hsp, hs⟩⟩⟩
  · rintro ⟨hp, s, hs⟩
    obtain ⟨hsp, hsd⟩ := Finset.mem_inter.1 hs
    exact ⟨s, hsd, hp, hsp⟩

/-- **The corrected intersection formula.**  For a cell of the chamber `F_w`, lying in some
other chamber `F_v` with `ℓ(v) ≤ ℓ(w)` — ties included — is equivalent to lying in
`J_w = ⋃_{s ∈ D(w)} (F_s)_w`.  So
`F_w ∩ ⋃_{v earlier} F_v = J_w`, *not* the whole outer boundary. -/
theorem mem_earlier_chamber_iff_jSet {w} {p} (hp : InChamber w p) :
    (∃ v, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · grind [mem_earlier_chamber_iff]
  · rintro ⟨-, h⟩
    exact (mem_earlier_chamber_iff hp).2 h

/-- The same formula with strictly shorter chambers. -/
theorem mem_shorter_chamber_iff_jSet {w} {p} (hp : InChamber w p) :
    (∃ v, RACG.clen A v < RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · grind [mem_shorter_chamber_iff]
  · rintro ⟨-, h⟩
    exact (mem_shorter_chamber_iff hp).2 h

/-! ### The apex of a chamber -/

omit [Fintype V] in
theorem specialSub_empty : specialSub A (∅ : Set V) = ⊥ := by
  rw [specialSub, Set.image_empty, Subgroup.closure_empty]

omit [Fintype V] in
/-- The apex of the chamber `F_g` is the cell `{g}`: its representative is `g` itself. -/
theorem chamberPt_empty_rep g :
    (chamberPt g (isSimplex_empty (A := A))).rep = g := by
  have h := chamberPt_inChamber g (isSimplex_empty (A := A))
  have h1 : (chamberPt g (isSimplex_empty (A := A))).rep⁻¹ * g ∈
      specialSub A ((∅ : Finset V) : Set V) := h
  simp_all [Finset.coe_empty, specialSub_empty, Subgroup.mem_bot, inv_mul_eq_one]

/-! ### The outer boundary is strictly bigger than `J_w` -/

omit [Fintype V] [DecidableEq V] in
theorem isSimplex_singleton s : IsSimplex A {s} := by
  intro a ha b hb hab
  simp_all

end Davis

namespace Davis

open RACG Mirror Nerve


variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-- The nonempty simplices of `L`, ordered by inclusion: the domain of the attaching map.  The
attaching map is **not** required to be defined on the empty simplex: the cone point of a
chamber is exactly what is removed.

The domain consists of the nonempty **simplices** of `L` and not of all nonempty finite sets of
vertices: the order complex of the latter poset is a cone (any finite family of finite sets has
an upper bound, namely their union), so an attaching map defined on it would be null-homotopic
on every loop of the boundary of a chamber and could never realise a nontrivial attaching word.
This is `FiniteChains.Davis.pi1_trivial_of_directed_domain` in
`RequestProject/ChamberAttachingTrivial.lean`. -/
abbrev NeSpx (A : CommRel V) : Type u := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- A cell of the model is a **marked apex** if it is the apex `{w}` of a chamber that is to be
modified. -/
def IsMarkedApex (M : CayGroup A → Prop) (p : Sph A) : Prop := p.spx = ∅ ∧ M p.rep

/-- The cells of the model that are retained: everything but the marked apexes. -/
def Zold (A : CommRel V) (M : CayGroup A → Prop) : Type u := {p : Sph A // ¬ IsMarkedApex M p}

/-- The adjoined copies of the base poset, one for each marked chamber. -/
def Znew (A : CommRel V) (M : CayGroup A → Prop) (X : Type u) : Type u :=
  {w : CayGroup A // M w} × X

/-- **The poset `Z` of modified chambers.** -/
def Zpos (A : CommRel V) (X : Type u) [Preorder X] (M : CayGroup A → Prop)
    (_att : NeSpx A →o X) : Type u :=
  Zold A M ⊕ Znew A M X

variable {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-- The old cells of `Z`. -/
def zOld (p : Sph A) (hp : ¬ IsMarkedApex M p) : Zpos A X M att := Sum.inl ⟨p, hp⟩

/-- The new cells of `Z`: the elements of the copy of `X` replacing the apex of the chamber
`F_w`. -/
def zNew (w : {w : CayGroup A // M w}) (x : X) : Zpos A X M att := Sum.inr (w, x)

/-- The order of `Z`. -/
protected def Zle : Zpos A X M att → Zpos A X M att → Prop
  | Sum.inl p, Sum.inl q => p.1 ≤ q.1
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr wx, Sum.inl q =>
      InChamber wx.1.1 q.1 ∧ ∃ h : q.1.spx.Nonempty, wx.2 ≤ att ⟨q.1.spx, h, q.1.isSimplex⟩
  | Sum.inr wx, Sum.inr vy => wx.1 = vy.1 ∧ wx.2 ≤ vy.2

instance zposPreorder : Preorder (Zpos A X M att) where
  le := Davis.Zle
  le_refl z := by
    cases z with
    | inl p => exact le_refl p.1
    | inr wx => exact ⟨rfl, le_refl wx.2⟩
  le_trans z z' z'' hzz' hz'z'' := by
    cases z with
    | inl p =>
        cases z' with
        | inl q =>
            cases z'' with
            | inl r => exact le_trans hzz' hz'z''
            | inr wy => exact hz'z''.elim
        | inr wy => exact hzz'.elim
    | inr wx =>
        cases z' with
        | inl q =>
            cases z'' with
            | inl r =>
                obtain ⟨hne, hx⟩ := hzz'.2
                refine ⟨inChamber_of_le hz'z'' hzz'.1,
                  Finset.Nonempty.mono hz'z''.1 hne, ?_⟩
                exact le_trans hx (att.monotone (show (⟨q.1.spx, hne, q.1.isSimplex⟩ : NeSpx A) ≤
                  ⟨r.1.spx, Finset.Nonempty.mono hz'z''.1 hne, r.1.isSimplex⟩ from hz'z''.1))
            | inr wy => exact hz'z''.elim
        | inr wy =>
            cases z'' with
            | inl r =>
                obtain ⟨hne, hy⟩ := hz'z''.2
                exact ⟨hzz'.1 ▸ hz'z''.1, hne, le_trans hzz'.2 hy⟩
            | inr wz =>
                exact ⟨hzz'.1.trans hz'z''.1, le_trans hzz'.2 hz'z''.2⟩


/-! ### The chambers of `Z` -/

/-- **The chambers of `Z`.**  For a marked `w` this is the modified chamber (the copy of `X`
together with the outer face poset `B_w`); for an unmarked `w` it is the ordinary chamber. -/
def InZChamber (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl p => InChamber w p.1
  | Sum.inr vx => vx.1.1 = w

/-- The old cells of the chamber of a marked `w` all have nonempty type: the apex was removed. -/
theorem spx_nonempty_of_marked {w} (hw : M w) {p}
    (hp : ¬ IsMarkedApex M p) (hpw : InChamber w p) : p.spx.Nonempty := by
  rcases Finset.eq_empty_or_nonempty p.spx with hemp | hne
  · refine absurd ?_ hp
    refine ⟨hemp, ?_⟩
    have h1 : p.rep⁻¹ * w ∈ specialSub A (p.spx : Set V) := hpw
    rw [hemp, Finset.coe_empty, specialSub_empty, Subgroup.mem_bot] at h1
    rw [inv_mul_eq_one.1 h1]
    exact hw
  · exact hne

/-- **Every chamber of `Z` is upward closed.** -/
theorem inZChamber_of_le {w : CayGroup A} {z z' : Zpos A X M att}
    (h : z ≤ z') (hz : InZChamber w z) : InZChamber w z' := by
  cases z with
  | inl p =>
      cases z' with
      | inl q => exact inChamber_of_le h hz
      | inr wy => exact h.elim
  | inr wx =>
      cases z' with
      | inl q =>
          rw [← hz]
          exact h.1
      | inr wy =>
          show wy.1.1 = w
          rw [← hz, h.1]

/-- Every element of `Z` lies in a chamber. -/
theorem exists_inZChamber (z : Zpos A X M att) : ∃ w, InZChamber w z := by
  cases z with
  | inl p => exact ⟨p.1.rep, inChamber_rep p.1⟩
  | inr wx => tauto

/-! ### Intersections of chambers -/

/-- **A new cell lies in only one chamber.** -/
theorem eq_of_inZChamber_new {w v : CayGroup A} {u : {w : CayGroup A // M w}} {x : X}
    (hw : InZChamber (att := att) w (zNew u x)) (hv : InZChamber (att := att) v (zNew u x)) :
    w = v := by
  rw [← hw, ← hv]

section Fintype

variable [Fintype V]

/-- **The attaching subcomplex of the chamber of `w` inside `Z`**: the old cells of `J_w`.  The
new cells — the copy of `X` — never belong to it. -/
def ZJSet (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl p => JSet w p.1
  | Sum.inr _ => False

theorem zJSet_imp_inZChamber {w : CayGroup A} {z : Zpos A X M att} (h : ZJSet w z) :
    InZChamber w z := by
  cases z with
  | inl p => exact h.choose_spec.2.1
  | inr wx => exact h.elim

/-- **The attaching intersection of a chamber of `Z`.**  A cell of the chamber of `w` lies in
some other chamber of `Z` of length at most that of `w` exactly when it is an old cell of
`J_w = ⋃_{s ∈ D(w)} (F_s)_w`.  In particular the new cells — the copy of `X` — are attached
along nothing but `J_w`, and the intersection is the already-studied contractible subcomplex. -/
theorem mem_earlier_zchamber_iff {w : CayGroup A} {z : Zpos A X M att} (hz : InZChamber w z) :
    (∃ v, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
  cases z with
  | inl p =>
      constructor
      · rintro ⟨v, hvw, hlen, hv⟩
        exact (mem_earlier_chamber_iff_jSet hz).1 ⟨v, hvw, hlen, hv⟩
      · intro hJ
        exact (mem_earlier_chamber_iff_jSet hz).2 hJ
  | inr wx =>
      constructor
      · rintro ⟨v, hvw, -, hv⟩
        exact absurd (eq_of_inZChamber_new hv hz) hvw
      · intro h
        exact h.elim

/-- The same intersection formula with strictly shorter chambers. -/
theorem mem_shorter_zchamber_iff {w : CayGroup A} {z : Zpos A X M att} (hz : InZChamber w z) :
    (∃ v, RACG.clen A v < RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
  cases z with
  | inl p =>
      constructor
      · rintro ⟨v, hlen, hv⟩
        exact (mem_shorter_chamber_iff_jSet hz).1 ⟨v, hlen, hv⟩
      · intro hJ
        exact (mem_shorter_chamber_iff_jSet hz).2 hJ
  | inr wx =>
      constructor
      · rintro ⟨v, hlen, hv⟩
        have := eq_of_inZChamber_new hv hz
        subst this
        omega
      · intro h
        exact h.elim

end Fintype

/-! ### Collapsing the copies of the base -/

/-! ### The modified chamber is the mapping cylinder of `att` -/

section ModifiedChamber

variable (M att) (w : CayGroup A)

/-- The modified chamber of `w`, as a subposet of `Z`. -/
abbrev ZChamber : Type u := {z : Zpos A X M att // InZChamber w z}

variable {M att w}

/-- The retraction of the modified chamber onto its copy of `X`: an old cell of type `σ` goes to
`att σ`, a new cell stays where it is. -/
def zChamberRetr (hw : M w) : ZChamber M att w → ZChamber M att w := fun z =>
  match z with
  | ⟨Sum.inl p, hp⟩ =>
      ⟨zNew ⟨w, hw⟩ (att ⟨p.1.spx, spx_nonempty_of_marked hw p.2 hp, p.1.isSimplex⟩), rfl⟩
  | ⟨Sum.inr wx, hwx⟩ => ⟨Sum.inr wx, hwx⟩

/-- The retraction lands in the copy of `X`. -/
theorem zChamberRetr_mem (hw : M w) (z : ZChamber M att w) :
    ∃ x, (zChamberRetr hw z).1 = zNew (att := att) ⟨w, hw⟩ x := by
  rcases z with ⟨p | ⟨u, x⟩, hz⟩
  · tauto
  · refine ⟨x, ?_⟩
    show Sum.inr (u, x) = Sum.inr ((⟨w, hw⟩ : {w : CayGroup A // M w}), x)
    have hu : u = (⟨w, hw⟩ : {w : CayGroup A // M w}) := Subtype.ext hz
    rw [hu]

/-- **The retraction lies below the identity**: this is the mapping cylinder identity `i r ≤ id`
of the chosen orientation, and it turns the prism operator into a chain homotopy. -/
theorem zChamberRetr_le (hw : M w) (z : ZChamber M att w) : zChamberRetr hw z ≤ z := by
  rcases z with ⟨p | wx, hz⟩
  · exact ⟨hz, spx_nonempty_of_marked hw p.2 hz, le_refl _⟩
  · rfl

/-- The retraction is monotone. -/
theorem zChamberRetr_monotone (hw : M w) :
    Monotone (zChamberRetr (att := att) hw) := by
  rintro ⟨p | ⟨u, x⟩, hz⟩ ⟨q | ⟨v, y⟩, hz'⟩ h
  · exact ⟨rfl, att.monotone (show (⟨p.1.spx, spx_nonempty_of_marked hw p.2 hz,
      p.1.isSimplex⟩ : NeSpx A) ≤
      ⟨q.1.spx, spx_nonempty_of_marked hw q.2 hz', q.1.isSimplex⟩ from h.1)⟩
  · exact h.elim
  · obtain ⟨hne, hx⟩ := h.2
    exact ⟨Subtype.ext hz, hx⟩
  · exact h

end ModifiedChamber

end Davis

namespace Davis

open RACG Mirror


variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}
  (attExt : Finset V →o X)
  (hext : ∀ (σ : Finset V) (h : σ.Nonempty ∧ IsSimplex A σ), attExt σ = att ⟨σ, h⟩)



/-- The inclusion of a copy of the base is monotone. -/
theorem zNew_monotone w :
    Monotone (zNew (A := A) (X := X) (M := M) (att := att) w) :=
  fun _ _ h => ⟨rfl, h⟩

end Davis

namespace Davis

open RACG Mirror Nerve


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### Local acyclicity, supported on the subposets -/

/-- **The chamber `F_x` is acyclic**, as a subgroup of chains of the ambient complex. -/
theorem acyclicIn_chamber x : AcyclicIn (InChamber (A := A) x) := by
  refine Nerve.acyclicIn_of_subtype _ ⟨(chamberApex x).1, (chamberApex x).2⟩ ?_
  intro c hc hcyc
  exact chamber_exists_bdry_eq_of_cycle x hc hcyc

/-- **The attaching subcomplex of the chamber `F_x` is acyclic**, as a subgroup of chains of the
ambient complex. -/
theorem acyclicIn_chamberInter {x} (hx : x ≠ 1) :
    AcyclicIn (fun p => InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty) := by
  refine Nerve.acyclicIn_of_subtype _ ⟨(interTop hx).1, (interTop hx).2⟩ ?_
  intro c hc hcyc
  exact chamberInter_exists_bdry_eq_of_cycle hx hc hcyc

/-! ### Adding one chamber -/

/-- **The gluing step for chains.**  Adding one chamber to an upward closed acyclic union whose
intersection with the chamber is the attaching subcomplex keeps the union acyclic. -/
theorem acyclicIn_union_chamber {x : CayGroup A} (hx : x ≠ 1) (Prev : Sph A → Prop)
    (hup : ∀ p q, p ≤ q → Prev p → Prev q)
    (hPrev : AcyclicIn Prev)
    (hinter : ∀ p, (Prev p ∧ InChamber x p) ↔
      (InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty)) :
    AcyclicIn (fun p => Prev p ∨ InChamber x p) := by
  refine Nerve.acyclicIn_union_of_unmixed (A := Prev) (B := InChamber (A := A) x)
    (fun _ => Iff.rfl) ?_ hPrev (acyclicIn_chamber x)
    (Nerve.acyclicIn_congr (fun p => (hinter p).symm) (acyclicIn_chamberInter hx))
  rintro a b hab (ha | ha) hb
  · tauto
  · grind [inChamber_of_le]

/-- Adding, one at a time, finitely many chambers of length `n + 1`. -/
theorem acyclicIn_upto_insert (n : ℕ) (hprev : AcyclicIn (Upto (A := A) n)) :
    ∀ (S : Set (CayGroup A)), S.Finite → (∀ y ∈ S, RACG.clen A y = n + 1) →
      AcyclicIn (fun p : Sph A => Upto n p ∨ ∃ y ∈ S, InChamber y p) := by
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => simp_all
  | @insert x S hxS hSfin ih =>
      intro hlen
      have hPrevAcyc := ih (fun y hy => hlen y (Set.mem_insert_of_mem _ hy))
      have hxlen := hlen x (Set.mem_insert _ _)
      have hx1 : x ≠ 1 := by
        intro h
        rw [h] at hxlen
        simp at hxlen
      set Prev := fun p => Upto n p ∨ ∃ y ∈ S, InChamber y p with hPrev
      have hup : ∀ p q : Sph A, p ≤ q → Prev p → Prev q := by
        rintro p q hpq (h | ⟨y, hy, hyp⟩)
        · exact Or.inl (upto_up hpq h)
        · exact Or.inr ⟨y, hy, inChamber_of_le hpq hyp⟩
      have hinter : ∀ p : Sph A, (Prev p ∧ InChamber x p) ↔
          (InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty) := by
        intro p
        constructor
        · rintro ⟨hprev', hpx⟩
          refine ⟨hpx, ?_⟩
          rcases hprev' with ⟨y, hy, hyp⟩ | ⟨y, hyS, hyp⟩
          · exact (mem_shorter_chamber_iff hpx).1 ⟨y, by omega, hyp⟩
          · refine (mem_earlier_chamber_iff hpx).1 ⟨y, ?_, ?_, hyp⟩
            · grind
            · rw [hlen y (Set.mem_insert_of_mem _ hyS), hxlen]
        · rintro ⟨hpx, hne⟩
          obtain ⟨y, hylt, hyp⟩ := (mem_shorter_chamber_iff hpx).2 hne
          exact ⟨Or.inl ⟨y, by omega, hyp⟩, hpx⟩
      have hmain := acyclicIn_union_chamber hx1 Prev hup hPrevAcyc hinter
      refine Nerve.acyclicIn_congr (fun p => ?_) hmain
      constructor
      · grind
      · grind

/-- **Every cycle supported on the first `n` length levels of chambers is a boundary there.** -/
theorem acyclicIn_upto (A : CommRel V) : ∀ n : ℕ, AcyclicIn (Upto (A := A) n) := by
  intro n
  induction n with
  | zero =>
      exact Nerve.acyclicIn_congr (fun p => (upto_zero_iff p).symm) (acyclicIn_chamber 1)
  | succ n ih =>
      have h := acyclicIn_upto_insert n ih {x : CayGroup A | RACG.clen A x = n + 1}
        (level_finite A (n + 1)) (fun _ hy => hy)
      refine Nerve.acyclicIn_congr (fun p => ?_) h
      constructor
      · rintro (⟨y, hy, hyp⟩ | ⟨y, hy, hyp⟩)
        · exact ⟨y, by omega, hyp⟩
        · exact ⟨y, le_of_eq hy, hyp⟩
      · rintro ⟨y, hy, hyp⟩
        rcases Nat.lt_or_ge (RACG.clen A y) (n + 1) with h' | h'
        · exact Or.inl ⟨y, by omega, hyp⟩
        · exact Or.inr ⟨y, le_antisymm hy h', hyp⟩

/-! ### Acyclicity of the whole complex -/

/-- A bound on the lengths of the representatives of the vertices occurring in a chain. -/
def chainBound (z : Nerve.Ch (Sph A)) : ℕ :=
  z.support.sup (fun l => (l.map (fun p => RACG.clen A p.rep)).sum)

theorem mem_incOn_upto_chainBound {z : Nerve.Ch (Sph A)} (hz : z ∈ Nerve.Inc (Sph A)) :
    z ∈ Nerve.IncOn (Upto (A := A) (chainBound z)) := by
  rw [Nerve.mem_incOn_iff]
  intro l hl
  refine ⟨(Nerve.mem_inc_iff z).1 hz l hl, ?_⟩
  intro p hp
  refine ⟨p.rep, ?_, inChamber_rep p⟩
  have h1 : RACG.clen A p.rep ≤ (l.map (fun q => RACG.clen A q.rep)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
  refine le_trans h1 ?_
  exact Finset.le_sup (f := fun l => (l.map (fun p => RACG.clen A p.rep)).sum) hl

/-- **`H_*(𝒟) = 0`.**  Every increasing cycle of the augmented simplicial chain complex of the
poset of spherical cosets — in every degree, in particular every two-cycle — is the boundary of
an increasing chain.  For `z ∈ C₂(𝒟)` with `∂z = 0` this produces `v ∈ C₃(𝒟)` with `∂₃ v = z`. -/
theorem exists_bdry_eq_of_cycle_davis (A : CommRel V) {z : Nerve.Ch (Sph A)}
    (hz : z ∈ Nerve.Inc (Sph A)) (hcyc : Nerve.bdry z = 0) :
    ∃ v ∈ Nerve.Inc (Sph A), Nerve.bdry v = z := by
  obtain ⟨v, hv, hdv⟩ :=
    acyclicIn_upto A (chainBound z) z (mem_incOn_upto_chainBound hz) hcyc
  exact ⟨v, Nerve.incOn_le_inc _ hv, hdv⟩

end Davis

namespace Davis

open RACG Mirror Nerve


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-- **The base subcomplex of `Z`**: the union of the adjoined copies of the base poset. -/
def InZBase : Zpos A X M att → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-! ### Ordinary chambers -/

omit [Fintype V] in
theorem not_isMarkedApex_apex {w} (hw : ¬ M w) :
    ¬ IsMarkedApex M (chamberPt w (isSimplex_empty (A := A))) := by
  rintro ⟨-, h⟩
  rw [chamberPt_empty_rep] at h
  exact hw h

/-- The apex of an unmarked chamber, as a cell of `Z`. -/
def zApex {w : CayGroup A} (hw : ¬ M w) : Zpos A X M att :=
  zOld (chamberPt w (isSimplex_empty (A := A))) (not_isMarkedApex_apex hw)

omit [Fintype V] in
theorem inZChamber_zApex {w} (hw : ¬ M w) :
    InZChamber w (zApex (X := X) (att := att) hw) :=
  chamberPt_inChamber w (isSimplex_empty (A := A))

omit [Fintype V] in
/-- The apex is the least cell of an unmarked chamber. -/
theorem zApex_le {w} (hw : ¬ M w) {z} (hz : InZChamber w z) :
    zApex (X := X) (att := att) hw ≤ z := by
  cases z with
  | inl p =>
      exact le_of_inChamber (chamberPt_inChamber w (isSimplex_empty (A := A))) hz
        (Finset.empty_subset _)
  | inr wx =>
      exact absurd (hz ▸ wx.1.2) hw

/-! ### Modified chambers -/

/-! ### The attaching intersection -/

/-- The attaching subcomplex of the chamber of `w` inside `Z` is the attaching subcomplex of the
chamber `F_w` of the Davis poset. -/
def zJSetOrderIso (w : CayGroup A) :
    {z : Zpos A X M att // ZJSet w z} ≃o ChamberInter A w where
  toFun z :=
    match z with
    | ⟨Sum.inl p, h⟩ => ⟨p.1, (jSet_iff.1 h).1, (jSet_iff.1 h).2⟩
    | ⟨Sum.inr _, h⟩ => h.elim
  invFun q :=
    ⟨zOld q.1 (by
        rintro ⟨hemp, -⟩
        obtain ⟨s, hs⟩ := q.2.2
        rw [hemp] at hs
        simp at hs),
      show JSet w q.1 from jSet_iff.2 ⟨q.2.1, q.2.2⟩⟩
  left_inv z := by
    rcases z with ⟨p | wx, h⟩
    · rfl
    · exact h.elim
  right_inv q := rfl
  map_rel_iff' {z z'} := by
    rcases z with ⟨p | wx, h⟩
    · rcases z' with ⟨q | wy, h'⟩
      · exact Iff.rfl
      · exact h'.elim
    · exact h.elim

/-! ### The filtration by word length -/

/-- The union of the chambers of `Z` of length at most `n`. -/
def ZUpto (n : ℕ) (z : Zpos A X M att) : Prop := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InZChamber y z

theorem zUpto_up {n : ℕ} {z z' : Zpos A X M att} (h : z ≤ z') (hz : ZUpto n z) : ZUpto n z' := by
  obtain ⟨y, hy, hyz⟩ := hz
  exact ⟨y, hy, inZChamber_of_le h hyz⟩

theorem zUpto_zero_iff (z : Zpos A X M att) : ZUpto 0 z ↔ InZChamber (1 : CayGroup A) z := by
  constructor
  · rintro ⟨y, hy, hyz⟩
    have := (RACG.clen_eq_zero_iff A).1 (Nat.le_zero.1 hy)
    rwa [this] at hyz
  · intro h
    exact ⟨1, by simp, h⟩

/-! ### The whole complex -/

/-- The length of the chamber a cell of `Z` belongs to. -/
def zlen : Zpos A X M att → ℕ
  | Sum.inl p => RACG.clen A p.1.rep
  | Sum.inr wx => RACG.clen A wx.1.1

theorem zUpto_zlen (z : Zpos A X M att) : ZUpto (zlen z) z := by
  cases z with
  | inl p => exact ⟨p.1.rep, le_refl _, inChamber_rep p.1⟩
  | inr wx => exact ⟨wx.1.1, le_refl _, rfl⟩

end Davis

namespace Comb


variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- One elementary cancellation between two paths, both lying inside the subposet `A`. -/
def StepIn (A : P → Prop) (a b : P) (l l' : List ((orderCx P).E × Bool)) : Prop :=
  Step (orderCx P) a b l l' ∧ PathIn A l ∧ PathIn A l'

/-- **Homotopy of edge paths inside a subposet**: the equivalence relation generated by the
elementary cancellations through paths lying inside `A`. -/
def HtpyIn (A : P → Prop) (a b : P) (p q : List ((orderCx P).E × Bool)) : Prop :=
  Relation.ReflTransGen (fun l l' => StepIn A a b l l' ∨ StepIn A a b l' l) p q

namespace HtpyIn

variable {A B : P → Prop} {a b c d : P} {p q r : List ((orderCx P).E × Bool)}

theorem refl p : HtpyIn A a b p p := Relation.ReflTransGen.refl

theorem trans (h : HtpyIn A a b p q) (h' : HtpyIn A a b q r) : HtpyIn A a b p r :=
  Relation.ReflTransGen.trans h h'

theorem symm (h : HtpyIn A a b p q) : HtpyIn A a b q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih

theorem of_step (h : StepIn A a b p q) : HtpyIn A a b p q :=
  Relation.ReflTransGen.single (Or.inl h)

/-- Forgetting the subposet: a homotopy inside `A` is a homotopy of the ambient complex. -/
theorem htpy (h : HtpyIn A a b p q) : Htpy (orderCx P) a b p q :=
  Relation.ReflTransGen.mono (fun _ _ hs => hs.imp (fun h => h.1) (fun h => h.1)) _ _ h

/-- Enlarging the subposet. -/
theorem mono (hAB : ∀ x, A x → B x) (h : HtpyIn A a b p q) : HtpyIn B a b p q :=
  Relation.ReflTransGen.mono
    (fun _ _ hs => hs.imp
      (fun h => ⟨h.1, pathIn_mono hAB h.2.1, pathIn_mono hAB h.2.2⟩)
      (fun h => ⟨h.1, pathIn_mono hAB h.2.1, pathIn_mono hAB h.2.2⟩)) _ _ h

/-- A homotopy inside `A` preserves the property of lying inside `A`. -/
theorem pathIn (h : HtpyIn A a b p q) (hp : PathIn A p) : PathIn A q := by
  induction h with
  | refl => exact hp
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact hs.2.2
      · exact hs.2.1

theorem isPath (h : HtpyIn A a b p q)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (orderCx P).src (orderCx P).tgt q a b := Htpy.isPath h.htpy hp

end HtpyIn

/-- An elementary cancellation survives inside a longer path. -/
theorem StepIn.append {A : P → Prop} {a b c d} {l l'}
    (h : StepIn A a b l l') {r s}
    (hr : IsPath (orderCx P).src (orderCx P).tgt r c a)
    (hs : IsPath (orderCx P).src (orderCx P).tgt s b d)
    (hrA : PathIn A r) (hsA : PathIn A s) :
    StepIn A c d (r ++ l ++ s) (r ++ l' ++ s) :=
  ⟨h.1.append hr hs, pathIn_append (pathIn_append hrA h.2.1) hsA,
    pathIn_append (pathIn_append hrA h.2.2) hsA⟩

theorem HtpyIn.congr_append {A : P → Prop} {a b c d} {p q}
    (h : HtpyIn A a b p q) {r s}
    (hr : IsPath (orderCx P).src (orderCx P).tgt r c a)
    (hs : IsPath (orderCx P).src (orderCx P).tgt s b d)
    (hrA : PathIn A r) (hsA : PathIn A s) :
    HtpyIn A c d (r ++ p ++ s) (r ++ q ++ s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with h | h
      · exact Or.inl (h.append hr hs hrA hsA)
      · exact Or.inr (h.append hr hs hrA hsA)

/-- Homotopies inside `A` may be concatenated. -/
theorem HtpyIn.append_congr {A : P → Prop} {a b c} {p p' q q'}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hq : IsPath (orderCx P).src (orderCx P).tgt q b c)
    (hpA : PathIn A p) (hqA : PathIn A q)
    (h : HtpyIn A a b p p') (h' : HtpyIn A b c q q') :
    HtpyIn A a c (p ++ q) (p' ++ q') := by
  have hp' := h.isPath hp
  have hp'A := h.pathIn hpA
  have h1 : HtpyIn A a c (p ++ q) (p' ++ q) := by
    simpa using
      h.congr_append (r := ([] : List ((orderCx P).E × Bool))) (s := q) rfl hq (pathIn_nil A) hqA
  have h2 : HtpyIn A a c (p' ++ q) (p' ++ q') := by
    simpa using
      h'.congr_append (r := p') (s := ([] : List ((orderCx P).E × Bool))) hp' rfl hp'A
        (pathIn_nil A)
  exact h1.trans h2

/-- Cancelling a path against its reverse, inside `A`. -/
theorem htpyIn_append_revPath {A : P → Prop} {p} {a b}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) (hpA : PathIn A p) :
    HtpyIn A a a (p ++ revPath p) [] := by
  induction p generalizing a with
  | nil => tauto
  | cons eb p ih =>
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      obtain ⟨hebA, hpA'⟩ := pathIn_of_cons hpA
      have hih := ih hrest hpA'
      have hebPath := isPath_single eb
      have hrevPath : IsPath (orderCx P).src (orderCx P).tgt [revGerm eb]
          (germTgt (orderCx P).src (orderCx P).tgt eb)
          (germSrc (orderCx P).src (orderCx P).tgt eb) := by
        exact ⟨(germSrc_revGerm (X := orderCx P) eb).symm,
          germTgt_revGerm (X := orderCx P) eb⟩
      have hsingleA := pathIn_cons hebA (pathIn_nil A)
      have hrevA : PathIn A [revGerm eb] := pathIn_cons hebA (pathIn_nil A)
      have hcongr :=
        hih.congr_append hebPath hrevPath hsingleA hrevA
      have hrw : (eb :: p) ++ revPath (eb :: p) = [eb] ++ (p ++ revPath p) ++ [revGerm eb] := by simp
      have hlast : HtpyIn A (germSrc (orderCx P).src (orderCx P).tgt eb)
          (germSrc (orderCx P).src (orderCx P).tgt eb) [eb, revGerm eb] [] := by
        refine HtpyIn.of_step ⟨⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩, ?_, pathIn_nil A⟩
        · simp
        · simp_all [pathIn_cons, pathIn_nil]
      rw [hrw]
      refine hcongr.trans ?_
      simpa using hlast

theorem htpyIn_revPath_append {A : P → Prop} {p} {a b}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) (hpA : PathIn A p) :
    HtpyIn A b b (revPath p ++ p) [] := by
  simpa using htpyIn_append_revPath (isPath_revPath hp) (pathIn_revPath hpA)

/-! ### Moving homotopies between a subposet and the ambient complex -/

/-- **Pushing a homotopy forward along a monotone map.**  If the values of `f` lie in the
subposet `C`, the image of a homotopy of the order complex of `Q` is a homotopy inside `C`. -/
theorem htpyIn_mapPath {C : P → Prop} f hf (hC : ∀ x, C (f x))
    {a b} {p q} (h : Htpy (orderCx Q) a b p q) :
    HtpyIn C (f a) (f b) (mapPath (orderCxMap f hf) p) (mapPath (orderCxMap f hf) q) := by
  have hpathIn : ∀ l, PathIn C (mapPath (orderCxMap f hf) l) := by
    intro l e he
    simp only [mapPath, List.mem_map] at he
    obtain ⟨x, -, rfl⟩ := he
    exact ⟨hC _, hC _⟩
  have hstep : ∀ l l', Step (orderCx Q) a b l l' →
      StepIn C (f a) (f b) (mapPath (orderCxMap f hf) l) (mapPath (orderCxMap f hf) l') := by
    intro l l' hs
    refine ⟨?_, hpathIn l, hpathIn l'⟩
    obtain ⟨hl, hl', hc⟩ := hs
    refine ⟨isPath_mapPath (orderCxMap f hf) hl, isPath_mapPath (orderCxMap f hf) hl', ?_⟩
    rcases hc with ⟨p', q', eb, hlEq, hl'Eq⟩ | ⟨p', q', t, hlEq, hl'Eq⟩
    · refine Or.inl ⟨mapPath (orderCxMap f hf) p', mapPath (orderCxMap f hf) q',
        ((orderCxMap f hf).onE eb.1, eb.2), ?_, ?_⟩
      · aesop
      · simp_all
    · refine Or.inr ⟨mapPath (orderCxMap f hf) p', mapPath (orderCxMap f hf) q',
        (orderCxMap f hf).onF t, ?_, ?_⟩
      · rw [hlEq]
        have hatt : mapPath (orderCxMap f hf) ((orderCx Q).att t) =
            (orderCx P).att ((orderCxMap f hf).onF t) := by
          rw [(orderCxMap f hf).att_onF t]; rfl
        simp [mapPath, orderCxMap, orderCx]
      · simp_all
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
      rcases hs with hel | hel
      · exact ih.trans (HtpyIn.of_step (hstep _ _ hel))
      · exact ih.trans (HtpyIn.of_step (hstep _ _ hel)).symm

/-! ### Lifting a homotopy inside `A` to the order complex of `A` -/

section Lift

variable {C : P → Prop}

theorem liftPathIn_append l l' h
    h' hall :
    liftPathIn (A := C) (l ++ l') hall = liftPathIn l h ++ liftPathIn l' h' := by
  induction l with
  | nil => rfl
  | cons e t ih => grind [liftPathIn, List.cons.injEq]

/-- The lift of the attaching path of a two-cell whose vertices lie in `C` is the attaching
path of the corresponding two-cell of the subposet. -/
theorem liftPathIn_att t hx hy hz
    h :
    liftPathIn (A := C) ((orderCx P).att t) h =
      (orderCx {x : P // C x}).att
        (⟨(⟨t.1.1, hx⟩, ⟨t.1.2.1, hy⟩, ⟨t.1.2.2, hz⟩), t.2.1, t.2.2⟩ : OrdTri {x : P // C x}) :=
  rfl

/-- **Lifting a homotopy inside `C` to the order complex of `C`.** -/
theorem htpy_lift_of_htpyIn {a b} {p q}
    (h : HtpyIn C a b p q) ha hb hp hq :
    Htpy (orderCx {x : P // C x}) ⟨a, ha⟩ ⟨b, hb⟩ (liftPathIn p hp) (liftPathIn q hq) := by
  have hstep : ∀ l l', ∀ (hl : PathIn C l) (hl' : PathIn C l'),
      StepIn C a b l l' →
      Step (orderCx {x : P // C x}) ⟨a, ha⟩ ⟨b, hb⟩ (liftPathIn l hl) (liftPathIn l' hl') := by
    intro l l' hl hl' hs
    obtain ⟨⟨hpl, hpl', hc⟩, -, -⟩ := hs
    refine ⟨isPath_liftPathIn l hl ha hb hpl, isPath_liftPathIn l' hl' ha hb hpl', ?_⟩
    rcases hc with ⟨p', q', eb, hlEq, hl'Eq⟩ | ⟨p', q', t, hlEq, hl'Eq⟩
    · subst hlEq
      subst hl'Eq
      have hp' := pathIn_of_append_left hl
      have hrest := pathIn_of_append_right hl
      have heb := (pathIn_of_cons hrest).1
      have hq' := (pathIn_of_cons (pathIn_of_cons hrest).2).2
      refine Or.inl ⟨liftPathIn p' hp', liftPathIn q' hq', liftGermIn eb heb, ?_, ?_⟩
      · rw [liftPathIn_append p' (eb :: revGerm eb :: q') hp' hrest]
        rfl
      · simp_all [liftPathIn_append]
    · subst hlEq
      subst hl'Eq
      have hfront := pathIn_of_append_left hl
      have hp' := pathIn_of_append_left hfront
      have hatt := pathIn_of_append_right hfront
      have hq' := pathIn_of_append_right hl
      have h1 := hatt ((⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P), true) (by simp [orderCx])
      have h2 := hatt ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P), true) (by simp [orderCx])
      have hx := h1.1
      have hy := h1.2
      have hz := h2.2
      refine Or.inr ⟨liftPathIn p' hp', liftPathIn q' hq',
        (⟨(⟨t.1.1, hx⟩, ⟨t.1.2.1, hy⟩, ⟨t.1.2.2, hz⟩), t.2.1, t.2.2⟩ : OrdTri {x : P // C x}),
        ?_, ?_⟩
      · grind [liftPathIn_append, liftPathIn_att]
      · simp_all [liftPathIn_append]
  revert hq
  induction h with
  | refl => tauto
  | @tail u v _ hs ih =>
      intro hq
      have hu : PathIn C u := by
        rcases hs with h' | h'
        · exact h'.2.1
        · exact h'.2.2
      refine (ih hu).trans ?_
      rcases hs with h' | h'
      · simp_all [Htpy.of_step]
      · exact (Htpy.of_step (hstep v u hq hu h')).symm

end Lift

end Comb

namespace Comb


variable {P Q : Type u} [Preorder P] [Preorder Q]

/-! ### Injectivity on path classes -/

/-- **`B` is injective on path classes inside `U`**: a loop inside `B` that is null-homotopic
inside `U` is null-homotopic inside `B`. -/
def InjIn (U B : P → Prop) : Prop :=
  ∀ (v : P) (l : List ((orderCx P).E × Bool)), B v →
    IsPath (orderCx P).src (orderCx P).tgt l v v → PathIn B l →
    HtpyIn U v v l [] → HtpyIn B v v l []

/-- Every loop inside `J` is null-homotopic inside `J`. -/
def SimplyConnectedIn (J : P → Prop) : Prop :=
  ∀ (v : P) (l : List ((orderCx P).E × Bool)), J v →
    IsPath (orderCx P).src (orderCx P).tgt l v v → PathIn J l → HtpyIn J v v l []

theorem injIn_self (U : P → Prop) : InjIn U U := fun _ _ _ _ _ h => h

/-- Both endpoints of an oriented edge with endpoints in `C` lie in `C`. -/
theorem germ_ends {C : P → Prop} {eb} (h : C eb.1.1.1 ∧ C eb.1.1.2) :
    C (germSrc (orderCx P).src (orderCx P).tgt eb) ∧
      C (germTgt (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, tag⟩ := eb
  cases tag <;> tauto

/-- Injectivity on path classes only depends on the ambient subposet up to equivalence. -/
theorem injIn_congr_left {U U' B : P → Prop} (h : ∀ x, U x ↔ U' x) (hinj : InjIn U B) :
    InjIn U' B :=
  fun v l hv hp hl hh => hinj v l hv hp hl (HtpyIn.mono (fun x hx => (h x).2 hx) hh)

/-- Injectivity on path classes composes. -/
theorem injIn_trans {U A B : P → Prop} (hBA : ∀ x, B x → A x)
    (hUA : InjIn U A) (hAB : InjIn A B) : InjIn U B := by
  intro v l hv hp hl h
  exact hAB v l hv hp hl (hUA v l (hBA v hv) hp (pathIn_mono hBA hl) h)

/-- Simple connectedness of a subposet, in the form produced by the order-complex results of the
project. -/
theorem simplyConnectedIn_of_simplyConnected {J : P → Prop}
    (hJ : SimplyConnected (orderCx {x : P // J x})) : SimplyConnectedIn J := by
  intro v l hv hp hl
  have hlift := isPath_liftPathIn l hl hv hv hp
  have hnull := hJ ⟨v, hv⟩ (liftPathIn l hl) hlift
  have h := htpyIn_mapPath (C := J) (fun x : {x : P // J x} => (x : P)) monotone_subtypeVal
    (fun x => x.2) hnull
  rw [show mapPath (orderCxMap (fun x : {x : P // J x} => (x : P)) monotone_subtypeVal)
      (liftPathIn l hl) = l from mapPath_liftPathIn l hl] at h
  simp_all

/-! ### The retraction on paths -/

section Retr

variable (A : P → Prop) (j0 : P) (γ : P → List ((orderCx P).E × Bool))

open Classical in
/-- The retraction on vertices: a vertex of `A` stays where it is, any other vertex goes to the
base vertex `j0` of the intersection. -/
def retrVert (u : P) : P := if A u then u else j0

open Classical in
/-- The retraction on oriented edges: an edge of `A` is unchanged, any other edge `u → v` is
replaced by `γ u ⁻¹ γ v`. -/
def retrGerm (eb : (orderCx P).E × Bool) : List ((orderCx P).E × Bool) :=
  if A eb.1.1.1 ∧ A eb.1.1.2 then [eb]
  else revPath (γ (germSrc (orderCx P).src (orderCx P).tgt eb)) ++
    γ (germTgt (orderCx P).src (orderCx P).tgt eb)

/-- The retraction on edge paths. -/
def retrPath : List ((orderCx P).E × Bool) → List ((orderCx P).E × Bool)
  | [] => []
  | eb :: t => retrGerm A γ eb ++ retrPath t

variable {A j0 γ}

@[simp] theorem retrPath_nil : retrPath A γ [] = [] := rfl

@[simp] theorem retrPath_cons eb t :
    retrPath A γ (eb :: t) = retrGerm A γ eb ++ retrPath A γ t := rfl

theorem retrPath_append l l' :
    retrPath A γ (l ++ l') = retrPath A γ l ++ retrPath A γ l' := by
  induction l with
  | nil => rfl
  | cons eb t ih => simp_all

omit [Preorder P] in
theorem retrVert_of_mem {u} (hu : A u) : retrVert A j0 u = u := by simp_all [retrVert]

theorem retrVert_of_not_mem {u} (hu : ¬ A u) : retrVert A j0 u = j0 := by simp_all [retrVert]

theorem retrGerm_of_mem {eb} (h : A eb.1.1.1 ∧ A eb.1.1.2) :
    retrGerm A γ eb = [eb] := by simp_all [retrGerm]

theorem retrGerm_of_not_mem {eb} (h : ¬ (A eb.1.1.1 ∧ A eb.1.1.2)) :
    retrGerm A γ eb = revPath (γ (germSrc (orderCx P).src (orderCx P).tgt eb)) ++
      γ (germTgt (orderCx P).src (orderCx P).tgt eb) := by simp_all [retrGerm]

/-- A path inside `A` is returned unchanged. -/
theorem retrPath_eq_self {l} (hl : PathIn A l) :
    retrPath A γ l = l := by
  induction l with
  | nil => rfl
  | cons eb t ih => grind [retrPath_cons, retrGerm_of_mem, List.singleton_append, pathIn_of_cons]

/-- The retraction lands inside `A`. -/
theorem pathIn_retrPath (hγA : ∀ u, PathIn A (γ u)) l :
    PathIn A (retrPath A γ l) := by
  induction l with
  | nil => exact pathIn_nil A
  | cons eb t ih =>
      refine pathIn_append ?_ ih
      by_cases h : A eb.1.1.1 ∧ A eb.1.1.2
      · simp_all [retrGerm_of_mem, pathIn_cons, pathIn_nil]
      · simp_all [retrGerm_of_not_mem, pathIn_append, pathIn_revPath]

end Retr

/-! ### The gluing step -/

section Gluing

variable {A B U J : P → Prop} {j0 : P} {γ : P → List ((orderCx P).E × Bool)}

variable (hJA : ∀ x, J x → A x) (hJmk : ∀ x, A x → B x → J x)
  (hγpath : ∀ u : P, J u → IsPath (orderCx P).src (orderCx P).tgt (γ u) j0 u)
  (hγin : ∀ u : P, PathIn J (γ u)) (hγnil : ∀ u : P, ¬ J u → γ u = [])

include hJA hγin in
theorem pathIn_gamma_of_subset u : PathIn A (γ u) :=
  pathIn_mono hJA (hγin u)

include hJA hJmk hγpath hγnil in
/-- The chosen path from the base vertex to the image of a vertex of `B`. -/
theorem isPath_gamma {u} (hu : B u) :
    IsPath (orderCx P).src (orderCx P).tgt (γ u) j0 (retrVert A j0 u) := by
  by_cases hA : A u
  · simp_all [retrVert_of_mem]
  · rw [retrVert_of_not_mem hA, hγnil u (fun h => hA (hJA u h))]
    rfl

include hJA hJmk hγpath hγnil in
/-- The image of an oriented edge is a path between the images of its endpoints. -/
theorem isPath_retrGerm (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    {eb} (h1 : U eb.1.1.1) (h2 : U eb.1.1.2) :
    IsPath (orderCx P).src (orderCx P).tgt (retrGerm A γ eb)
      (retrVert A j0 (germSrc (orderCx P).src (orderCx P).tgt eb))
      (retrVert A j0 (germTgt (orderCx P).src (orderCx P).tgt eb)) := by
  by_cases hA : A eb.1.1.1 ∧ A eb.1.1.2
  · rw [retrGerm_of_mem hA]
    have hAs := germ_ends hA
    rw [retrVert_of_mem hAs.1, retrVert_of_mem hAs.2]
    exact isPath_single _
  · rw [retrGerm_of_not_mem hA]
    have hB : B eb.1.1.1 ∧ B eb.1.1.2 := by grind
    have hBs := germ_ends hB
    refine isPath_append_iff.mpr ⟨j0, ?_, isPath_gamma hJA hJmk hγpath hγnil hBs.2⟩
    exact isPath_revPath (isPath_gamma hJA hJmk hγpath hγnil hBs.1)

include hJA hJmk hγpath hγnil in
/-- The image of a path is a path between the images of its endpoints. -/
theorem isPath_retrPath (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b)) :
    ∀ (l : List ((orderCx P).E × Bool)) {a b : P},
      IsPath (orderCx P).src (orderCx P).tgt l a b → PathIn U l →
      IsPath (orderCx P).src (orderCx P).tgt (retrPath A γ l) (retrVert A j0 a)
        (retrVert A j0 b) := by
  intro l
  induction l with
  | nil => simp
  | cons eb t ih =>
      intro a b hp hU
      obtain ⟨ha, hrest⟩ := hp
      subst ha
      obtain ⟨hUe, hUt⟩ := pathIn_of_cons hU
      refine isPath_append_iff.mpr
        ⟨retrVert A j0 (germTgt (orderCx P).src (orderCx P).tgt eb), ?_, ih hrest hUt⟩
      exact isPath_retrGerm hJA hJmk hγpath hγnil hmix hUe.1 hUe.2

include hJA hJmk hγpath hγin in
theorem htpyIn_retrGerm_of_pathIn_B (hJsc : SimplyConnectedIn J) (hj0 : J j0)
    {eb} (hB : B eb.1.1.1 ∧ B eb.1.1.2) :
    HtpyIn A (retrVert A j0 (germSrc (orderCx P).src (orderCx P).tgt eb))
      (retrVert A j0 (germTgt (orderCx P).src (orderCx P).tgt eb))
      (retrGerm A γ eb)
      (revPath (γ (germSrc (orderCx P).src (orderCx P).tgt eb)) ++
        γ (germTgt (orderCx P).src (orderCx P).tgt eb)) := by
  by_cases hA : A eb.1.1.1 ∧ A eb.1.1.2
  · set s : P := germSrc (orderCx P).src (orderCx P).tgt eb
    set t : P := germTgt (orderCx P).src (orderCx P).tgt eb
    have hAs := germ_ends hA; have hBs := germ_ends hB
    have hγs := hγpath s (hJmk s hAs.1 hBs.1); have hγt := hγpath t (hJmk t hAs.2 hBs.2)
    have hγsA := pathIn_gamma_of_subset hJA hγin s; have hγtA := pathIn_gamma_of_subset hJA hγin t
    have hebPath := isPath_single eb; have hebA := pathIn_cons hA (pathIn_nil A)
    have hnull := HtpyIn.mono hJA (hJsc j0 _ hj0 (hγs.append (hebPath.append (isPath_revPath hγt)))
      (pathIn_append (hγin s) (pathIn_append (pathIn_cons ⟨hJmk _ hA.1 hB.1, hJmk _ hA.2 hB.2⟩ (pathIn_nil J))
        (pathIn_revPath (hγin t)))))
    have hconj := hnull.congr_append (isPath_revPath hγs) hγt (pathIn_revPath hγsA) hγtA
    have hstep1 := HtpyIn.append_congr hebPath ((isPath_revPath hγt).append hγt)
      hebA (pathIn_append (pathIn_revPath hγtA) hγtA) (HtpyIn.refl _) (htpyIn_revPath_append hγt hγtA)
    have hstep2 := HtpyIn.append_congr ((isPath_revPath hγs).append hγs)
      (hebPath.append ((isPath_revPath hγt).append hγt))
      (pathIn_append (pathIn_revPath hγsA) hγsA)
      (pathIn_append hebA (pathIn_append (pathIn_revPath hγtA) hγtA))
      (htpyIn_revPath_append hγs hγsA) (HtpyIn.refl _)
    have hmain : HtpyIn A s t [eb] (revPath (γ s) ++ γ t) := by
      refine ((show HtpyIn A s t [eb] _ by simpa using hstep1.symm).trans hstep2.symm).trans ?_
      rw [show (revPath (γ s) ++ γ s) ++ ([eb] ++ (revPath (γ t) ++ γ t)) =
          revPath (γ s) ++ (γ s ++ ([eb] ++ revPath (γ t))) ++ γ t by simp [List.append_assoc]]
      simpa using hconj
    rw [retrGerm_of_mem hA, retrVert_of_mem hAs.1, retrVert_of_mem hAs.2]
    exact hmain
  · rw [retrGerm_of_not_mem hA]; exact HtpyIn.refl _

include hJA hJmk hγpath hγin hγnil in
theorem htpyIn_retrPath_of_pathIn_B (hJsc : SimplyConnectedIn J) (hj0 : J j0) :
    ∀ (l : List ((orderCx P).E × Bool)) {u v : P},
      IsPath (orderCx P).src (orderCx P).tgt l u v → PathIn B l → B u → B v →
      HtpyIn A (retrVert A j0 u) (retrVert A j0 v) (retrPath A γ l)
        (revPath (γ u) ++ γ v) := by
  intro l; induction l with
  | nil =>
      intro u v hp _ hu _
      obtain rfl : u = v := hp
      exact (htpyIn_revPath_append (isPath_gamma hJA hJmk hγpath hγnil hu) (pathIn_gamma_of_subset hJA hγin u)).symm
  | cons eb t ih =>
      intro u v ⟨ha, hrest⟩ hBl hu hv
      subst ha
      obtain ⟨hBe, hBt⟩ := pathIn_of_cons hBl
      set m : P := germTgt (orderCx P).src (orderCx P).tgt eb
      have hBm := (germ_ends hBe).2
      have hγu := isPath_gamma hJA hJmk hγpath hγnil hu
      have hγm := isPath_gamma hJA hJmk hγpath hγnil hBm
      have hγv := isPath_gamma hJA hJmk hγpath hγnil hv
      have hγuA := pathIn_gamma_of_subset hJA hγin (germSrc (orderCx P).src (orderCx P).tgt eb)
      have hγmA := pathIn_gamma_of_subset hJA hγin m
      have hγvA := pathIn_gamma_of_subset hJA hγin v
      have hgerm := htpyIn_retrGerm_of_pathIn_B (A := A) (γ := γ) hJA hJmk hγpath hγin hJsc hj0 hBe
      have hih := ih hrest hBt hBm hv
      have hfirstA : PathIn A (retrGerm A γ eb) := by
        by_cases hA : A eb.1.1.1 ∧ A eb.1.1.2
        · rw [retrGerm_of_mem hA]; exact pathIn_cons hA (pathIn_nil A)
        · rw [retrGerm_of_not_mem hA]; exact pathIn_append (pathIn_revPath hγuA) hγmA
      refine (HtpyIn.append_congr (HtpyIn.isPath hgerm.symm ((isPath_revPath hγu).append hγm))
        (HtpyIn.isPath hih.symm ((isPath_revPath hγm).append hγv))
        hfirstA (pathIn_retrPath (fun x => pathIn_gamma_of_subset hJA hγin x) t) hgerm hih).trans ?_
      have hmid := (htpyIn_append_revPath hγm hγmA).congr_append (isPath_revPath hγu) hγv (pathIn_revPath hγuA) hγvA
      simpa [List.append_assoc] using hmid

include hJA hJmk hγpath hγin hγnil in
theorem htpyIn_retrPath_of_stepIn
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hJsc : SimplyConnectedIn J) (hj0 : J j0) {a b}
    {l l'} (h : StepIn U a b l l') :
    HtpyIn A (retrVert A j0 a) (retrVert A j0 b) (retrPath A γ l) (retrPath A γ l') := by
  obtain ⟨⟨hpl, hpl', hc⟩, hUl, hUl'⟩ := h
  have hγA := fun x => pathIn_gamma_of_subset hJA hγin x
  rcases hc with ⟨p', q', eb, rfl, rfl⟩ | ⟨p', q', t, rfl, rfl⟩
  · have hUp' := pathIn_of_append_left hUl
    obtain ⟨hUe, hUrest'⟩ := pathIn_of_cons (pathIn_of_append_right hUl)
    have hUq' := (pathIn_of_cons hUrest').2
    obtain ⟨c, hpc, hcs, -, hq'⟩ := isPath_append_iff.mp hpl
    have hPp' := isPath_retrPath hJA hJmk hγpath hγnil hmix p' hpc hUp'
    have hPq' := isPath_retrPath hJA hJmk hγpath hγnil hmix q' hq' hUq'
    have hkey : HtpyIn A (retrVert A j0 (germSrc (orderCx P).src (orderCx P).tgt eb))
        (retrVert A j0 (germSrc (orderCx P).src (orderCx P).tgt eb))
        (retrGerm A γ eb ++ retrGerm A γ (revGerm eb)) [] := by
      by_cases hA : A eb.1.1.1 ∧ A eb.1.1.2
      · have hA' : A (revGerm eb).1.1.1 ∧ A (revGerm eb).1.1.2 := hA
        rw [retrGerm_of_mem hA, retrGerm_of_mem hA']
        refine HtpyIn.of_step ⟨⟨⟨retrVert_of_mem (germ_ends hA).1, by simp,
          by simp [retrVert_of_mem (germ_ends hA).1, germTgt_revGerm]⟩,
          rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩, by simp_all [pathIn_cons, pathIn_nil], pathIn_nil A⟩
      · have hA' : ¬ (A (revGerm eb).1.1.1 ∧ A (revGerm eb).1.1.2) := hA
        rw [retrGerm_of_not_mem hA, retrGerm_of_not_mem hA']
        have hB : B eb.1.1.1 ∧ B eb.1.1.2 := (hmix _ _ eb.1.2 hUe.1 hUe.2).resolve_left hA
        have hBs := germ_ends hB
        set s : P := germSrc (orderCx P).src (orderCx P).tgt eb
        set t : P := germTgt (orderCx P).src (orderCx P).tgt eb
        have hγs := isPath_gamma hJA hJmk hγpath hγnil hBs.1
        have hγt := isPath_gamma hJA hJmk hγpath hγnil hBs.2
        rw [germSrc_revGerm (X := orderCx P) eb, germTgt_revGerm (X := orderCx P) eb,
          show (revPath (γ s) ++ γ t) ++ (revPath (γ t) ++ γ s) =
            revPath (γ s) ++ (γ t ++ revPath (γ t)) ++ γ s by simp [List.append_assoc]]
        exact ((htpyIn_append_revPath hγt (hγA t)).congr_append (isPath_revPath hγs) hγs
          (pathIn_revPath (hγA s)) (hγA s)).trans (by simpa using htpyIn_revPath_append hγs (hγA s))
    have hcs' := hcs; subst hcs'
    have hglue := hkey.congr_append hPp' (by rwa [germTgt_revGerm (X := orderCx P) eb] at hPq')
      (pathIn_retrPath hγA p') (pathIn_retrPath hγA q')
    have hrwl : retrPath A γ (p' ++ eb :: revGerm eb :: q') =
        retrPath A γ p' ++ (retrGerm A γ eb ++ retrGerm A γ (revGerm eb)) ++ retrPath A γ q' := by
      rw [retrPath_append]; simp [retrPath, List.append_assoc]
    simp_all [retrPath_append]
  · have hfront := pathIn_of_append_left hUl
    have hUp' := pathIn_of_append_left hfront
    have hUatt := pathIn_of_append_right hfront
    have hUq' := pathIn_of_append_right hUl
    obtain ⟨c, hfrontPath, hq'⟩ := isPath_append_iff.mp hpl
    obtain ⟨d, hpc, hd, -, -, hc⟩ := isPath_append_iff.mp hfrontPath
    have hbase := hd; have hbase' : c = t.1.1 := hc.symm; subst hbase; subst hbase'
    have hPp' := isPath_retrPath hJA hJmk hγpath hγnil hmix p' hpc hUp'
    have hPq' := isPath_retrPath hJA hJmk hγpath hγnil hmix q' hq' hUq'
    have hv1 := hUatt ((⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P), true) (by simp [orderCx])
    have hv2 := hUatt ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P), true) (by simp [orderCx])
    have hattS {S : P → Prop} (h : S t.1.1 ∧ S t.1.2.1 ∧ S t.1.2.2) : PathIn S ((orderCx P).att t) := by
      intro e he
      have hmem : e = ((⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P), true) ∨
          e = ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P), true) ∨
          e = ((⟨(t.1.1, t.1.2.2), le_trans t.2.1 t.2.2⟩ : OrdEdge P), false) := by
        simpa [orderCx, or_assoc] using he
      rcases hmem with rfl | rfl | rfl <;> tauto
    have hkey : HtpyIn A (retrVert A j0 t.1.1) (retrVert A j0 t.1.1)
        (retrPath A γ ((orderCx P).att t)) [] := by
      by_cases hallA : A t.1.1 ∧ A t.1.2.1 ∧ A t.1.2.2
      · rw [retrPath_eq_self (hattS hallA), retrVert_of_mem hallA.1]
        exact HtpyIn.of_step ⟨⟨(orderCx P).att_isLoop t, rfl, Or.inr ⟨[], [], t, by simp, rfl⟩⟩,
          hattS hallA, pathIn_nil A⟩
      · have hallB : B t.1.1 ∧ B t.1.2.1 ∧ B t.1.2.2 := by
          have h1 := hmix _ _ t.2.1 hv1.1 hv1.2; have h2 := hmix _ _ t.2.2 hv1.2 hv2.2
          have h3 := hmix _ _ (le_trans t.2.1 t.2.2) hv1.1 hv2.2; tauto
        exact (htpyIn_retrPath_of_pathIn_B (A := A) (γ := γ) hJA hJmk hγpath hγin hγnil hJsc hj0
          ((orderCx P).att t) ((orderCx P).att_isLoop t) (hattS hallB) hallB.1 hallB.1).trans
          (htpyIn_revPath_append (isPath_gamma hJA hJmk hγpath hγnil hallB.1) (hγA t.1.1))
    have hglue := hkey.congr_append hPp' hPq' (pathIn_retrPath hγA p') (pathIn_retrPath hγA q')
    simpa [retrPath_append] using hglue

include hJA hJmk hγpath hγin hγnil in
/-- The retraction respects homotopies inside `U`. -/
theorem htpyIn_retrPath_of_htpyIn
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hJsc : SimplyConnectedIn J) (hj0 : J j0) {a b}
    {p q} (h : HtpyIn U a b p q) :
    HtpyIn A (retrVert A j0 a) (retrVert A j0 b) (retrPath A γ p) (retrPath A γ q) := by
  induction h with
  | refl => exact HtpyIn.refl _
  | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with hs | hs
      · exact htpyIn_retrPath_of_stepIn hJA hJmk hγpath hγin hγnil hmix hJsc hj0 hs
      · exact (htpyIn_retrPath_of_stepIn hJA hJmk hγpath hγin hγnil hmix hJsc hj0 hs).symm

end Gluing

/-- **The gluing step for injectivity on path classes.**  If `U = A ∪ B`, no comparability inside
`U` is mixed, and the intersection `J = A ∩ B` is nonempty, connected and simply connected, then
a loop inside `A` which is null-homotopic inside `U` is null-homotopic inside `A`.  Nothing is
assumed about `B`. -/
theorem injIn_union_of_unmixed {A B U J : P → Prop}
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hJdef : ∀ x, J x ↔ (A x ∧ B x))
    (hJconn : ConnectedIn J) (hJsc : SimplyConnectedIn J)
    {j0} (hj0 : J j0) :
    InjIn U A := by
  have hJA := fun x h => ((hJdef x).1 h).1
  have hJmk := fun x h h' => (hJdef x).2 ⟨h, h'⟩
  -- choose the paths `γ`
  have hex : ∀ u, ∃ g,
      (J u → IsPath (orderCx P).src (orderCx P).tgt g j0 u) ∧ PathIn J g ∧ (¬ J u → g = []) := by
    intro u
    by_cases hu : J u
    · aesop
    · simp_all [pathIn_nil]
  choose γ hγpath hγin hγnil using hex
  intro v l hv hp hl hnull
  have h := htpyIn_retrPath_of_htpyIn (A := A) (B := B) (J := J) (γ := γ) hJA hJmk
    hγpath hγin hγnil hmix hJsc hj0 hnull
  simp_all [retrPath_eq_self, retrVert_of_mem, retrPath_nil]

/-! ### The initial step: a monotone retraction -/

/-- A monotone map that fixes the vertices of `B` returns a path of `B` unchanged. -/
theorem mapPath_liftPathIn_of_fix {C B : P → Prop} f hf
    (hfix : ∀ z, B z.1 → f z = z.1) :
    ∀ (l : List ((orderCx P).E × Bool)) (hl : PathIn C l), PathIn B l →
      mapPath (orderCxMap f hf) (liftPathIn l hl) = l
  | [], _, _ => rfl
  | e :: t, hl, hB => by
      have hrest : mapPath (orderCxMap f hf) (liftPathIn t (pathIn_of_cons hl).2) = t :=
        mapPath_liftPathIn_of_fix f hf hfix t (pathIn_of_cons hl).2 (pathIn_of_cons hB).2
      obtain ⟨he1, he2⟩ := (pathIn_of_cons hB).1
      obtain ⟨hc1, hc2⟩ := (pathIn_of_cons hl).1
      simp only [liftPathIn, mapPath, List.map_cons, List.cons.injEq]
      constructor
      · refine Prod.ext ?_ rfl
        refine Subtype.ext ?_
        refine Prod.ext ?_ ?_
        · exact hfix ⟨e.1.1.1, hc1⟩ he1
        · exact hfix ⟨e.1.1.2, hc2⟩ he2
      · exact hrest

/-- **A monotone retraction is injective on path classes.**  If the subposet `C` retracts
monotonically onto a smaller subposet `B`, fixing `B` pointwise, then a loop inside `B` that is
null-homotopic inside `C` is null-homotopic inside `B`. -/
theorem injIn_of_monotone_retraction {C B : P → Prop} (hBC : ∀ x, B x → C x)
    (f : {x : P // C x} → P) (hf : Monotone f) (hfB : ∀ z, B (f z))
    (hfix : ∀ z, B z.1 → f z = z.1) :
    InjIn C B := by
  intro v l hv hp hl hnull
  have hvC := hBC v hv
  have hlC := pathIn_mono hBC hl
  have hlift :=
    htpy_lift_of_htpyIn hnull hvC hvC hlC (pathIn_nil C)
  have hpush := htpyIn_mapPath (C := B) f hf hfB hlift
  rw [mapPath_liftPathIn_of_fix f hf hfix l hlC hl, hfix ⟨v, hvC⟩ hv] at hpush
  simpa [mapPath, liftPathIn] using hpush

/-! ### Passing to an increasing exhaustion -/

/-- **Finiteness of null-homotopies.**  A homotopy of the ambient complex only uses finitely many
cells, so it takes place inside one member of an increasing exhaustion. -/
theorem exists_htpyIn_of_htpy {D : ℕ → P → Prop} (hmono : ∀ m n, m ≤ n → ∀ x, D m x → D n x)
    (hcov : ∀ x, ∃ n, D n x) {a b} {p q}
    (h : Htpy (orderCx P) a b p q) : ∃ n, HtpyIn (D n) a b p q := by
  have hpath : ∀ l, ∃ n, PathIn (D n) l := by
    intro l
    induction l with
    | nil => simp [pathIn_nil]
    | cons e t ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨n1, hn1⟩ := hcov e.1.1.1
        obtain ⟨n2, hn2⟩ := hcov e.1.1.2
        refine ⟨max n (max n1 n2), pathIn_cons ⟨?_, ?_⟩ ?_⟩
        · grind
        · grind
        · grind [pathIn_mono, le_max_left]
  induction h with
  | refl => tauto
  | @tail u v _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m1, hm1⟩ := hpath u
      obtain ⟨m2, hm2⟩ := hpath v
      refine ⟨max n (max m1 m2), ?_⟩
      refine (HtpyIn.mono (hmono n _ (le_max_left _ _)) hn).trans ?_
      have hu :=
        pathIn_mono (hmono m1 _ (le_trans (le_max_left m1 m2) (le_max_right n _))) hm1
      have hv :=
        pathIn_mono (hmono m2 _ (le_trans (le_max_right m1 m2) (le_max_right n _))) hm2
      rcases hstep with hs | hs
      · exact HtpyIn.of_step ⟨hs, hu, hv⟩
      · exact (HtpyIn.of_step ⟨hs, hv, hu⟩).symm

end Comb

namespace Comb


variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]

/-- A homotopy inside the whole poset is an ordinary homotopy. -/
theorem htpyIn_true_iff {a b} {p q} :
    HtpyIn (fun _ : P => True) a b p q ↔ Htpy (orderCx P) a b p q := by
  constructor
  · exact HtpyIn.htpy
  · intro h
    refine Relation.ReflTransGen.mono (fun x y hs => ?_) _ _ h
    exact hs.imp (fun h => ⟨h, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩)
      (fun h => ⟨h, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩)

/-- A monotone map followed by a monotone left inverse returns an edge path unchanged. -/
theorem mapPath_comp_eq_self {f : Q → P} (hf : Monotone f) {g : P → Q} (hg : Monotone g)
    (hgf : ∀ y, g (f y) = y) :
    ∀ l,
      mapPath (orderCxMap g hg) (mapPath (orderCxMap f hf) l) = l
  | [] => rfl
  | e :: t => by
      simp only [mapPath, List.map_cons, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · refine Prod.ext ?_ rfl
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact hgf e.1.1.1
        · exact hgf e.1.1.2
      · simpa [mapPath] using mapPath_comp_eq_self hf hg hgf t

/-- Simple connectedness transfers along an order isomorphism. -/
theorem simplyConnected_orderCx_of_orderIso (e : P ≃o Q) (h : SimplyConnected (orderCx Q)) :
    SimplyConnected (orderCx P) := by
  intro a p hp
  have hmono : Monotone (e : P → Q) := fun _ _ hxy => e.monotone hxy
  have hmono' : Monotone (e.symm : Q → P) := fun _ _ hxy => e.symm.monotone hxy
  have himg := h (e a) (mapPath (orderCxMap (e : P → Q) hmono) p)
    (isPath_mapPath (orderCxMap (e : P → Q) hmono) hp)
  have hpush := mapPath_htpy (orderCxMap (e.symm : Q → P) hmono') himg
  rw [mapPath_comp_eq_self hmono hmono' (fun y => e.symm_apply_apply y) p] at hpush
  simp_all

/-- Connectivity transfers along an order isomorphism. -/
theorem isConnected_orderCx_of_orderIso (e : P ≃o Q) (h : IsConnected (orderCx Q)) :
    IsConnected (orderCx P) := by
  intro a b
  have hmono' : Monotone (e.symm : Q → P) := fun _ _ hxy => e.symm.monotone hxy
  obtain ⟨l, hl⟩ := h (e a) (e b)
  refine ⟨mapPath (orderCxMap (e.symm : Q → P) hmono') l, ?_⟩
  have := isPath_mapPath (orderCxMap (e.symm : Q → P) hmono') hl
  simp_all

/-- The lift of the image of an edge path, pushed back by a monotone retraction, is the original
path. -/
theorem mapPath_liftPathIn_mapPath {Bp : P → Prop} {f : Q → P} hf
    (hfB : ∀ y, Bp (f y)) {g : {z : P // Bp z} → Q} hg
    (hgf : ∀ y, g ⟨f y, hfB y⟩ = y) :
    ∀ (l : List ((orderCx Q).E × Bool)) (hl : PathIn Bp (mapPath (orderCxMap f hf) l)),
      mapPath (orderCxMap g hg) (liftPathIn (mapPath (orderCxMap f hf) l) hl) = l
  | [], _ => rfl
  | e :: t, hl => by
      have hrest := mapPath_liftPathIn_mapPath hf hfB hg hgf t (pathIn_of_cons hl).2
      simp only [mapPath, List.map_cons, liftPathIn, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · refine Prod.ext ?_ rfl
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact hgf e.1.1.1
        · exact hgf e.1.1.2
      · simpa [mapPath] using hrest

/-- The image of an edge path under a monotone map with values in `Bp` lies inside `Bp`. -/
theorem pathIn_mapPath_of_image {Bp : P → Prop} {f : Q → P} hf
    (hfB : ∀ y, Bp (f y)) l :
    PathIn Bp (mapPath (orderCxMap f hf) l) := by
  intro e he
  simp only [mapPath, List.mem_map] at he
  obtain ⟨x, -, rfl⟩ := he
  exact ⟨hfB _, hfB _⟩

/-- **From injectivity on path classes to injectivity on loops.**  If the image of a monotone map
`f` with a monotone retraction `g` is injective on path classes inside the whole poset, then a
loop of the source which becomes null-homotopic in the target is null-homotopic. -/
theorem htpy_nil_of_injIn {Bp : P → Prop} (hinj : InjIn (fun _ => True) Bp)
    {f : Q → P} hf (hfB : ∀ y, Bp (f y))
    {g : {z : P // Bp z} → Q} (hg : Monotone g) (hgf : ∀ y, g ⟨f y, hfB y⟩ = y)
    {y} {p}
    (hp : IsPath (orderCx Q).src (orderCx Q).tgt p y y)
    (h : Htpy (orderCx P) (f y) (f y) (mapPath (orderCxMap f hf) p) []) :
    Htpy (orderCx Q) y y p [] := by
  have hpB := pathIn_mapPath_of_image hf hfB p
  have hloop :=
    isPath_mapPath (orderCxMap f hf) hp
  have hIn :=
    hinj (f y) _ (hfB y) hloop hpB (htpyIn_true_iff.mpr h)
  have hlift :=
    htpy_lift_of_htpyIn hIn (hfB y) (hfB y) hpB (pathIn_nil Bp)
  have hpush := mapPath_htpy (orderCxMap g hg) hlift
  rw [mapPath_liftPathIn_mapPath hf hfB hg hgf p hpB] at hpush
  simp [orderCxMap_onV] at hpush
  rw [hgf y] at hpush
  simpa [mapPath, liftPathIn] using hpush

/-- **Injectivity of the induced map of fundamental groups.** -/
theorem pi1Map_injective_of_injIn {Bp : P → Prop} (hinj : InjIn (fun _ : P => True) Bp)
    {f : Q → P} hf (hfB : ∀ y, Bp (f y))
    {g : {z : P // Bp z} → Q} (hg : Monotone g) (hgf : ∀ y, g ⟨f y, hfB y⟩ = y) y :
    Function.Injective (Comb.pi1Map (orderCxMap f hf) y) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro c hc
  induction c using Quotient.inductionOn with
  | h p =>
      have h :=
        Quotient.exact hc
      exact Quotient.sound (htpy_nil_of_injIn hinj hf hfB hg hgf p.2 h)

end Comb

namespace Davis

open RACG Comb


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-! ### The copy of the base attached at a marked chamber -/

/-- The copy of the base poset glued into the modified chamber of `w`. -/
def InZBaseAt (w : CayGroup A) : Zpos A X M att → Prop
  | Sum.inl _ => False
  | Sum.inr wx => wx.1.1 = w

theorem inZBaseAt_imp_inZChamber {w : CayGroup A} {z : Zpos A X M att}
    (h : InZBaseAt w z) : InZChamber w z := by
  cases z with
  | inl p => exact h.elim
  | inr wx => exact h

@[simp] theorem inZBaseAt_zNew (w : {w : CayGroup A // M w}) (x : X) :
    InZBaseAt (att := att) w.1 (zNew w x) := rfl

/-- The retraction of the copy of the base onto the base poset itself. -/
def zBaseRetr (w : CayGroup A) : {z : Zpos A X M att // InZBaseAt w z} → X
  | ⟨Sum.inl _, h⟩ => h.elim
  | ⟨Sum.inr wx, _⟩ => wx.2

@[simp] theorem zBaseRetr_zNew (w : {w : CayGroup A // M w}) (x : X) :
    zBaseRetr (att := att) w.1 ⟨zNew w x, inZBaseAt_zNew w x⟩ = x := rfl

theorem zBaseRetr_monotone w :
    Monotone (zBaseRetr (A := A) (X := X) (M := M) (att := att) w) := by
  rintro ⟨p | ⟨u, x⟩, hz⟩ ⟨q | ⟨v, y⟩, hz'⟩ h
  · exact hz.elim
  · exact hz.elim
  · exact hz'.elim
  · exact h.2

/-! ### The attaching intersection of a chamber of `Z` -/

/-- `J_w` inside `Z` is connected. -/
theorem connectedIn_zJSet {w} (hw : w ≠ 1) :
    ConnectedIn (ZJSet (A := A) (X := X) (M := M) (att := att) w) :=
  connectedIn_of_isConnected
    (isConnected_orderCx_of_orderIso (zJSetOrderIso (X := X) (att := att) w)
      (chamberInter_isConnected hw))

/-- `J_w` inside `Z` is simply connected. -/
theorem simplyConnectedIn_zJSet {w} (hw : w ≠ 1) :
    SimplyConnectedIn (ZJSet (A := A) (X := X) (M := M) (att := att) w) :=
  simplyConnectedIn_of_simplyConnected
    (simplyConnected_orderCx_of_orderIso (zJSetOrderIso (X := X) (att := att) w)
      (chamberInter_simplyConnected hw))

/-- `J_w` inside `Z` is nonempty. -/
theorem exists_zJSet {w} (hw : w ≠ 1) :
    ∃ z : Zpos A X M att, ZJSet w z :=
  ⟨((zJSetOrderIso (X := X) (att := att) w).symm (interTop hw)).1,
    ((zJSetOrderIso (X := X) (att := att) w).symm (interTop hw)).2⟩

/-! ### The initial step: the modified chamber retracts onto its copy of the base -/

/-- **Inside a modified chamber, the copy of the base is injective on path classes.**  This is
the monotone retraction of the mapping cylinder; it involves no extension of the attaching map
over the cone point. -/
theorem injIn_zchamber_base {w : CayGroup A} (hw : M w) :
    InjIn (InZChamber (A := A) (X := X) (M := M) (att := att) w) (InZBaseAt w) := by
  refine injIn_of_monotone_retraction (fun z hz => inZBaseAt_imp_inZChamber hz)
    (fun z => (zChamberRetr hw z).1)
    (fun z z' h => zChamberRetr_monotone hw h) ?_ ?_
  · intro z
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw z
    rw [hx]
    exact rfl
  · rintro ⟨p | ⟨u, x⟩, hz⟩ hb
    · exact hb.elim
    · rfl

/-! ### The filtration by word length -/

theorem inZBaseAt_imp_zUpto {w : CayGroup A} {n : ℕ} (hn : RACG.clen A w ≤ n)
    {z : Zpos A X M att} (h : InZBaseAt w z) : ZUpto n z :=
  ⟨w, hn, inZBaseAt_imp_inZChamber h⟩

/-- **One chamber of the filtration is added.** -/
theorem injIn_zupto_insert {w0 : CayGroup A} (hw0 : M w0) (n : ℕ)
    (hprev : RACG.clen A w0 ≤ n → InjIn (ZUpto (A := A) (X := X) (M := M) (att := att) n)
      (InZBaseAt w0)) :
    ∀ S : Set (CayGroup A), S.Finite → (∀ y ∈ S, RACG.clen A y = n + 1) →
      (RACG.clen A w0 ≤ n ∨ w0 ∈ S) →
      InjIn (fun z : Zpos A X M att => ZUpto n z ∨ ∃ y ∈ S, InZChamber y z) (InZBaseAt w0) := by
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => simp_all
  | @insert x S hxS _ ih =>
      intro hlen hbase
      have hxlen := hlen x (Set.mem_insert _ _)
      have hx1 : x ≠ 1 := fun h => by rw [h, clen_one] at hxlen; omega
      set Prev : Zpos A X M att → Prop := fun z => ZUpto n z ∨ ∃ y ∈ S, InZChamber y z
      have hup z z' (hzz' : z ≤ z') : Prev z → Prev z' :=
        Or.imp (zUpto_up hzz') fun ⟨y, hy, hyz⟩ => ⟨y, hy, inZChamber_of_le hzz' hyz⟩
      have hinter (z : Zpos A X M att) : (Prev z ∧ InZChamber x z) ↔ ZJSet x z :=
        ⟨fun ⟨hp, hzx⟩ => hp.elim (fun ⟨y, hy, hyz⟩ => (mem_shorter_zchamber_iff hzx).1 ⟨y, by omega, hyz⟩)
          (fun ⟨y, hyS, hyz⟩ => (mem_earlier_zchamber_iff hzx).1 ⟨y, fun hxy => hxS (hxy ▸ hyS),
            by rw [hlen y (Set.mem_insert_of_mem _ hyS), hxlen], hyz⟩),
         fun hJ => let hzx := zJSet_imp_inZChamber hJ; let ⟨y, hy, hyz⟩ := (mem_shorter_zchamber_iff hzx).2 hJ
           ⟨Or.inl ⟨y, by omega, hyz⟩, hzx⟩⟩
      obtain ⟨j0, hj0⟩ := exists_zJSet (X := X) (M := M) (att := att) hx1
      have hmain : InjIn (fun z : Zpos A X M att => Prev z ∨ InZChamber x z) (InZBaseAt w0) := by
        by_cases hin : RACG.clen A w0 ≤ n ∨ w0 ∈ S
        · refine injIn_trans (fun z hz => hin.elim (fun h => Or.inl (inZBaseAt_imp_zUpto h hz))
            (fun h => Or.inr ⟨w0, h, inZBaseAt_imp_inZChamber hz⟩))
            (injIn_union_of_unmixed (B := InZChamber x) (J := ZJSet x)
              (fun a b hab ha _ => ha.elim (fun h => Or.inl ⟨h, hup a b hab h⟩) (fun h => Or.inr ⟨h, inZChamber_of_le hab h⟩))
              (fun z => (hinter z).symm) (connectedIn_zJSet hx1) (simplyConnectedIn_zJSet hx1) hj0)
            (ih (fun y hy => hlen y (Set.mem_insert_of_mem _ hy)) hin)
        · have hw0x : w0 = x := by grind [Set.mem_insert_iff]
          subst hw0x
          exact injIn_trans (fun _ => inZBaseAt_imp_inZChamber)
            (injIn_union_of_unmixed (B := Prev) (J := ZJSet w0)
              (fun a b hab ha _ => ha.elim (fun h => Or.inr ⟨h, hup a b hab h⟩) (fun h => Or.inl ⟨h, inZChamber_of_le hab h⟩))
              (fun z => by rw [← hinter z]; exact and_comm) (connectedIn_zJSet hx1) (simplyConnectedIn_zJSet hx1) hj0)
            (injIn_zchamber_base hw0)
      exact injIn_congr_left (fun z => ⟨by grind, by grind⟩) hmain

/-- **A copy of the base is injective on path classes inside every initial union of chambers.** -/
theorem injIn_zupto {w0} (hw0 : M w0) :
    ∀ n : ℕ, RACG.clen A w0 ≤ n →
      InjIn (ZUpto (A := A) (X := X) (M := M) (att := att) n) (InZBaseAt w0) := by
  intro n
  induction n with
  | zero =>
      intro h
      have hw1 := (RACG.clen_eq_zero_iff A).1 (Nat.le_zero.1 h)
      subst hw1
      exact injIn_congr_left (fun z => (zUpto_zero_iff z).symm) (injIn_zchamber_base hw0)
  | succ n ih =>
      intro h
      have hcond : RACG.clen A w0 ≤ n ∨ w0 ∈ {x : CayGroup A | RACG.clen A x = n + 1} := by grind
      have hstep := injIn_zupto_insert hw0 n ih {x : CayGroup A | RACG.clen A x = n + 1}
        (level_finite A (n + 1)) (fun _ hy => hy) hcond
      refine injIn_congr_left (fun z => ?_) hstep
      constructor
      · rintro (⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩)
        · exact ⟨y, by omega, hyz⟩
        · exact ⟨y, le_of_eq hy, hyz⟩
      · rintro ⟨y, hy, hyz⟩
        rcases Nat.lt_or_ge (RACG.clen A y) (n + 1) with h' | h'
        · exact Or.inl ⟨y, by omega, hyz⟩
        · exact Or.inr ⟨y, le_antisymm hy h', hyz⟩

/-- **A copy of the base is injective on path classes inside the whole of `Z`.**  A homotopy is a
finite derivation, so it involves only finitely many cells and therefore lies in some initial
union of chambers. -/
theorem injIn_zpos {w0} (hw0 : M w0) :
    InjIn (fun _ : Zpos A X M att => True) (InZBaseAt w0) := by
  intro v l hv hp hl hnull
  obtain ⟨n, hn⟩ := exists_htpyIn_of_htpy
    (D := fun n => ZUpto (A := A) (X := X) (M := M) (att := att) n)
    (fun m n hmn z hz => by
      obtain ⟨y, hy, hyz⟩ := hz
      exact ⟨y, le_trans hy hmn, hyz⟩)
    (fun z => ⟨zlen z, zUpto_zlen z⟩) (htpyIn_true_iff.mp hnull)
  refine injIn_zupto hw0 (max n (RACG.clen A w0)) (le_max_right _ _) v l hv hp hl ?_
  refine HtpyIn.mono (fun z hz => ?_) hn
  obtain ⟨y, hy, hyz⟩ := hz
  exact ⟨y, le_trans hy (le_max_left _ _), hyz⟩

/-! ### The conclusion for the fundamental group -/


/-- **Composing with a covering.**  If `Z` covers a complex `W`, the copy of the base is still
injective on fundamental groups after pushing down to `W`, because a covering is injective on
fundamental groups.  This is the covering step of the comparison with the article's complex; the
identification of `W` with the presentation complex of the substituted presentation is a
separate statement, and is not proved here. -/
theorem pi1Map_zNew_covering_injective {W : Comb.Complex2}
    (q : Comb.Hom (orderCx (Zpos A X M att)) W) (hq : Comb.IsCovering q)
    (w : {w : CayGroup A // M w}) (x : X) :
    Function.Injective
      ((Comb.pi1Map q (zNew (A := A) (X := X) (M := M) (att := att) w x)).comp
        (Comb.pi1Map (orderCxMap (zNew (A := A) (X := X) (M := M) (att := att) w)
          (zNew_monotone w)) x)) :=
  (Comb.pi1Map_injective_of_isCovering hq _).comp ((fun w x => pi1Map_injective_of_injIn (Bp := InZBaseAt w.1) (injIn_zpos w.2)
        (zNew_monotone w) (fun y => inZBaseAt_zNew w y)
        (zBaseRetr_monotone (A := A) (X := X) (M := M) (att := att) w.1)
        (fun y => zBaseRetr_zNew w y) x) w x)

end Davis

namespace Comb


variable {P : Type u} [Preorder P] {G : Type v} [Group G]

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
  simpa using c.comp (le_refl a) (le_refl a)

/-- The value of the cocycle on an oriented edge of the order complex. -/
def readGerm (g : (orderCx P).E × Bool) : G :=
  if g.2 then c.val g.1.1.1 g.1.1.2 else (c.val g.1.1.1 g.1.1.2)⁻¹

@[simp] theorem readGerm_ordPos {a b} (h : a ≤ b) : c.readGerm (ordPos h) = c.val a b := rfl

@[simp] theorem readGerm_ordNeg {a b} (h : a ≤ b) :
    c.readGerm (ordNeg h) = (c.val a b)⁻¹ := rfl

@[simp] theorem readGerm_revGerm g :
    c.readGerm (revGerm (X := orderCx P) g) = (c.readGerm g)⁻¹ := by
  obtain ⟨e, b⟩ := g
  cases b <;> simp [readGerm, revGerm]

/-- The value of the cocycle on an edge path: the product of the values of its edges. -/
def readPath (l : List ((orderCx P).E × Bool)) : G := (l.map c.readGerm).prod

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
theorem readPath_cancels {l l'}
    (h : Cancels (orderCx P) l l') : c.readPath l = c.readPath l' := by
  rcases h with ⟨p, q, g, hl, hl'⟩ | ⟨p, q, t, hl, hl'⟩
  · simp_all
  · simp_all

/-- Homotopic paths have the same value. -/
theorem readPath_htpy {a b} {l l'}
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
  toFun := Quotient.lift (fun p => c.readPath p.1)
    (fun _ _ h => c.readPath_htpy h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact c.readPath_append p.1 q.1


end OrdCocycle

/-! ### The cone lemma -/

/-- **A loop inside a subposet with a largest element is null-homotopic.**  The subposet need
not be an interval: all that is used is an element of `A` above every element of `A`. -/
theorem htpy_nil_of_pathIn_le_top {A : P → Prop} {d} (hd : A d)
    (hAd : ∀ x, A x → x ≤ d) {v} (hv : A v) {l}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  refine htpy_nil_of_pathIn ?_ hv hp hl
  refine simplyConnected_orderCx (P := {p : P // A p}) ⟨d, hd⟩ id (fun x => le_refl x)
    (fun x => hAd x.1 x.2) ?_
  simp_all

end Comb

namespace Comb


/-! ### Pullback of a cocycle -/

section Comap

variable {P Q : Type u} [Preorder P] [Preorder Q] {G : Type v} [Group G]

/-- A cocycle pulls back along a monotone map. -/
def OrdCocycle.comap (f : P → Q) (hf : Monotone f) (c : OrdCocycle Q G) : OrdCocycle P G where
  val a b := c.val (f a) (f b)
  comp hab hbc := c.comp (hf hab) (hf hbc)


end Comap

/-! ### The poset with adjoined cone points -/

variable {P : Type u} [Preorder P] {T : Type u}

/-- The preorder `P` with a new point above the down-closure of `S t` for every `t : T`. -/
def ConeAdj (_S : T → P → Prop) : Type u := P ⊕ T

namespace ConeAdj

variable {S : T → P → Prop}

/-- The inclusion of the original poset. -/
def inc (p : P) : ConeAdj S := Sum.inl p

/-- The cone point attached to `t`. -/
def apex (t : T) : ConeAdj S := Sum.inr t

/-- The order of `ConeAdj`: the old order on `P`, a new point above everything below some
element of `S t`, and no relation between two distinct new points. -/
protected def le (S : T → P → Prop) : ConeAdj S → ConeAdj S → Prop
  | Sum.inl p, Sum.inl q => p ≤ q
  | Sum.inl p, Sum.inr t => ∃ r, S t r ∧ p ≤ r
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr t, Sum.inr t' => t = t'

instance : Preorder (ConeAdj S) where
  le := ConeAdj.le S
  le_refl p := by
    cases p with
    | inl x => exact le_refl x
    | inr t => rfl
  le_trans p q r hpq hqr := by
    cases p with
    | inl x =>
        cases q with
        | inl y =>
            cases r with
            | inl z => exact le_trans hpq hqr
            | inr t =>
                obtain ⟨w, hw, hyw⟩ := hqr
                exact ⟨w, hw, le_trans hpq hyw⟩
        | inr t =>
            cases r with
            | inl z => exact hqr.elim
            | inr t' =>
                cases hqr
                exact hpq
    | inr t =>
        cases q with
        | inl y => exact hpq.elim
        | inr t' =>
            cases r with
            | inl z => exact hqr.elim
            | inr t'' => exact hpq.trans hqr




theorem inc_monotone : Monotone (inc : P → ConeAdj S) := fun _ _ h => h

/-- The defining relation: an element of `S t` lies under the cone point `t`. -/
theorem inc_le_apex_of_mem {p} {t} (h : S t p) : (inc p : ConeAdj S) ≤ apex t :=
  ⟨p, h, le_refl p⟩

theorem inc_injective : Function.Injective (inc : P → ConeAdj S) := fun _ _ h => Sum.inl_injective h

end ConeAdj

/-! ### Extending a cocycle over the cone points -/

variable {G : Type v} [Group G] {S : T → P → Prop}

/-- The extension of a cocycle over the adjoined cone points, given a trivialisation `h t` of
the cocycle under each cone point. -/
def OrdCocycle.coneAdjVal (c : OrdCocycle P G) (h : T → P → G) :
    ConeAdj S → ConeAdj S → G
  | Sum.inl p, Sum.inl q => c.val p q
  | Sum.inl p, Sum.inr t => h t p
  | Sum.inr _, Sum.inl _ => 1
  | Sum.inr _, Sum.inr _ => 1

/-- **Extension of a cocycle over the cone points.**  The hypothesis is that `h t` trivialises
the cocycle on the elements lying under the cone point `t`. -/
def OrdCocycle.coneAdj (c : OrdCocycle P G) (h : T → P → G)
    (hh : ∀ (t : T) {p q : P}, p ≤ q → (ConeAdj.inc q : ConeAdj S) ≤ ConeAdj.apex t →
      c.val p q * h t q = h t p) :
    OrdCocycle (ConeAdj S) G where
  val := c.coneAdjVal h
  comp := by
    rintro (p | t) (q | t') (r | t'') hpq hqr
    · exact c.comp hpq hqr
    · exact hh t'' hpq hqr
    · exact absurd hqr (fun x => x)
    · cases (hqr : t' = t'')
      show h t' p * 1 = h t' p
      rw [mul_one]
    · exact absurd hpq (fun x => x)
    · exact absurd hpq (fun x => x)
    · exact absurd hqr (fun x => x)
    · show (1 : G) * 1 = 1
      rw [mul_one]



/-! ### The cone lemma in the form used below -/

/-- **A loop all of whose edges lie under a fixed element is null-homotopic.** -/
theorem htpy_nil_of_pathIn_le {Pp : Type u} [Preorder Pp] (d : Pp) {v : Pp} (hv : v ≤ d)
    {l : List ((orderCx Pp).E × Bool)}
    (hp : IsPath (orderCx Pp).src (orderCx Pp).tgt l v v)
    (hl : PathIn (fun x => x ≤ d) l) :
    Htpy (orderCx Pp) v v l [] :=
  htpy_nil_of_pathIn_le_top (A := fun x => x ≤ d) (le_refl d) (fun _ hx => hx) hv hp hl

end Comb

namespace Comb


variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- **The naturality homotopy for a single edge, traversed forwards.** -/
theorem htpy_square_pos {f g : P → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) {a b : P} (h : a ≤ b) :
    Htpy (orderCx Q) (f a) (g b) [ordPos (hf h), ordPos (hfg b)]
      [ordPos (hfg a), ordPos (hg h)] :=
  (htpy_orderCx_tri (hf h) (hfg b)).trans (htpy_orderCx_tri (hfg a) (hg h)).symm

/-- **The naturality homotopy for a single edge, traversed backwards.** -/
theorem htpy_square_neg {f g : P → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) {a b : P} (h : a ≤ b) :
    Htpy (orderCx Q) (f b) (g a) [ordNeg (hf h), ordPos (hfg a)]
      [ordPos (hfg b), ordNeg (hg h)] := by
  -- multiply the forward square by the inverse edges on both sides
  have hpos := htpy_square_pos hf hg hfg h
  -- `[f b, f a]⁻¹ · ([f a, f b] [f b, g b]) · [g a, g b]⁻¹ ≃ [f b, g b] ... `
  have h1 :=
    hpos.congr_append (isPath_ordNeg (hf h)) (isPath_ordNeg (hg h))
  have h2 :=
    (htpy_ordNeg_ordPos (hf h)).congr_append (isPath_nil' (f b))
      (show IsPath (orderCx Q).src (orderCx Q).tgt [ordPos (hfg b), ordNeg (hg h)] (f b) (g a)
        from ⟨rfl, rfl, rfl⟩)
  have h3 :=
    (htpy_ordPos_ordNeg (hg h)).congr_append
      (show IsPath (orderCx Q).src (orderCx Q).tgt [ordNeg (hf h), ordPos (hfg a)] (f b) (g a)
        from ⟨rfl, rfl, rfl⟩) (isPath_nil' (g a))
  simp at h1 h2 h3 ⊢
  exact (h3.symm.trans h1.symm).trans h2

/-- **The naturality homotopy.**  For two monotone maps with `f ≤ g` pointwise, the image of a
path under `f` followed by the edge at its end is homotopic to the edge at its start followed by
the image under `g`. -/
theorem htpy_mapPath_le {f g : P → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) :
    ∀ (p : List ((orderCx P).E × Bool)) {u v : P},
      IsPath (orderCx P).src (orderCx P).tgt p u v →
      Htpy (orderCx Q) (f u) (g v)
        (mapPath (orderCxMap f hf) p ++ [ordPos (hfg v)])
        ([ordPos (hfg u)] ++ mapPath (orderCxMap g hg) p) := by
  intro p
  induction p with
  | nil => simp [Htpy.refl]
  | cons eb p ih =>
      rintro u v ⟨hu, hrest⟩
      obtain ⟨⟨⟨a, b⟩, hab⟩, tag⟩ := eb
      cases tag with
      | true =>
          have hua := hu
          subst hua
          have hrest' := hrest
          have hih := ih hrest'
          -- `[f a, f b] · (image of p under f) · [f v, g v]`
          have h1 :=
            Htpy.append_congr (isPath_ordPos (hf hab))
              (isPath_append_iff.mpr ⟨f v, isPath_mapPath (orderCxMap f hf) hrest',
                isPath_ordPos (hfg v)⟩) (Htpy.refl _) hih
          have h2 :=
            Htpy.append_congr
              (show IsPath (orderCx Q).src (orderCx Q).tgt
                [ordPos (hf hab), ordPos (hfg b)] (f u) (g b) from ⟨rfl, rfl, rfl⟩)
              (isPath_mapPath (orderCxMap g hg) hrest')
              (htpy_square_pos hf hg hfg hab) (Htpy.refl _)
          have hgoal := h1.trans h2
          simpa [mapPath, orderCxMap, ordPos, ordNeg, List.append_assoc] using hgoal
      | false =>
          have hub := hu
          subst hub
          have hrest' := hrest
          have hih := ih hrest'
          have h1 :=
            Htpy.append_congr (isPath_ordNeg (hf hab))
              (isPath_append_iff.mpr ⟨f v, isPath_mapPath (orderCxMap f hf) hrest',
                isPath_ordPos (hfg v)⟩) (Htpy.refl _) hih
          have h2 :=
            Htpy.append_congr
              (show IsPath (orderCx Q).src (orderCx Q).tgt
                [ordNeg (hf hab), ordPos (hfg a)] (f u) (g a) from ⟨rfl, rfl, rfl⟩)
              (isPath_mapPath (orderCxMap g hg) hrest')
              (htpy_square_neg hf hg hfg hab) (Htpy.refl _)
          have hgoal := h1.trans h2
          simpa [mapPath, orderCxMap, ordPos, ordNeg, List.append_assoc] using hgoal

/-- **The conjugation form of the naturality homotopy for a loop.**  The image of a loop under
`g` is homotopic to the image under `f` conjugated by the edge at the basepoint. -/
theorem htpy_loop_mapPath_le {f g : P → Q} hf hg
    (hfg : ∀ x, f x ≤ g x) {u} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p)
      ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p ++ [ordPos (hfg u)]) := by
  have hnat := htpy_mapPath_le hf hg hfg p hp
  have hgp :=
    isPath_mapPath (orderCxMap g hg) hp
  -- prepend `[g u, f u]` to the naturality homotopy and cancel a backtrack
  have h1 :=
    hnat.congr_append (isPath_ordNeg (hfg u)) (isPath_nil' (g u))
  have h2 :=
    (htpy_ordNeg_ordPos (hfg u)).congr_append (isPath_nil' (g u)) hgp
  simp at h1 h2 ⊢
  exact (h2.symm.trans h1.symm)

end Comb

namespace Comb


variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The image of a path under a constant map is null-homotopic: all its edges lie in the
subposet `{c}`, which has a largest element. -/
theorem htpy_nil_mapPath_const (c : Q) {u : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) c c
      (mapPath (orderCxMap (fun _ => c) monotone_const) p) [] := by
  have hpath :=
    isPath_mapPath (orderCxMap (fun _ => c) monotone_const) hp
  refine htpy_nil_of_pathIn_le_top (A := fun x => x = c) (d := c) rfl
    (fun x hx => le_of_eq hx) rfl hpath ?_
  intro e he
  simp only [mapPath, List.mem_map] at he
  obtain ⟨e', -, rfl⟩ := he
  exact ⟨rfl, rfl⟩

/-- **Loops dominated by a cone die.**  If the monotone map `g` lies above the monotone map `f`
and above a constant, then the image under `f` of every loop is null-homotopic. -/
theorem htpy_nil_mapPath_of_const_le {f g : P → Q} hf (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) c (hcg : ∀ x, c ≤ g x) {u}
    {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (f u) (f u) (mapPath (orderCxMap f hf) p) [] := by
  have hfp :=
    isPath_mapPath (orderCxMap f hf) hp
  -- both images are conjugate to the image under `g`
  have h1 := htpy_loop_mapPath_le hf hg hfg hp
  have h2 := htpy_loop_mapPath_le (monotone_const : Monotone (fun _ => c)) hg hcg hp
  -- the image under the constant map is trivial
  have h3 :=
    (htpy_nil_mapPath_const c hp).congr_append (isPath_ordNeg (hcg u)) (isPath_ordPos (hcg u))
  have h4 :=
    htpy_ordNeg_ordPos (hcg u)
  have hgnil : Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p) [] := by
    refine h2.trans (h3.trans ?_)
    simpa using h4
  -- hence the conjugate of the image under `f` is trivial
  have hconj := h1.symm.trans hgnil
  -- peel the conjugation off
  have hstep :=
    hconj.congr_append (isPath_ordPos (hfg u)) (isPath_ordNeg (hfg u))
  have hcancel :=
    htpy_ordPos_ordNeg (hfg u)
  have hleft : Htpy (orderCx Q) (f u) (f u)
      ([ordPos (hfg u)] ++ ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p
        ++ [ordPos (hfg u)]) ++ [ordNeg (hfg u)]) [] := by
    refine hstep.trans ?_
    simpa using hcancel
  -- the left hand side is homotopic to the image itself
  have hid : Htpy (orderCx Q) (f u) (f u) (mapPath (orderCxMap f hf) p)
      ([ordPos (hfg u)] ++ ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p
        ++ [ordPos (hfg u)]) ++ [ordNeg (hfg u)]) := by
    have hA : Htpy (orderCx Q) (f u) (f u)
        ([ordPos (hfg u), ordNeg (hfg u)] ++ (mapPath (orderCxMap f hf) p
          ++ [ordPos (hfg u), ordNeg (hfg u)]))
        ([] ++ (mapPath (orderCxMap f hf) p ++ [ordPos (hfg u), ordNeg (hfg u)])) :=
      hcancel.congr_append (isPath_nil' (f u))
        (isPath_append_iff.mpr ⟨f u, hfp, ⟨rfl, rfl, rfl⟩⟩)
    have hB : Htpy (orderCx Q) (f u) (f u)
        (mapPath (orderCxMap f hf) p ++ [ordPos (hfg u), ordNeg (hfg u)])
        (mapPath (orderCxMap f hf) p ++ []) :=
      Htpy.append_congr hfp
        (show IsPath (orderCx Q).src (orderCx Q).tgt [ordPos (hfg u), ordNeg (hfg u)]
          (f u) (f u) from ⟨rfl, rfl, rfl⟩)
        (Htpy.refl _) hcancel
    have : Htpy (orderCx Q) (f u) (f u)
        ([ordPos (hfg u), ordNeg (hfg u)] ++ (mapPath (orderCxMap f hf) p
          ++ [ordPos (hfg u), ordNeg (hfg u)]))
        (mapPath (orderCxMap f hf) p) := by
      refine hA.trans ?_
      simpa using hB
    simpa [List.append_assoc] using this.symm
  exact hid.trans hleft

/-- **A loop inside a subposet carrying a cone is null-homotopic.**  The subposet `A` need not
have a largest element: it is enough to have a monotone map `g` on `A`, with values in the
ambient poset, which lies above the inclusion and above one fixed element. -/
theorem htpy_nil_of_pathIn_cone {A : P → Prop} g (hg : Monotone g)
    (hfg : ∀ x : {x : P // A x}, (x : P) ≤ g x) d (hdg : ∀ x : {x : P // A x}, d ≤ g x)
    {v} (hv : A v) {l}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  have hlift := isPath_liftPathIn l hl hv hv hp
  have h := htpy_nil_mapPath_of_const_le (f := fun x : {x : P // A x} => (x : P))
    monotone_subtypeVal hg hfg d hdg hlift
  rw [show mapPath (orderCxMap (fun x : {x : P // A x} => (x : P)) monotone_subtypeVal)
      (liftPathIn l hl) = l from mapPath_liftPathIn l hl] at h
  exact h

end Comb

namespace Comb


variable {P Q : Type u} [Preorder P] [Preorder Q]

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
theorem up_inj {a b b'} (hb : a ≤ b) (hb' : a ≤ b') (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.up a (f b) (hf.mono hb)
  grind

/-- Two elements below `a` with the same image agree. -/
theorem down_inj {a b b'} (hb : b ≤ a) (hb' : b' ≤ a) (h : f b = f b') : b = b' := by
  obtain ⟨c, -, huniq⟩ := hf.down a (f b) (hf.mono hb)
  grind

end IsPosetCover

/-- **The criterion.**  A covering of preorders induces a combinatorial covering of the
two-skeletons of the order complexes. -/
theorem isCovering_orderCxMap {f : P → Q} (hf : IsPosetCover f) :
    IsCovering (orderCxMap f hf.mono) := by
  refine ⟨hf.surj, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
    have hb : b = b' := congrArg (fun g => g.1.2) hEq
    subst hb
    have hE := congrArg (fun g => (g.1.1.1.1, g.1.1.1.2)) hEq
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    cases b
    · exact Prod.ext (hf.down_inj (a := a) (he ▸ e.2) (he' ▸ e'.2) (congrArg Prod.fst hE)) (he.trans he'.symm)
    · exact Prod.ext (he.trans he'.symm) (hf.up_inj (a := a) (he ▸ e.2) (he' ▸ e'.2) (congrArg Prod.snd hE))
  · rintro ⟨⟨d, b⟩, hd⟩
    cases b
    · have hfa : f a = d.1.2 := hd.symm
      obtain ⟨c, ⟨hca, hfc⟩, -⟩ := hf.down a d.1.1 (hfa ▸ d.2)
      exact ⟨⟨(⟨(c, a), hca⟩, false), rfl⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfc hfa)) rfl)⟩
    · have hfa : f a = d.1.1 := hd.symm
      obtain ⟨c, ⟨hac, hfc⟩, -⟩ := hf.up a d.1.2 (hfa ▸ d.2)
      exact ⟨⟨(⟨(a, c), hac⟩, true), rfl⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa hfc)) rfl)⟩
  · rintro t t' hEq
    have hbase : t.1.1 = t'.1.1 := congrArg (fun g => g.1.2) hEq
    have hT : ((f t.1.1, f t.1.2.1, f t.1.2.2) : Q × Q × Q) = (f t'.1.1, f t'.1.2.1, f t'.1.2.2) :=
      congrArg (fun g => g.1.1.1) hEq
    exact Subtype.ext (Prod.ext hbase (Prod.ext
      (hf.up_inj t.2.1 (hbase ▸ t'.2.1) (congrArg (fun z => z.2.1) hT))
      (hf.up_inj (t.2.1.trans t.2.2) (hbase ▸ t'.2.1.trans t'.2.2) (congrArg (fun z => z.2.2) hT))))
  · rintro ⟨⟨s, a⟩, hs⟩
    have hfa : f a = s.1.1 := hs.symm
    obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (hfa ▸ s.2.1)
    obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2 (hfb ▸ s.2.2)
    exact ⟨⟨(a, b, c), hab, hbc⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))) rfl)⟩

end Comb

namespace PresModel

open Comb


variable {α J : Type u}

/-! ### Two elementary congruences for edges of an order complex -/

theorem ordPos_congr {P : Type u} [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordPos h = ordPos h' := by simp_all

theorem ordNeg_congr {P : Type u} [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordNeg h = ordNeg h' := by simp_all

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
  | base, edg _ _ => True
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
def TCirc (_w : J → List (α × Bool)) : Type u := J × ℕ × CPos

namespace TCirc

variable (w : J → List (α × Bool))

/-- An element of a circle. -/
def pt (j : J) (k : ℕ) (t : CPos) : TCirc w := (j, k, t)




/-- The cyclic successor of a position of the word of the relator `j`. -/
def csucc (j : J) (k : ℕ) : ℕ := (k + 1) % (w j).length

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
protected def le (x y : TCirc w) : Prop := x = y ∨ TCirc.lt w x y

theorem lt_left_tag {x y} (h : TCirc.lt w x y) :
    x.2.2 = CPos.cor ∨ x.2.2 = CPos.cmid := by
  obtain ⟨-, -, h⟩ := h
  rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
  exacts [Or.inl h, Or.inr h, Or.inr h, Or.inl h]

theorem lt_right_tag {x y} (h : TCirc.lt w x y) :
    y.2.2 = CPos.cedgL ∨ y.2.2 = CPos.cedgR := by
  obtain ⟨-, -, h⟩ := h
  rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  exacts [Or.inl h, Or.inl h, Or.inr h, Or.inr h]

instance : Preorder (TCirc w) where
  le := TCirc.le w
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    rcases hbc with rfl | h2
    · exact Or.inr h1
    exact absurd ((lt_left_tag w h2).elim (fun h => (lt_right_tag w h1).elim
      (fun h' => by rw [h'] at h; exact absurd h (by decide))
      (fun h' => by rw [h'] at h; exact absurd h (by decide)))
      (fun h => (lt_right_tag w h1).elim
      (fun h' => by rw [h'] at h; exact absurd h (by decide))
      (fun h' => by rw [h'] at h; exact absurd h (by decide)))) not_false

/-- The corner of a letter lies under its left half. -/
theorem cor_le_cedgL {j} {k} (hk : k < (w j).length) :
    pt w j k CPos.cor ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The midpoint of a letter lies under its left half. -/
theorem cmid_le_cedgL {j} {k} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- The midpoint of a letter lies under its right half. -/
theorem cmid_le_cedgR {j} {k} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgR :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

/-- The corner in front of the next letter lies under the right half of a letter. -/
theorem cor_csucc_le_cedgR {j} {k} (hk : k < (w j).length) :
    pt w j (csucc w j k) CPos.cor ≤ pt w j k CPos.cedgR :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

end TCirc

/-! ### The attaching map -/

variable (w : J → List (α × Bool))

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

theorem aFun_cmid_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cmid) = Rose.mid p.1 := by
  show (match (w j)[k]? with
    | some p => Rose.mid p.1
    | none => Rose.base) = _
  rw [h]

theorem aFun_cedgL_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgL) = Rose.edg p.1 (!p.2) := by
  show (match (w j)[k]? with
    | some p => Rose.edg p.1 (!p.2)
    | none => Rose.base) = _
  rw [h]

theorem aFun_cedgR_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgR) = Rose.edg p.1 p.2 := by
  show (match (w j)[k]? with
    | some p => Rose.edg p.1 p.2
    | none => Rose.base) = _
  rw [h]

theorem aFun_pt_cmid_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid p.1 := aFun_cmid_of_get w h

theorem aFun_pt_cedgL_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg p.1 (!p.2) := aFun_cedgL_of_get w h

theorem aFun_pt_cedgR_of_get {j} {k} {p} (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg p.1 p.2 := aFun_cedgR_of_get w h

theorem aFun_pt_cor j k : aFun w (TCirc.pt w j k CPos.cor) = Rose.base := rfl

/-- The letter at a valid position, as an element of the word. -/
theorem exists_get_of_lt {j} {k} (hk : k < (w j).length) :
    ∃ p, (w j)[k]? = some p :=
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
  · simp_all [aFun_cor, aFun_cedgL_of_get, Rose.base_le_edg]
  · simp_all [aFun_cmid_of_get, aFun_cedgL_of_get, Rose.mid_le_edg]
  · simp_all [aFun_cmid_of_get, aFun_cedgR_of_get, Rose.mid_le_edg]
  · simp_all [aFun_cor, aFun_cedgR_of_get, Rose.base_le_edg]

/-- The attaching map as a monotone map. -/
def aHom : TCirc w →o Rose α := ⟨aFun w, aFun_monotone w⟩

/-! ### The model -/

/-- The mapping cylinder of the attaching map: the rose with the attaching circles sitting under
their images. -/
abbrev CylBase : Type u := CylP (aHom w)

/-- The circle of the relator `j`, as a subset of the cylinder. -/
def circSet (j : J) (x : CylBase w) : Prop :=
  ∃ k t, k < (w j).length ∧ x = cylOuter (aHom w) (TCirc.pt w j k t)

/-- **The poset model of the presentation complex**: the mapping cylinder of the attaching
circles with a cone point added over each circle. -/
def PresPos : Type u := ConeAdj (circSet w)

instance : Preorder (PresPos w) := inferInstanceAs (Preorder (ConeAdj (circSet w)))

/-- The rose inside the model. -/
def iRose (x : Rose α) : PresPos w := ConeAdj.inc (cylIn (aHom w) x)

/-- The attaching circles inside the model. -/
def iCirc (x : TCirc w) : PresPos w := ConeAdj.inc (cylOuter (aHom w) x)

/-- The two-cell of the relator `j`. -/
def apexOf (j : J) : PresPos w := ConeAdj.apex j

theorem iRose_monotone : Monotone (iRose w) := fun _ _ h => h

theorem iCirc_monotone : Monotone (iCirc w) := fun _ _ h => h

theorem iRose_aFun_monotone : Monotone (fun x => iRose w (aFun w x)) :=
  (iRose_monotone w).comp (aFun_monotone w)

/-- The defining relation of the cylinder: a point of a circle lies under its image. -/
theorem iCirc_le_iRose_aFun x : iCirc w x ≤ iRose w (aFun w x) :=
  le_refl (aFun w x)

/-- A point of the circle of `j` lies under the two-cell of `j`. -/
theorem iCirc_le_apexOf {j} {k} t (hk : k < (w j).length) :
    iCirc w (TCirc.pt w j k t) ≤ apexOf w j :=
  ConeAdj.inc_le_apex_of_mem ⟨k, t, hk, rfl⟩

/-- The base point of the model. -/
def ptBase : PresPos w := iRose w Rose.base

/-! ### The loops of the generators -/

/-- The loop of the generator `i`: the four-edge circuit of its subdivided loop. -/
def genLoop (i : α) : List ((orderCx (PresPos w)).E × Bool) :=
  [ordPos ((iRose_monotone w) (Rose.base_le_edg i false)),
   ordNeg ((iRose_monotone w) (Rose.mid_le_edg i false)),
   ordPos ((iRose_monotone w) (Rose.mid_le_edg i true)),
   ordNeg ((iRose_monotone w) (Rose.base_le_edg i true))]

theorem isPath_genLoop i :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (genLoop w i)
      (ptBase w) (ptBase w) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of a generator traversed backwards. -/
def genLoopRev (i : α) : List ((orderCx (PresPos w)).E × Bool) :=
  [ordPos ((iRose_monotone w) (Rose.base_le_edg i true)),
   ordNeg ((iRose_monotone w) (Rose.mid_le_edg i true)),
   ordPos ((iRose_monotone w) (Rose.mid_le_edg i false)),
   ordNeg ((iRose_monotone w) (Rose.base_le_edg i false))]


/-- The loop of a letter: the loop of its generator, reversed for a negative letter. -/
def letterLoop (p : α × Bool) : List ((orderCx (PresPos w)).E × Bool) :=
  if p.2 then genLoop w p.1 else genLoopRev w p.1

/-- The loop read off a word. -/
def wordLoop (l : List (α × Bool)) : List ((orderCx (PresPos w)).E × Bool) :=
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
  | false => exact (fun i => ⟨rfl, rfl, rfl, rfl, rfl⟩) i

theorem isPath_wordLoop l :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (wordLoop w l)
      (ptBase w) (ptBase w) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      have hsplit : wordLoop w (p :: l) = letterLoop w p ++ wordLoop w l := rfl
      rw [hsplit]
      exact isPath_append_iff.mpr ⟨ptBase w, isPath_letterLoop w p, ih⟩

/-! ### The loops of the attaching circles -/

/-- The four edges of the circle of `j` at the position `k`, as a path of the order complex of
the circles. -/
def segAt (j : J) (k : ℕ) : List ((orderCx (TCirc w)).E × Bool) :=
  if hk : k < (w j).length then
    [ordPos (TCirc.cor_le_cedgL w hk), ordNeg (TCirc.cmid_le_cedgL w hk),
     ordPos (TCirc.cmid_le_cedgR w hk), ordNeg (TCirc.cor_csucc_le_cedgR w hk)]
  else []

/-- The path along the circle of `j` through its first `m` letters. -/
def circPath (j : J) : ℕ → List ((orderCx (TCirc w)).E × Bool)
  | 0 => []
  | m + 1 => circPath j m ++ segAt w j m

/-- The attaching loop of the relator `j`. -/
def circLoop (j : J) : List ((orderCx (TCirc w)).E × Bool) := circPath w j (w j).length

end PresModel

namespace RACG


variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! ### The parity of a word -/

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- The indicator vector of a generator. -/
def eVec (s : V) : V → ZMod 2 := fun v => if v = s then 1 else 0

/-- The parity vector of a word: the number of occurrences of each letter, modulo two. -/
def parList (l : List V) : V → ZMod 2 := fun v => (l.count v : ZMod 2)

@[simp] theorem parList_nil : parList ([] : List V) = fun _ => 0 := rfl

@[simp] theorem parList_cons (s : V) (l : List V) :
    parList (s :: l) = eVec s + parList l := by
  funext v
  by_cases h : v = s
  · subst h
    simp [parList, eVec, add_comm]
  · simp_all [parList, eVec, Ne.symm]

theorem parList_append (l m : List V) : parList (l ++ m) = parList l + parList m := by
  funext v
  simp [parList, List.count_append, Pi.add_apply, Nat.cast_add]

/-- A commutation of adjacent letters permutes the word. -/
theorem Swap.perm {Cm : V → V → Prop} {l m} (h : Swap Cm l m) : l.Perm m := by
  induction h with
  | head _ q => tauto
  | cons x _ ih => exact ih.cons x

theorem parList_ceq {l m} (h : CEq A.rel l m) : parList l = parList m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      refine ih.trans ?_
      funext v
      exact congrArg (Nat.cast) (Swap.perm hstep |>.count_eq v)

/-- The parity vector of a reduced trace. -/
def parTr : Tr A → V → ZMod 2 :=
  Quotient.lift (fun l => parList l.1)
    (fun _ _ h => parList_ceq A h)


/-- An elementary move changes the parity vector by the corresponding generator. -/
theorem parTr_act (s : V) (t : Tr A) : parTr A (act A s t) = eVec s + parTr A t := by
  induction t using Quotient.inductionOn with
  | _ l =>
      by_cases hc : canStart A.rel s l.1
      · have hpop := actRep_of_canStart A hc
        have hceq :=
          ceq_popStart A.rel_symm hc
        have h1 : parList l.1 = eVec s + parList (popStart s l.1) := by
          rw [parList_ceq A hceq, parList_cons]
        have h2 : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (popStart s l.1) := by
          show parList (actRep A s l).1 = _
          rw [hpop]
        rw [h2]
        show parList (popStart s l.1) = eVec s + parList l.1
        rw [h1]
        funext v
        simp [Pi.add_apply]
        have h0 : eVec s v + eVec s v = 0 := zmod2_add_self _
        linear_combination (norm := ring_nf) -h0
      · have hact := actRep_of_not_canStart A hc
        have h2 : parTr A (act A s (Quotient.mk (redSetoid A) l)) = parList (s :: l.1) := by
          show parList (actRep A s l).1 = _
          rw [hact]
        rw [h2, parList_cons]
        rfl

/-! ### The parity homomorphism of the group -/

/-- The parity homomorphism `W_L → (ℤ/2)^{L⁰}`: the abelianisation of the right-angled Coxeter
group, read on reduced traces. -/
def phi (x : CayGroup A) : V → ZMod 2 :=
  parTr A ((x : Equiv.Perm (Tr A)) (oneTr A))

theorem cword_append l m : cword A (l ++ m) = cword A l * cword A m :=
  Subtype.ext (by simpa using wordPerm_append A l m)

theorem phi_cword (l : List V) : phi A (cword A l) = parList l := by
  induction l with
  | nil =>
      rfl
  | cons s t ih =>
      have hval : ((cword A (s :: t) : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)
          = act A s (((cword A t : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)) := by
        rw [cword_cons]
        show (actPerm A s) _ = _
        rw [actPerm_apply]
      show parTr A _ = _
      rw [hval, parTr_act, parList_cons]
      exact congrArg (fun z => eVec s + z) ih

theorem phi_mul (x y : CayGroup A) : phi A (x * y) = phi A x + phi A y := by
  obtain ⟨l, _, rfl⟩ := exists_cword A x
  obtain ⟨m, _, rfl⟩ := exists_cword A y
  rw [← cword_append, phi_cword, phi_cword, phi_cword, parList_append]

/-! ### The one-skeleton of `C(L)` and the covering property -/

/-! ### The deck transformations -/

@[simp] theorem phi_one : phi A (1 : CayGroup A) = 0 := rfl

theorem phi_inv (x : CayGroup A) : phi A x⁻¹ = phi A x := by
  have h : phi A x + phi A x⁻¹ = 0 := by
    rw [← phi_mul, mul_inv_cancel, phi_one]
  funext v
  have hv : phi A x v + phi A x⁻¹ v = 0 := congrFun h v
  grind

end RACG

section
open RACG Comb
namespace RACG

variable {V : Type u} [DecidableEq V] [Fintype V] (A : CommRel V)

/-- **The parity map is onto the vertices of `C(L)`.** -/
theorem phi_surjective : Function.Surjective (phi A) := by
  intro t
  refine ⟨cword A ((Finset.univ.filter (fun s => t s = 1)).toList), ?_⟩
  rw [phi_cword]
  funext v
  have hcount : ((Finset.univ.filter (fun s => t s = 1)).toList).count v =
      if t v = 1 then 1 else 0 := by
    by_cases h : t v = 1
    · simp_all [List.count_eq_one_of_mem, Finset.nodup_toList]
    · simp_all [List.count_eq_zero_of_not_mem]
  rw [parList, hcount]
  by_cases h : t v = 1
  · simp [h]
  · have : t v = 0 := by
      revert h
      generalize t v = a
      revert a
      decide
    simp [this]

end RACG

namespace Davis

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The order complex of the poset of spherical cosets is the universal Davis complex -/

/-! ### The deck action of `W` on the poset of spherical cosets -/





/-! ### The action is free on the chambers -/

end Davis
end

namespace RACG


variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- An element of the special subgroup `W_T` has trivial parity outside `T`. -/
theorem phi_eq_zero_of_mem_specialSub {T} {u} (hu : u ∈ specialSub A T)
    {v} (hv : v ∉ T) : phi A u v = 0 := by
  obtain ⟨l, hl, rfl⟩ := exists_cword_of_mem_specialSub A hu
  rw [phi_cword]
  have := List.count_eq_zero_of_not_mem (fun hmem => hv (hl v hmem))
  simp [parList, this]

/-- An element of `W_T` with trivial parity is trivial. -/
theorem eq_one_of_mem_specialSub_of_phi_eq_zero {T} (hT : Commuting A T)
    {u} (hu : u ∈ specialSub A T) (hphi : phi A u = 0) : u = 1 := by
  obtain ⟨l, hl, hnd, rfl⟩ := exists_nodup_cword A hT hu
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons a t =>
        exfalso
        have hcount : (a :: t).count a = 1 := List.count_eq_one_of_mem hnd (by simp)
        have h0 : phi A (cword A (a :: t)) a = 0 := congrFun hphi a
        rw [phi_cword] at h0
        simp only [parList, hcount, Nat.cast_one] at h0
        exact absurd h0 (by decide)
  rw [hnil, cword_nil]

/-- **`phi` is injective on the special subgroup of a simplex.** -/
theorem phi_injOn_specialSub {T : Set V} (hT : Commuting A T) {u u' : CayGroup A}
    (hu : u ∈ specialSub A T) (hu' : u' ∈ specialSub A T) (h : phi A u = phi A u') : u = u' := by
  have hmem := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hu'
  have hzero : phi A (u⁻¹ * u') = 0 := by
    rw [phi_mul, phi_inv, h]
    funext v
    exact zmod2_add_self _
  have := eq_one_of_mem_specialSub_of_phi_eq_zero A hT hmem hzero
  have h2 : u * (u⁻¹ * u') = u * 1 := by rw [this]
  simpa using h2.symm

/-- **`phi` maps `W_T` onto the sign vectors supported in `T`.** -/
theorem exists_mem_specialSub_phi_eq (T : Finset V) (t : V → ZMod 2)
    (ht : ∀ v, v ∉ T → t v = 0) :
    ∃ u, u ∈ specialSub A (T : Set V) ∧ phi A u = t := by
  set l := (T.filter (fun v => t v = 1)).toList with hldef
  have hlmem : ∀ a ∈ l, a ∈ (T : Set V) := by simp_all
  refine ⟨cword A l, cword_mem_specialSub A hlmem, ?_⟩
  rw [phi_cword]
  funext v
  have hcount : l.count v = if v ∈ T ∧ t v = 1 then 1 else 0 := by
    by_cases h : v ∈ T ∧ t v = 1
    · simp_all [Finset.mem_toList, Finset.mem_filter, List.count_eq_one_of_mem, Finset.nodup_toList]
    · simp_all [if_neg, Finset.mem_toList, Finset.mem_filter, List.count_eq_zero_of_not_mem]
  rw [parList, hcount]
  by_cases h : v ∈ T ∧ t v = 1
  · simp_all
  · have h0 : t v = 0 := by
      by_cases hv : v ∈ T
      · by_contra hne
        refine h ⟨hv, ?_⟩
        revert hne
        generalize t v = a
        revert a
        decide
      · exact ht v hv
    rw [if_neg h, h0, Nat.cast_zero]

end RACG

end FiniteChains

