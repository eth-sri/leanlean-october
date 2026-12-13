module

public import RequestProject.Combinatorial
public import RequestProject.Coxeter
public import RequestProject.Nerve

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable (P : Type u) [Preorder P]

/-! ### Simple connectivity of the attaching subcomplex, by paths and triangular relations -/
/-! ### The order complex of a preorder -/

/-- Oriented edges of the order complex: comparable ordered pairs. -/
def OrdEdge := {p : P × P // p.1 ≤ p.2}

/-- Two-cells of the order complex: chains `a ≤ b ≤ c`. -/
def OrdTri := {t : P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}

/-- The two-skeleton of the order complex of a preorder: vertices are elements, edges are
comparable pairs, and every chain `a ≤ b ≤ c` carries a triangle attached along
`[a,b][b,c][a,c]⁻¹`. -/
def orderCx : Complex2 where
  V := P
  E := OrdEdge P
  F := OrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t :=
    [(⟨(t.1.1, t.1.2.1), t.2.1⟩, true),
     (⟨(t.1.2.1, t.1.2.2), t.2.2⟩, true),
     (⟨(t.1.1, t.1.2.2), le_trans t.2.1 t.2.2⟩, false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

variable {P}

/-- The edge `a → b` attached to `a ≤ b`. -/
def ordPos {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := (⟨(a, b), h⟩, true)

/-- The edge `a ≤ b` traversed backwards, from `b` to `a`. -/
def ordNeg {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := (⟨(a, b), h⟩, false)

theorem isPath_ordPos {a b : P} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordPos h] a b := ⟨rfl, rfl⟩

theorem isPath_ordNeg {a b : P} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordNeg h] b a := ⟨rfl, rfl⟩

theorem isPath_nil' a :
    IsPath (orderCx P).src (orderCx P).tgt [] a a := rfl

/-- Backtrack cancellation for an edge traversed forwards and then backwards. -/
theorem htpy_ordPos_ordNeg {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) a a [ordPos h, ordNeg h] [] := by
  have := htpy_append_revPath (isPath_single (ordPos h))
  assumption

/-- Backtrack cancellation for an edge traversed backwards and then forwards. -/
theorem htpy_ordNeg_ordPos {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) b b [ordNeg h, ordPos h] [] := by
  have := htpy_append_revPath (isPath_single (ordNeg h))
  assumption

/-- **The triangular relation**: `[a,b][b,c] ≃ [a,c]` for a chain `a ≤ b ≤ c`. -/
theorem htpy_orderCx_tri {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    Htpy (orderCx P) a c [ordPos hab, ordPos hbc] [ordPos (hab.trans hbc)] := by
  have hac := hab.trans hbc
  have hp : IsPath (orderCx P).src (orderCx P).tgt [ordPos hab, ordPos hbc] a c :=
    ⟨rfl, rfl, rfl⟩
  have hq : IsPath (orderCx P).src (orderCx P).tgt ([] : List ((orderCx P).E × Bool)) c c := rfl
  have h1 :=
    Htpy.append_congr hp hq (Htpy.refl _) (htpy_ordNeg_ordPos hac).symm
  have hfull : IsPath (orderCx P).src (orderCx P).tgt
      [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac] a c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : Htpy (orderCx P) a c [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac]
      [ordPos hac] := by
    refine Htpy.of_step ⟨hfull, isPath_ordPos hac, Or.inr ?_⟩
    exact ⟨[], [ordPos hac], ⟨(a, b, c), hab, hbc⟩, rfl, rfl⟩
  exact h1.trans h2

end

section
variable {P : Type u} [Preorder P]

/-! ### The explicit contraction of edge paths -/

/-- The path `p_σ = [σ,ρσ]⁻¹[ρσ,d]` of the text: from `σ` down to `ρσ` and up to `d`. -/
def ordPth d (rho : P → P) (hle : ∀ x, rho x ≤ x) (htop : ∀ x, rho x ≤ d) x := [ordNeg (hle x), ordPos (htop x)]

theorem isPath_ordPth d rho hle htop
    x :
    IsPath (orderCx P).src (orderCx P).tgt (ordPth d rho hle htop x) x d := ⟨rfl, rfl, rfl⟩

/-- **The key identity** `[σ,τ] p_τ ≃ p_σ` for `σ ≤ τ`, obtained from the three triangular
relations for the chains `ρσ ≤ σ ≤ τ`, `ρσ ≤ ρτ ≤ τ` and `ρσ ≤ ρτ ≤ d`. -/
theorem htpy_ordPos_ordPth d rho hle
    htop (hmono : ∀ {x y : P}, x ≤ y → rho x ≤ rho y) {a b : P}
    (hab : a ≤ b) :
    Htpy (orderCx P) a d (ordPos hab :: ordPth d rho hle htop b) (ordPth d rho hle htop a) := by
  have hrs := hmono hab
  have hrb := hrs.trans (hle b)
  have pa2 : IsPath (orderCx P).src (orderCx P).tgt [ordNeg (hle a), ordPos hrs] a (rho b) :=
    ⟨rfl, rfl, rfl⟩
  have pb2 : IsPath (orderCx P).src (orderCx P).tgt
      [ordNeg (hle b), ordPos (htop b)] b d := ⟨rfl, rfl, rfl⟩
  have p3 : IsPath (orderCx P).src (orderCx P).tgt
      [ordPos hab, ordNeg (hle b), ordPos (htop b)] a d := ⟨rfl, rfl, rfl, rfl⟩
  -- Step 1: expand `[ρa,d]` as `[ρa,ρb][ρb,d]`.
  have s1 :=
    Htpy.append_congr (isPath_ordNeg (hle a)) (isPath_ordPos (htop a)) (Htpy.refl _)
      (htpy_orderCx_tri hrs (htop b)).symm
  -- Step 2: insert the backtrack `[ρb,b][ρb,b]⁻¹`.
  have s2 :=
    (htpy_ordPos_ordNeg (hle b)).symm.congr_append pa2
      (isPath_ordPos (htop b))
  -- Step 3: contract `[ρa,ρb][ρb,b]` to `[ρa,b]`.
  have s3 :=
    (htpy_orderCx_tri hrs (hle b)).congr_append (isPath_ordNeg (hle a)) pb2
  -- Step 4: expand `[ρa,b]` as `[ρa,a][a,b]`.
  have s4 :=
    (htpy_orderCx_tri (hle a) hab).symm.congr_append
      (isPath_ordNeg (hle a)) pb2
  -- Step 5: cancel the backtrack `[ρa,a]⁻¹[ρa,a]`.
  have s5 :=
    (htpy_ordNeg_ordPos (hle a)).congr_append (isPath_nil' a) p3
  have chain := (((s1.trans s2).trans s3).trans s4).trans s5
  exact chain.symm

/-- The reversed form of the key identity: `[σ,τ]⁻¹ p_σ ≃ p_τ`. -/
theorem htpy_ordNeg_ordPth (d : P) rho hle
    htop (hmono : ∀ {x y : P}, x ≤ y → rho x ≤ rho y) {a b : P}
    (hab : a ≤ b) :
    Htpy (orderCx P) b d (ordNeg hab :: ordPth d rho hle htop a) (ordPth d rho hle htop b) := by
  have h1 :=
    Htpy.append_congr (isPath_ordNeg hab) (isPath_ordPth d rho hle htop a) (Htpy.refl _)
      (htpy_ordPos_ordPth d rho hle htop hmono hab).symm
  have h2 :=
    (htpy_ordNeg_ordPos hab).congr_append (isPath_nil' b)
      (isPath_ordPth d rho hle htop b)
  exact h1.trans h2

/-- **Every edge path is the standard one**: for a path `p` from `σ` to `τ` one has
`p · p_τ ≃ p_σ`; in particular every path `σ → τ` is homotopic to `p_σ p_τ⁻¹`. -/
theorem htpy_path_ordPth (d : P) rho hle
    htop (hmono : ∀ {x y : P}, x ≤ y → rho x ≤ rho y) :
    ∀ p {x y : P},
      IsPath (orderCx P).src (orderCx P).tgt p x y →
      Htpy (orderCx P) x d (p ++ ordPth d rho hle htop y) (ordPth d rho hle htop x) := by
  intro p
  induction p with
  | nil =>
      intro x y hp
      cases hp
      exact Htpy.refl _
  | cons eb p ih =>
      rintro x y ⟨hx, hrest⟩
      obtain ⟨⟨⟨a, b⟩, hab⟩, tag⟩ := eb
      cases tag with
      | false =>
          have hxb := hx
          have hrest' := hrest
          have hih := ih hrest'
          have h1 :=
            Htpy.append_congr (isPath_ordNeg hab)
              (isPath_append_iff.mpr ⟨y, hrest', isPath_ordPth d rho hle htop y⟩)
              (Htpy.refl _) hih
          have h2 := htpy_ordNeg_ordPth d rho hle htop hmono hab
          have hgoal := h1.trans h2
          rw [hxb]
          exact hgoal
      | true =>
          have hxa := hx
          have hrest' := hrest
          have hih := ih hrest'
          have h1 :=
            Htpy.append_congr (isPath_ordPos hab)
              (isPath_append_iff.mpr ⟨y, hrest', isPath_ordPth d rho hle htop y⟩)
              (Htpy.refl _) hih
          have h2 := htpy_ordPos_ordPth d rho hle htop hmono hab
          have hgoal := h1.trans h2
          rw [hxa]
          exact hgoal

/-- **Simple connectivity of the order complex** of a preorder carrying an order map
`ρ ≤ id` with `ρ ≤ c_d`.  This is proved with edges and triangular relations alone; it is not
inferred from acyclicity of the chain complex. -/
theorem simplyConnected_orderCx d (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) (hmono : ∀ {x y : P}, x ≤ y → rho x ≤ rho y) :
    SimplyConnected (orderCx P) := by
  intro a p hp
  have hq :=
    isPath_ordPth d rho hle htop a
  set q := ordPth d rho hle htop a with hqdef
  have h := htpy_path_ordPth d rho hle htop hmono p hp
  have h3 := htpy_append_revPath hq
  have h1 :=
    Htpy.append_congr hp (isPath_append_iff.mpr ⟨d, hq, isPath_revPath hq⟩) (Htpy.refl _) h3
  have h2 :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨a, hp, hq⟩) (isPath_revPath hq) h (Htpy.refl _)
  have h1' : Htpy (orderCx P) a a p ((p ++ q) ++ revPath q) := by
    simpa using h1.symm
  exact (h1'.trans h2).trans h3

/-- The order complex of a preorder with such a contraction is connected. -/
theorem isConnected_orderCx d (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) : IsConnected (orderCx P) := fun a b => ⟨ordPth d rho hle htop a ++ revPath (ordPth d rho hle htop b),
    isPath_append_iff.mpr ⟨d, isPath_ordPth d rho hle htop a,
      isPath_revPath (isPath_ordPth d rho hle htop b)⟩⟩

end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-! ### Gluing two subposets along a connected intersection -/
/-! ### Functoriality of the order complex -/

/-- A monotone map induces a cellular map of order complexes. -/
def orderCxMap (f : P → Q) (hf : Monotone f) : Hom (orderCx P) (orderCx Q) where
  onV := f
  onE e := ⟨(f e.1.1, f e.1.2), hf e.2⟩
  onF t := ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

@[simp] theorem orderCxMap_onV (f : P → Q) hf p :
    (orderCxMap f hf).onV p = f p := rfl

end

variable {P : Type u} [Preorder P]

/-! ### Paths inside a subposet -/

/-- Every edge of the path `l` has both endpoints in `A`. -/
def PathIn (A : P → Prop) (l : List ((orderCx P).E × Bool)) :=
  ∀ e ∈ l, A e.1.1.1 ∧ A e.1.1.2

theorem pathIn_nil A : PathIn A ([] : List ((orderCx P).E × Bool)) := by
  intro e he <;> simp_all

theorem pathIn_cons {A : P → Prop} {e : (orderCx P).E × Bool}
    {l : List ((orderCx P).E × Bool)} (he : A e.1.1.1 ∧ A e.1.1.2) (hl : PathIn A l) :
    PathIn A (e :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · exact he
  · exact hl x h

theorem pathIn_of_cons {A : P → Prop} {e : (orderCx P).E × Bool}
    {l : List ((orderCx P).E × Bool)} (h : PathIn A (e :: l)) :
    (A e.1.1.1 ∧ A e.1.1.2) ∧ PathIn A l :=
  ⟨h e (by simp), fun x hx => h x (by simp [hx])⟩

theorem pathIn_append {A : P → Prop} {l l' : List ((orderCx P).E × Bool)}
    (h : PathIn A l) (h' : PathIn A l') : PathIn A (l ++ l') := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem pathIn_of_append_left {A : P → Prop} {l l' : List ((orderCx P).E × Bool)}
    (h : PathIn A (l ++ l')) : PathIn A l := fun x hx => h x (by simp [hx])

theorem pathIn_of_append_right {A : P → Prop} {l l' : List ((orderCx P).E × Bool)}
    (h : PathIn A (l ++ l')) : PathIn A l' := fun x hx => h x (by simp [hx])

theorem pathIn_revPath {A : P → Prop} {l : List ((orderCx P).E × Bool)} (h : PathIn A l) :
    PathIn A (revPath l) := by
  intro x hx
  simp only [revPath, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

theorem pathIn_mono {A B : P → Prop} (hAB : ∀ p, A p → B p)
    {l : List ((orderCx P).E × Bool)} (h : PathIn A l) : PathIn B l :=
  fun x hx => ⟨hAB _ (h x hx).1, hAB _ (h x hx).2⟩

section
variable {A : P → Prop}

/-! ### Lifting a path to a subposet -/

/-- The inclusion of a subposet. -/
theorem monotone_subtypeVal : Monotone fun p : {p : P // A p} => p :=
  fun _ _ h => h

/-- The cellular map induced by the inclusion of a subposet. -/
def subposetHom (A : P → Prop) :=
  orderCxMap (fun p : {p : P // A p} => (p : P)) monotone_subtypeVal

/-- The lift of one oriented edge with endpoints in `A`. -/
def liftGermIn (e : (orderCx P).E × Bool) (h : A e.1.1.1 ∧ A e.1.1.2) :=
  ((⟨(⟨e.1.1.1, h.1⟩, ⟨e.1.1.2, h.2⟩), e.1.2⟩ : OrdEdge {p : P // A p}), e.2)

/-- The lift of a path all of whose edges have endpoints in `A`. -/
def liftPathIn : (l : List ((orderCx P).E × Bool)) → PathIn A l →
    List ((orderCx {p : P // A p}).E × Bool)
  | [], _ => []
  | e :: t, h => liftGermIn e (pathIn_of_cons h).1 :: liftPathIn t (pathIn_of_cons h).2

theorem mapPath_liftPathIn : ∀ l h,
    mapPath (subposetHom A) (liftPathIn l h) = l
  | [], _ => rfl
  | e :: t, h => by
      simp only [liftPathIn, mapPath, List.map_cons]
      rw [show (List.map (fun eb => ((subposetHom A).onE eb.1, eb.2)) (liftPathIn t
        (pathIn_of_cons h).2)) = t from mapPath_liftPathIn t (pathIn_of_cons h).2]
      rfl

theorem isPath_liftPathIn : ∀ l h {u v : P}
    hu hv, IsPath (orderCx P).src (orderCx P).tgt l u v →
    IsPath (orderCx {p : P // A p}).src (orderCx {p : P // A p}).tgt (liftPathIn l h)
      ⟨u, hu⟩ ⟨v, hv⟩
  | [], _, u, v, hu, hv, hp => by
      have := hp
      subst this
      rfl
  | e :: t, h, u, v, hu, hv, hp => by
      obtain ⟨hstart, hrest⟩ := hp
      obtain ⟨e, tag⟩ := e
      cases tag with
      | false =>
          refine ⟨Subtype.ext hstart, ?_⟩
          exact isPath_liftPathIn t (pathIn_of_cons h).2 (pathIn_of_cons h).1.1 hv hrest
      | true =>
          refine ⟨Subtype.ext hstart, ?_⟩
          exact isPath_liftPathIn t (pathIn_of_cons h).2 (pathIn_of_cons h).1.2 hv hrest

/-- **A loop inside a simply connected subposet is null-homotopic in the ambient complex.** -/
theorem htpy_nil_of_pathIn (hA : SimplyConnected (orderCx {p : P // A p}))
    {v : P} (hv : A v) {l : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  have hlift := isPath_liftPathIn l hl hv hv hp
  have hnull := hA ⟨v, hv⟩ (liftPathIn l hl) hlift
  have := mapPath_htpy (subposetHom A) hnull
  rw [mapPath_liftPathIn] at this
  assumption

end

/-! ### The gluing lemma -/

/-- Every loop of the ambient order complex all of whose edges lie in `A` is null-homotopic in
the ambient complex. -/
def NullIn A :=
  ∀ v l, A v →
    IsPath (orderCx P).src (orderCx P).tgt l v v → PathIn A l → Htpy (orderCx P) v v l []

/-- Any two elements of `A` are joined by a path all of whose edges lie in `A`. -/
def ConnectedIn A :=
  ∀ u v : P, A u → A v → ∃ l, IsPath (orderCx P).src (orderCx P).tgt l u v ∧ PathIn A l

/-- A simply connected subposet gives `NullIn`. -/
theorem nullIn_of_simplyConnected {A : P → Prop}
    (hA : SimplyConnected (orderCx {p : P // A p})) : NullIn A :=
  fun _ _ hv hp hl => htpy_nil_of_pathIn hA hv hp hl

/-- The image of a path of the subposet complex lies in the subposet. -/
theorem pathIn_mapPath (A : P → Prop) l :
    PathIn A (mapPath (subposetHom A) l) := by
  intro e he
  simp only [mapPath, List.mem_map] at he
  obtain ⟨x, _, rfl⟩ := he
  exact ⟨x.1.1.1.2, x.1.1.2.2⟩

/-- A connected subposet gives `ConnectedIn`. -/
theorem connectedIn_of_isConnected {A : P → Prop} (h : IsConnected (orderCx {p : P // A p})) :
    ConnectedIn A := by
  intro u v hu hv
  obtain ⟨l, hl⟩ := h ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨mapPath (subposetHom A) l, isPath_mapPath (subposetHom A) hl, pathIn_mapPath A l⟩

theorem pathIn_congr {A A' : P → Prop} (h : ∀ p, A p ↔ A' p)
    {l : List ((orderCx P).E × Bool)} (hl : PathIn A l) : PathIn A' l :=
  pathIn_mono (fun p hp => (h p).1 hp) hl

theorem connectedIn_congr {A A' : P → Prop} (h : ∀ p, A p ↔ A' p) (hA : ConnectedIn A) :
    ConnectedIn A' := by
  intro u v hu hv
  obtain ⟨l, hl, hlin⟩ := hA u v ((h u).2 hu) ((h v).2 hv)
  exact ⟨l, hl, pathIn_congr h hlin⟩

/-- **Cutting a path at its first return to the intersection.**  A path that starts on the `S`
side runs inside `S` until it first meets `S ∩ S'`. -/
theorem split_side {S S' U : P → Prop}
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (S a ∧ S b) ∨ (S' a ∧ S' b)) :
    ∀ t w v,
      IsPath (orderCx P).src (orderCx P).tgt t w v → PathIn U t → (S v ∧ S' v) → S w →
      ∃ (t₁ t₂ : List ((orderCx P).E × Bool)) (z : P), t = t₁ ++ t₂ ∧
        IsPath (orderCx P).src (orderCx P).tgt t₁ w z ∧
        IsPath (orderCx P).src (orderCx P).tgt t₂ z v ∧ (S z ∧ S' z) ∧ PathIn S t₁ := by
  intro t
  induction t with
  | nil =>
      intro w v hp _ hv _
      have hwv := hp
      subst hwv
      exact ⟨[], [], w, rfl, rfl, rfl, hv, pathIn_nil S⟩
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
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : NullIn A) (hB : NullIn B)
    (hAconn : ConnectedIn A) (hBconn : ConnectedIn B)
    (hJconn : ConnectedIn fun p => A p ∧ B p)
    {j : P} (hj : A j ∧ B j) :
    NullIn U := by
  have hex : ∀ u : P, ∃ g : List ((orderCx P).E × Bool),
      ((A u ∧ B u) → IsPath (orderCx P).src (orderCx P).tgt g j u ∧
        PathIn (fun p => A p ∧ B p) g) ∧ (u = j → g = []) := by
    intro u
    by_cases hu : u = j
    · subst hu
      exact ⟨[], fun _ => ⟨rfl, pathIn_nil _⟩, fun _ => rfl⟩
    · by_cases h : A u ∧ B u
      · obtain ⟨g, hg⟩ := hJconn j u hj h
        exact ⟨g, fun _ => hg, fun hc => absurd hc hu⟩
      · exact ⟨[], fun hc => absurd hc h, fun _ => rfl⟩
  choose γ hγ hγj using hex
  have key : ∀ n l u v, l.length ≤ n →
      IsPath (orderCx P).src (orderCx P).tgt l u v → PathIn U l →
      (A u ∧ B u) → (A v ∧ B v) →
      Htpy (orderCx P) j j (γ u ++ l ++ revPath (γ v)) [] := by
    intro n
    induction n with
    | zero =>
        intro l u v hlen hp _ hu _
        have hl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hlen)
        subst hl
        have huv := hp
        subst huv
        simpa using htpy_append_revPath (hγ u hu).1
    | succ n ih =>
        intro l u v hlen hp hUl hu hv
        cases l with
        | nil =>
            have huv := hp
            subst huv
            simpa using htpy_append_revPath (hγ u hu).1
        | cons e t =>
            obtain ⟨hstart, hrest⟩ := hp
            obtain ⟨hUe, hUt⟩ := pathIn_of_cons hUl
            have side : ∀ S S' : P → Prop,
                (∀ a b : P, a ≤ b → U a → U b → (S a ∧ S b) ∨ (S' a ∧ S' b)) →
                NullIn S →
                (∀ p : P, S p ∧ S' p → A p ∧ B p) →
                (∀ p : P, A p ∧ B p → S p ∧ S' p) →
                (S e.1.1.1 ∧ S e.1.1.2) →
                Htpy (orderCx P) j j (γ u ++ (e :: t) ++ revPath (γ v)) [] := by
              intro S S' hmixS hNullS hJS hJS' hSe
              have hSw : S (germTgt (orderCx P).src (orderCx P).tgt e) := by
                obtain ⟨ee, tag⟩ := e
                cases tag with
                | false => exact hSe.1
                | true => exact hSe.2
              obtain ⟨t₁, t₂, z, hteq, hp1, hp2, hz, hin1⟩ :=
                split_side hmixS t _ v hrest hUt (hJS' v hv) hSw
              have hJz := hJS z hz
              have hgu := (hγ u hu).1
              have hgv := (hγ v hv).1
              have hgz := (hγ z hJz).1
              have hSj := hJS' j hj
              have hpath1 : IsPath (orderCx P).src (orderCx P).tgt (γ u ++ (e :: t₁)) j z :=
                isPath_append_iff.mpr ⟨u, hgu, ⟨hstart, hp1⟩⟩
              have hpathY : IsPath (orderCx P).src (orderCx P).tgt
                  (t₂ ++ revPath (γ v)) z j :=
                isPath_append_iff.mpr ⟨v, hp2, isPath_revPath hgv⟩
              have hX : IsPath (orderCx P).src (orderCx P).tgt
                  ((γ u ++ (e :: t₁)) ++ revPath (γ z)) j j :=
                isPath_append_iff.mpr ⟨z, hpath1, isPath_revPath hgz⟩
              have hY : IsPath (orderCx P).src (orderCx P).tgt
                  (γ z ++ (t₂ ++ revPath (γ v))) j j :=
                isPath_append_iff.mpr ⟨z, hgz, hpathY⟩
              have hloop1 : Htpy (orderCx P) j j ((γ u ++ (e :: t₁)) ++ revPath (γ z)) [] := by
                refine hNullS j _ hSj.1 hX ?_
                refine pathIn_append (pathIn_append ?_ (pathIn_cons hSe hin1)) ?_
                · exact pathIn_mono (fun p h => (hJS' p h).1) (hγ u hu).2
                · exact pathIn_revPath (pathIn_mono (fun p h => (hJS' p h).1) (hγ z hJz).2)
              have hlen2 : t₂.length ≤ n := by
                have h1 : t₂.length ≤ t.length := by
                  rw [hteq]; simp
                simp only [List.length_cons] at hlen
                omega
              have hUt₂ : PathIn U t₂ := by
                have hUt' : PathIn U (t₁ ++ t₂) := by rw [← hteq]; exact hUt
                exact pathIn_of_append_right hUt'
              have hloop2 : Htpy (orderCx P) j j (γ z ++ (t₂ ++ revPath (γ v))) [] := by
                have h := ih t₂ z v hlen2 hp2 hUt₂ hJz hv
                simpa [List.append_assoc] using h
              have hcancel :=
                (htpy_revPath_append hgz).symm.congr_append hpath1 hpathY
              have hfinal := Htpy.append_congr hX hY hloop1 hloop2
              have hcomb : Htpy (orderCx P) j j
                  ((γ u ++ (e :: t₁)) ++ [] ++ (t₂ ++ revPath (γ v))) [] := by
                refine hcancel.trans ?_
                simpa [List.append_assoc] using hfinal
              simpa [hteq, List.append_assoc] using hcomb
            rcases hmix e.1.1.1 e.1.1.2 e.1.2 hUe.1 hUe.2 with hside | hside
            · exact side A B hmix hA (fun _ h => h) (fun _ h => h) hside
            · exact side B A (fun a b hab ha hb => (hmix a b hab ha hb).symm) hB
                (fun _ h => ⟨h.2, h.1⟩) (fun _ h => ⟨h.2, h.1⟩) hside
  intro v l hUv hp hUl
  cases l with
  | nil => exact Htpy.refl _
  | cons e t =>
      have hcase : ∀ S : P → Prop, NullIn S → ConnectedIn S → (∀ p, S p → U p) → S v → S j →
          Htpy (orderCx P) v v (e :: t) [] := by
        intro S hNullS hconnS hSU hSv hSj
        obtain ⟨d, hd, hdin⟩ := hconnS v j hSv hSj
        have hdU := pathIn_mono hSU hdin
        have hq : IsPath (orderCx P).src (orderCx P).tgt
            (revPath d ++ ((e :: t) ++ d)) j j :=
          isPath_append_iff.mpr ⟨v, isPath_revPath hd,
            isPath_append_iff.mpr ⟨v, hp, hd⟩⟩
        have hqU :=
          pathIn_append (pathIn_revPath hdU) (pathIn_append hUl hdU)
        have hkey := key (revPath d ++ ((e :: t) ++ d)).length _ j j le_rfl hq hqU hj hj
        rw [hγj j rfl] at hkey
        have hq0 : Htpy (orderCx P) j j (revPath d ++ ((e :: t) ++ d)) [] := by
          simpa [revPath] using hkey
        have e1 :=
          hq0.congr_append hd (isPath_revPath hd)
        have e2 : Htpy (orderCx P) v v (d ++ [] ++ revPath d) [] := by
          simpa using htpy_append_revPath hd
        have hdd : IsPath (orderCx P).src (orderCx P).tgt (d ++ revPath d) v v :=
          isPath_append_iff.mpr ⟨j, hd, isPath_revPath hd⟩
        have f1 :=
          Htpy.append_congr hp (isPath_nil' v) (Htpy.refl _) (htpy_append_revPath hd).symm
        have f2 :=
          Htpy.append_congr (isPath_nil' v)
            (isPath_append_iff.mpr ⟨v, hp, hdd⟩) (htpy_append_revPath hd).symm (Htpy.refl _)
        have e3 : Htpy (orderCx P) v v (e :: t)
            (d ++ (revPath d ++ ((e :: t) ++ d)) ++ revPath d) := by
          simpa [List.append_assoc] using f1.trans f2
        exact (e3.trans e1).trans e2
      rcases (hU v).1 hUv with hv | hv
      · exact hcase A hA hAconn (fun p h => (hU p).2 (Or.inl h)) hv hj.1
      · exact hcase B hB hBconn (fun p h => (hU p).2 (Or.inr h)) hv hj.2

/-- Under the hypotheses of the gluing lemma the union is connected. -/
theorem connectedIn_union {A B U : P → Prop} (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hAconn : ConnectedIn A) (hBconn : ConnectedIn B) {j : P} (hj : A j ∧ B j) :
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

end FiniteChains.Comb

namespace FiniteChains.Davis

section

open RACG Mirror
variable {V : Type u} [DecidableEq V]

/-! ### The concrete chamber model of the Davis complex, and its chamber intersections -/
/-! ### The poset of spherical cosets -/

/-- **A spherical coset** of the right-angled Coxeter group: a simplex `T` of `L` together with
a coset of `W_T`, represented by its unique shortest element. -/
def Sph A :=
  {p : CayGroup A × Finset V // IsSimplex A p.2 ∧ ∀ s ∈ p.2, ¬ IsRDesc A p.1 s}

variable {A : CommRel V}

/-- The shortest element of the coset. -/
def Sph.rep (p : Sph A) := p.1.1

/-- The simplex of `L` carried by the coset: its mirror type. -/
def Sph.spx (p : Sph A) := p.1.2

theorem Sph.isSimplex (p : Sph A) : IsSimplex A p.spx := p.2.1

theorem Sph.no_rdesc (p : Sph A) : ∀ s ∈ p.spx, ¬ IsRDesc A p.rep s := p.2.2

theorem Sph.ext' {p q : Sph A} (hr : p.rep = q.rep) (hs : p.spx = q.spx) : p = q := by
  obtain ⟨⟨a, s⟩, hp⟩ := p
  simp_all [Sph.rep, Sph.spx]

omit [DecidableEq V] in
/-- A simplex of `L` is a commuting set of generators. -/
theorem commuting_of_isSimplex {σ : Finset V} (h : IsSimplex A σ) : Commuting A σ :=
  fun _ hs _ hr hne => h _ (Finset.mem_coe.1 hs) _ (Finset.mem_coe.1 hr) hne

theorem specialSub_mono {S T : Set V} (h : S ⊆ T) : specialSub A S ≤ specialSub A T :=
  Subgroup.closure_mono (Set.image_mono h)

/-- **The order of the Davis poset**: inclusion of cosets. -/
instance : PartialOrder (Sph A) where
  le p q := p.spx ⊆ q.spx ∧ p.rep⁻¹ * q.rep ∈ specialSub A q.spx
  le_refl p := ⟨Finset.Subset.refl _, by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 :=
      specialSub_mono (by exact_mod_cast hqr.1) hpq.2
    have h2 : p.rep⁻¹ * r.rep = (p.rep⁻¹ * q.rep) * (q.rep⁻¹ * r.rep) := by group
    rw [h2]
    exact Subgroup.mul_mem _ h1 hqr.2
  le_antisymm p q hpq hqp := by
    have hspx := Finset.Subset.antisymm hpq.1 hqp.1
    have hT := commuting_of_isSimplex p.isSimplex
    have huniq := existsUnique_shortest_coset A hT p.rep
    have hp : p.rep⁻¹ * p.rep ∈ specialSub A p.spx ∧
        ∀ s ∈ p.spx, ¬ IsRDesc A p.rep s := by
      refine ⟨by rw [inv_mul_cancel]; exact Subgroup.one_mem _, ?_⟩
      intro s hs
      exact p.no_rdesc s (Finset.mem_coe.1 hs)
    have hq : p.rep⁻¹ * q.rep ∈ specialSub A p.spx ∧
        ∀ s ∈ p.spx, ¬ IsRDesc A q.rep s := by
      refine ⟨by rw [hspx]; exact hpq.2, ?_⟩
      intro s hs
      exact q.no_rdesc s (hspx ▸ Finset.mem_coe.1 hs)
    have h1 := huniq.unique hp hq
    exact Sph.ext' h1 hspx

/-! ### Chambers -/

/-- The coset `p` contains the group element `x`: the corresponding cell of the Davis complex
lies in the chamber `F_x`. -/
def InChamber (x : CayGroup A) (p : Sph A) :=
  p.rep⁻¹ * x ∈ specialSub A p.spx

/-- **The chamber `F_x`** as a subposet of the Davis poset. -/
def Chamber (A : CommRel V) x := {p : Sph A // InChamber x p}

instance (x : CayGroup A) : PartialOrder (Chamber A x) := Subtype.partialOrder _

/-- Inside one chamber the order is just inclusion of simplices. -/
theorem le_of_inChamber {x : CayGroup A} {p q : Sph A} (hp : InChamber x p) (hq : InChamber x q)
    (h : p.spx ⊆ q.spx) : p ≤ q := by
  refine ⟨h, ?_⟩
  have h1 :=
    specialSub_mono (by exact_mod_cast h) hp
  have h2 := Subgroup.inv_mem _ hq
  simpa using Subgroup.mul_mem _ h1 h2

/-- The unique cell of the chamber `F_x` with a given mirror type. -/
def chamberPt (x : CayGroup A) {σ : Finset V} (hσ : IsSimplex A σ) : Sph A :=
  ⟨((existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose, σ),
    hσ, fun s hs => (existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.2
      s (Finset.mem_coe.2 hs)⟩

@[simp] theorem chamberPt_spx x {σ : Finset V} (hσ : IsSimplex A σ) :
    (chamberPt x hσ).spx = σ := rfl

theorem chamberPt_inChamber x {σ : Finset V} (hσ : IsSimplex A σ) :
    InChamber x (chamberPt x hσ) := by
  have h := (existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.1
  exact Subgroup.inv_mem _ h

/-! ### The chamber is a cone -/

omit [DecidableEq V] in
theorem isSimplex_empty : IsSimplex A ∅ := by
  intro s hs <;> simp_all

/-- The apex of the chamber `F_x`: the cell `x W_∅ = {x}`. -/
def chamberApex x : Chamber A x :=
  ⟨chamberPt x isSimplex_empty, chamberPt_inChamber x _⟩

theorem chamberApex_le {x : CayGroup A} p : chamberApex x ≤ p :=
  le_of_inChamber (chamberApex x).2 p.2 (Finset.empty_subset _)

/-- **The chamber is simply connected**: its order complex is a cone on the apex. -/
theorem chamber_simplyConnected x :
    Comb.SimplyConnected (Comb.orderCx (Chamber A x)) :=
  Comb.simplyConnected_orderCx (chamberApex x) (fun _ => chamberApex x)
    (fun p => chamberApex_le p) (fun _ => le_refl _) fun _ => le_refl _

/-- The chamber is connected. -/
theorem chamber_isConnected x :
    Comb.IsConnected (Comb.orderCx (Chamber A x)) :=
  Comb.isConnected_orderCx (chamberApex x) (fun _ => chamberApex x)
    (fun p => chamberApex_le p) fun _ => le_refl _

/-- **The chamber is acyclic in all degrees**: every increasing cycle of its simplicial chain
complex, in every degree including the augmentation degree, is a boundary. -/
theorem chamber_exists_bdry_eq_of_cycle x {c : Nerve.Ch (Chamber A x)}
    (hc : c ∈ Nerve.Inc (Chamber A x)) (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc (Chamber A x), Nerve.bdry y = c :=
  Nerve.exists_bdry_eq_of_cycle (fun _ => chamberApex x) (chamberApex x)
    (fun _ _ _ => le_refl _) (fun p => chamberApex_le p) (fun _ => le_refl _) hc hcyc

variable [Fintype V]

/-! ### The intersection with the earlier chambers -/

/-- **The chamber intersection formula for the actual subcomplexes.**  A cell of the chamber
`F_x` lies in some strictly earlier chamber (`y ≠ x`, `ℓ(y) ≤ ℓ(x)`) exactly when its mirror
type meets the descent set `D(x)`; that is,
`F_x ∩ ⋃_{earlier} F_y = ⋃_{s ∈ D(x)} (F_s)_x`. -/
theorem mem_earlier_chamber_iff {x : CayGroup A} {p : Sph A} (hp : InChamber x p) :
    (∃ y : CayGroup A, y ≠ x ∧ RACG.clen A y ≤ RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  have hT := commuting_of_isSimplex p.isSimplex
  have hkey := exists_rdesc_iff_exists_earlier A hT x
  constructor
  · rintro ⟨y, hne, hlen, hy⟩
    have hxy : x⁻¹ * y ∈ specialSub A p.spx := by
      have h1 : x⁻¹ * p.rep ∈ specialSub A p.spx := by
        have := Subgroup.inv_mem _ hp
        rwa [mul_inv_rev, inv_inv] at this
      have h2 : x⁻¹ * y = (x⁻¹ * p.rep) * (p.rep⁻¹ * y) := by group
      rw [h2]
      exact Subgroup.mul_mem _ h1 hy
    obtain ⟨s, hs, hsd⟩ := hkey.1 ⟨y, hxy, hne, hlen⟩
    exact ⟨s, Finset.mem_inter.2 ⟨Finset.mem_coe.1 hs, (mem_rdescFinset A).2 hsd⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨y, hxy, hne, hlen⟩ := hkey.2 ⟨s, Finset.mem_coe.2 hsσ, (mem_rdescFinset A).1 hsd⟩
    refine ⟨y, hne, hlen, ?_⟩
    have h1 : p.rep⁻¹ * y = (p.rep⁻¹ * x) * (x⁻¹ * y) := by group
    rw [InChamber, h1]
    exact Subgroup.mul_mem _ hp hxy

/-- **The attaching subcomplex of the chamber `F_x`**: the part of `F_x` contained in the union
of the earlier chambers, by `FiniteChains.Davis.mem_earlier_chamber_iff`. -/
def ChamberInter (A : CommRel V) x :=
  {p : Sph A // InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty}

instance (x : CayGroup A) : PartialOrder (ChamberInter A x) := Subtype.partialOrder _

variable {x : CayGroup A}

/-- The descent set itself is a cell of the attaching subcomplex: the top vertex `D(x)`. -/
def interTop (hx : x ≠ 1) : ChamberInter A x :=
  ⟨chamberPt x (isSimplex_rdescFinset A x), chamberPt_inChamber x _, by
    simpa using rdescFinset_nonempty A hx⟩

theorem interTop_spx (hx : x ≠ 1) : (interTop hx).1.spx = rdescFinset A x := rfl

/-- The contraction `ρ(σ) = σ ∩ D(x)` of the text, inside the model. -/
def interRho (p : ChamberInter A x) : ChamberInter A x :=
  let hsubset : p.1.spx ∩ rdescFinset A x ⊆ p.1.spx := Finset.inter_subset_left
  let hsimplex := isSimplex_subset A hsubset p.1.isSimplex
  ⟨chamberPt x hsimplex,
    chamberPt_inChamber x hsimplex, by
      simpa using p.2.2⟩

theorem interRho_spx (p : ChamberInter A x) :
    (interRho p).1.spx = p.1.spx ∩ rdescFinset A x := rfl

theorem interRho_le (p : ChamberInter A x) : interRho p ≤ p := by
  refine le_of_inChamber (interRho p).2.1 p.2.1 ?_
  exact Finset.inter_subset_left

theorem interRho_le_top hx (p : ChamberInter A x) : interRho p ≤ interTop hx := by
  refine le_of_inChamber (interRho p).2.1 (interTop hx).2.1 ?_
  exact Finset.inter_subset_right

theorem interRho_mono {p q : ChamberInter A x} (h : p ≤ q) : interRho p ≤ interRho q := by
  have h1 := h.1
  refine le_of_inChamber (interRho p).2.1 (interRho q).2.1 ?_
  grind [interRho_spx]

/-- **The attaching subcomplex of a chamber is simply connected**, proved inside the model by
the path contraction of `RequestProject/MirrorSimplyConnected.lean`. -/
theorem chamberInter_simplyConnected (hx : x ≠ 1) :
    Comb.SimplyConnected (Comb.orderCx (ChamberInter A x)) :=
  Comb.simplyConnected_orderCx (interTop hx) interRho interRho_le (interRho_le_top hx)
    fun h => interRho_mono h

/-- The attaching subcomplex is connected. -/
theorem chamberInter_isConnected (hx : x ≠ 1) :
    Comb.IsConnected (Comb.orderCx (ChamberInter A x)) :=
  Comb.isConnected_orderCx (interTop hx) interRho interRho_le (interRho_le_top hx)

/-- **The attaching subcomplex is acyclic in all degrees.** -/
theorem chamberInter_exists_bdry_eq_of_cycle (hx : x ≠ 1)
    {c : Nerve.Ch (ChamberInter A x)} (hc : c ∈ Nerve.Inc (ChamberInter A x))
    (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc (ChamberInter A x), Nerve.bdry y = c :=
  Nerve.exists_bdry_eq_of_cycle interRho (interTop hx) (fun _ _ h => interRho_mono h)
    interRho_le (interRho_le_top hx) hc hcyc

end

section

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V]

section
variable {A : CommRel V}

/-! ### One step of the chamber induction in the Davis model -/

/-- **Chambers are upward closed**: a cell above a cell of `F_x` lies in `F_x`. -/
theorem inChamber_of_le {x : CayGroup A} {p q : Sph A} (hpq : p ≤ q) (hp : InChamber x p) :
    InChamber x q := by
  have h1 :=
    specialSub_mono (by exact_mod_cast hpq.1) hp
  simpa [InChamber] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hpq.2) h1

/-- Every loop of the Davis complex inside one chamber is null-homotopic there. -/
theorem nullIn_chamber x : NullIn (InChamber (A := A) x) :=
  nullIn_of_simplyConnected (chamber_simplyConnected x)

/-- A chamber is connected. -/
theorem connectedIn_chamber x : ConnectedIn (InChamber (A := A) x) :=
  connectedIn_of_isConnected (chamber_isConnected x)

variable [Fintype V]

/-- The attaching subcomplex of a chamber is connected. -/
theorem connectedIn_chamberInter {x : CayGroup A} (hx : x ≠ 1) :
    ConnectedIn fun p : Sph A => InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty :=
  connectedIn_of_isConnected (chamberInter_isConnected hx)

end

variable [Fintype V] {A : CommRel V}

/-! ### The Davis complex of a right-angled Coxeter group is simply connected -/
/-! ### The sharp intersection formula -/

omit [Fintype V] in
/-- Every coset contains its own representative, so every cell lies in a chamber. -/
theorem inChamber_rep (p : Sph A) : InChamber p.rep p := by
  simp [InChamber, inv_mul_cancel]

/-- **The intersection formula with strict length.**  A cell of `F_x` lies in a strictly shorter
chamber exactly when its mirror type meets `D(x)`. -/
theorem mem_shorter_chamber_iff {x : CayGroup A} {p : Sph A} (hp : InChamber x p) :
    (∃ y : CayGroup A, RACG.clen A y < RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  constructor
  · rintro ⟨y, hlt, hy⟩
    refine (mem_earlier_chamber_iff hp).1 ⟨y, ?_, le_of_lt hlt, hy⟩
    intro hxy
    rw [hxy] at hlt
    omega
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨h1, -, h3⟩ := earlier_of_rdesc A (Finset.mem_coe.2 hsσ)
      ((mem_rdescFinset A).1 hsd)
    refine ⟨x * gen A s, h3, ?_⟩
    have h2 : p.rep⁻¹ * (x * gen A s) = (p.rep⁻¹ * x) * (x⁻¹ * (x * gen A s)) := by group
    rw [InChamber, h2]
    exact Subgroup.mul_mem _ hp h1

/-! ### The filtration by length -/

/-- The union of the chambers `F_y` with `ℓ(y) ≤ n`. -/
def Upto n p := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InChamber y p

/-- The ball of radius `n` in the word metric is finite. -/
theorem ball_finite (A : CommRel V) n : {x : CayGroup A | RACG.clen A x ≤ n}.Finite := by
  refine Set.Finite.subset ((List.finite_length_le V n).image (cword A)) ?_
  intro x hx
  obtain ⟨l, hl, hlx⟩ := exists_cword A x
  grind [clen_cword]

/-- Induct on the chambers in a ball, in order of length. A cell of a new
chamber meeting any earlier chamber already lies in a strictly shorter one.
This determines the attaching locus `J` even when lengths tie. The motive can
track individual chambers as well as their union. -/
theorem chamber_induction {P : Type u} [Preorder P] (C J : CayGroup A → P → Prop)
    (up : ∀ {x p q}, p ≤ q → C x p → C x q)
    (earlier : ∀ {x p}, C x p → (∃ y, y ≠ x ∧ clen A y ≤ clen A x ∧ C y p) → J x p)
    (shorter : ∀ {x p}, J x p → C x p ∧ ∃ y, clen A y < clen A x ∧ C y p)
    (Q : Set (CayGroup A) → (P → Prop) → Prop) (init : Q {1} (C 1))
    (step : ∀ x, x ≠ 1 → ∀ S U, Q S U → (∀ y ∈ S, ∀ p, C y p → U p) →
      (∀ p, U p ∧ C x p ↔ J x p) →
      (∀ a b, a ≤ b → (U a ∨ C x a) → (U b ∨ C x b) → U a ∧ U b ∨ C x a ∧ C x b) →
      Q (insert x S) (fun p => U p ∨ C x p)) (n : ℕ) :
    Q {y | clen A y ≤ n} (fun p => ∃ y, clen A y ≤ n ∧ C y p) := by
  suffices ∀ s : Finset (CayGroup A), 1 ∈ s →
      (∀ x ∈ s, ∀ y, clen A y < clen A x → y ∈ s) →
      Q s (fun p => ∃ y ∈ s, C y p) by
    simpa using this (ball_finite A n).toFinset (by simp) (by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact fun _ h _ h' => h'.le.trans h)
  intro s
  induction s using Finset.induction_on_max_value (clen A) with
  | empty => simp
  | insert x s hx hmax ih =>
    intro h1 hdown
    by_cases hx1 : x = 1
    · subst x
      have : s = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
        have he := (clen_eq_zero_iff A).mp (Nat.le_zero.mp (by simpa using hmax y hy))
        exact hx (he ▸ hy)
      simpa [this] using init
    have hless (y) (h : clen A y < clen A x) : y ∈ s := by
      exact (Finset.mem_insert.mp (hdown x (by simp) y h)).resolve_left (ne_of_apply_ne _ h.ne)
    have hprev := ih ((Finset.mem_insert.mp h1).resolve_left (Ne.symm hx1))
      fun y hy z hz => hless z (hz.trans_le (hmax y hy))
    have he : (fun p => ∃ y ∈ insert x s, C y p) =
        fun p => (∃ y ∈ s, C y p) ∨ C x p := by ext; simp [or_comm]
    rw [he, Finset.coe_insert]
    refine step x hx1 _ _ hprev (fun y hy p hp => ⟨y, hy, hp⟩) ?_ ?_
    · intro p
      constructor
      · rintro ⟨⟨y, hy, hp⟩, h⟩
        exact earlier h ⟨y, by rintro rfl; contradiction, hmax y hy, hp⟩
      · intro h
        obtain ⟨hp, y, hy, hpy⟩ := shorter h
        exact ⟨⟨y, hless y hy, hpy⟩, hp⟩
    · rintro a b hab (⟨y, hy, h⟩ | h) _
      · exact Or.inl ⟨⟨y, hy, h⟩, y, hy, up hab h⟩
      · exact Or.inr ⟨h, up hab h⟩

/-- **Every loop inside the first `n` length levels of chambers is null-homotopic,
and these unions are connected.** -/
theorem nullIn_upto (A : CommRel V) : ∀ n : ℕ,
    NullIn (Upto (A := A) n) ∧ ConnectedIn (Upto (A := A) n) := by
  refine chamber_induction InChamber (fun x p => InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty)
    (fun h => inChamber_of_le h) (fun h he => ⟨h, (mem_earlier_chamber_iff h).mp he⟩)
    (fun h => ⟨h.1, (mem_shorter_chamber_iff h.1).mpr h.2⟩)
    (fun _ U => NullIn U ∧ ConnectedIn U) ⟨nullIn_chamber 1, connectedIn_chamber 1⟩ ?_
  intro x hx s U ih _ hinter hmix
  have hj := (hinter _).mpr (interTop hx).2
  exact ⟨htpy_nil_of_pathIn_union (fun _ => Iff.rfl) hmix ih.1 (nullIn_chamber x)
      ih.2 (connectedIn_chamber x)
      (connectedIn_congr (fun p => (hinter p).symm) (connectedIn_chamberInter hx)) hj,
    connectedIn_union (fun _ => Iff.rfl) ih.2 (connectedIn_chamber x) hj⟩

/-! ### Simple connectivity of the whole complex -/

/-- A bound on the lengths of the representatives occurring along an edge path. -/
def pathBound (l : List ((orderCx (Sph A)).E × Bool)) :=
  (l.map fun e => RACG.clen A (e.1.1.1).rep + RACG.clen A (e.1.1.2).rep).sum

omit [Fintype V] in
theorem pathIn_upto_pathBound l :
    PathIn (Upto (A := A) (pathBound l)) l := by
  intro e he
  have hmem : RACG.clen A e.1.1.1.rep + RACG.clen A e.1.1.2.rep ∈
      l.map fun e => RACG.clen A e.1.1.1.rep + RACG.clen A e.1.1.2.rep := List.mem_map_of_mem he
  have hle : RACG.clen A e.1.1.1.rep + RACG.clen A e.1.1.2.rep ≤ pathBound l :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  exact ⟨⟨e.1.1.1.rep, by omega, inChamber_rep _⟩,
    ⟨e.1.1.2.rep, by omega, inChamber_rep _⟩⟩

/-- **The Davis complex is simply connected.** -/
theorem simplyConnected_davis (A : CommRel V) : SimplyConnected (orderCx (Sph A)) := by
  intro v l hp
  cases l with
  | nil => exact Htpy.refl _
  | cons e t =>
      have hin := pathIn_upto_pathBound (e :: t)
      have hv : Upto (pathBound (e :: t)) v := by
        obtain ⟨hstart, -⟩ := hp
        obtain ⟨he, -⟩ := pathIn_of_cons hin
        obtain ⟨ee, tag⟩ := e
        cases tag with
        | false => rw [hstart]; exact he.2
        | true => rw [hstart]; exact he.1
      exact (nullIn_upto A (pathBound (e :: t))).1 v (e :: t) hv hp hin

/-- The Davis complex is connected. -/
theorem isConnected_davis (A : CommRel V) : IsConnected (orderCx (Sph A)) := by
  intro p q
  obtain ⟨l, hl, -⟩ :=
    (nullIn_upto A (RACG.clen A p.rep + RACG.clen A q.rep)).2 p q
      ⟨p.rep, by omega, inChamber_rep _⟩ ⟨q.rep, by omega, inChamber_rep _⟩
  exact ⟨l, hl⟩

end

section

open RACG Mirror
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The attaching intersection of a chamber is `J_w`, not the whole outer boundary -/

/-- **The marked mirror `(F_s)_w`** of the chamber `F_w`: the cells of `F_w` whose mirror type
contains the generator `s`. -/
def MarkedMirror (w : CayGroup A) s (p : Sph A) :=
  InChamber w p ∧ s ∈ p.spx

/-- **`J_w = ⋃_{s ∈ D(w)} (F_s)_w`**: the union of the *descending* marked mirrors of the
chamber `F_w`. -/
def JSet w p :=
  ∃ s ∈ rdescFinset A w, MarkedMirror w s p

theorem jSet_iff {w : CayGroup A} {p : Sph A} :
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
theorem mem_earlier_chamber_iff_jSet {w : CayGroup A} {p : Sph A} (hp : InChamber w p) :
    (∃ v : CayGroup A, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · intro h
    exact ⟨hp, (mem_earlier_chamber_iff hp).1 h⟩
  · rintro ⟨-, h⟩
    exact (mem_earlier_chamber_iff hp).2 h

/-- The same formula with strictly shorter chambers. -/
theorem mem_shorter_chamber_iff_jSet {w : CayGroup A} {p : Sph A} (hp : InChamber w p) :
    (∃ v : CayGroup A, RACG.clen A v < RACG.clen A w ∧ InChamber v p) ↔ JSet w p := by
  rw [jSet_iff]
  constructor
  · intro h
    exact ⟨hp, (mem_shorter_chamber_iff hp).1 h⟩
  · rintro ⟨-, h⟩
    exact (mem_shorter_chamber_iff hp).2 h

section

omit [Fintype V]

/-! ### The apex of a chamber -/

theorem specialSub_empty : specialSub A ∅ = ⊥ := by
  simp [specialSub, Subgroup.closure_empty]

/-- The apex of the chamber `F_g` is the cell `{g}`: its representative is `g` itself. -/
theorem chamberPt_empty_rep g :
    (chamberPt g (isSimplex_empty (A := A))).rep = g := by
  have h := chamberPt_inChamber g isSimplex_empty
  have h1 : (chamberPt g (isSimplex_empty (A := A))).rep⁻¹ * g ∈
      specialSub A ((∅ : Finset V) : Set V) := h
  rw [Finset.coe_empty, specialSub_empty, Subgroup.mem_bot] at h1
  exact inv_mul_eq_one.1 h1

end

/-! ### The outer boundary is strictly bigger than `J_w` -/

omit [DecidableEq V] [Fintype V] in
theorem isSimplex_singleton s : IsSimplex A {s} := by
  intro a ha b hb hab <;> simp_all

end

open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The chamber complex `𝒟` is acyclic: `H_*(𝒟) = 0`, in particular `H₂(𝒟) = 0` -/
/-! ### Local acyclicity, supported on the subposets -/

omit [Fintype V] in
/-- **The chamber `F_x` is acyclic**, as a subgroup of chains of the ambient complex. -/
theorem acyclicIn_chamber x : AcyclicIn (InChamber (A := A) x) := by
  refine Nerve.acyclicIn_of_subtype _ ⟨(chamberApex x).1, (chamberApex x).2⟩ ?_
  intro c hc hcyc
  exact chamber_exists_bdry_eq_of_cycle x hc hcyc

/-- **The attaching subcomplex of the chamber `F_x` is acyclic**, as a subgroup of chains of the
ambient complex. -/
theorem acyclicIn_chamberInter {x : CayGroup A} (hx : x ≠ 1) :
    AcyclicIn fun p : Sph A => InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty := by
  refine Nerve.acyclicIn_of_subtype _ ⟨(interTop hx).1, (interTop hx).2⟩ ?_
  intro c hc hcyc
  exact chamberInter_exists_bdry_eq_of_cycle hx hc hcyc

theorem acyclicIn_upto (A : CommRel V) : ∀ n : ℕ, AcyclicIn (Upto (A := A) n) := by
  refine chamber_induction InChamber (fun x p => InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty)
    (fun h => inChamber_of_le h) (fun h he => ⟨h, (mem_earlier_chamber_iff h).mp he⟩)
    (fun h => ⟨h.1, (mem_shorter_chamber_iff h.1).mpr h.2⟩)
    (fun _ U => AcyclicIn U) (acyclicIn_chamber 1) ?_
  intro x hx s U ih _ hinter hmix
  exact acyclicIn_union_of_unmixed (fun _ => Iff.rfl) hmix ih (acyclicIn_chamber x)
    (acyclicIn_congr (fun p => (hinter p).symm) (acyclicIn_chamberInter hx))

/-! ### Acyclicity of the whole complex -/

/-- A bound on the lengths of the representatives of the vertices occurring in a chain. -/
def chainBound (z : Nerve.Ch (Sph A)) :=
  z.support.sup fun l => (l.map (fun p : Sph A => RACG.clen A p.rep)).sum

omit [Fintype V] in
theorem mem_incOn_upto_chainBound {z : Nerve.Ch (Sph A)} (hz : z ∈ Nerve.Inc (Sph A)) :
    z ∈ Nerve.IncOn (Upto (chainBound z)) := by
  rw [Nerve.mem_incOn_iff]
  intro l hl
  refine ⟨(Nerve.mem_inc_iff z).1 hz l hl, ?_⟩
  intro p hp
  refine ⟨p.rep, ?_, inChamber_rep p⟩
  have h1 : RACG.clen A p.rep ≤ (l.map fun q : Sph A => RACG.clen A q.rep).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp)
  refine le_trans h1 ?_
  exact Finset.le_sup (f := fun l : List (Sph A) => (l.map fun p : Sph A => RACG.clen A p.rep).sum) hl

/-- **`H_*(𝒟) = 0`.**  Every increasing cycle of the augmented simplicial chain complex of the
poset of spherical cosets — in every degree, in particular every two-cycle — is the boundary of
an increasing chain.  For `z ∈ C₂(𝒟)` with `∂z = 0` this produces `v ∈ C₃(𝒟)` with `∂₃ v = z`. -/
theorem exists_bdry_eq_of_cycle_davis (A : CommRel V) {z : Nerve.Ch (Sph A)}
    (hz : z ∈ Nerve.Inc (Sph A)) (hcyc : Nerve.bdry z = 0) :
    ∃ v ∈ Nerve.Inc (Sph A), Nerve.bdry v = z := by
  obtain ⟨v, hv, hdv⟩ :=
    acyclicIn_upto A (chainBound z) z (mem_incOn_upto_chainBound hz) hcyc
  exact ⟨v, Nerve.incOn_le_inc _ hv, hdv⟩

end FiniteChains.Davis
