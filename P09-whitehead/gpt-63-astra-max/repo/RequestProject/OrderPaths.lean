module

public import RequestProject.Cocycles

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.Comb

/-! ### Adjoining cone points over prescribed subsets of a poset -/
/-! ### Pullback of a cocycle -/

variable {P Q : Type u} [Preorder P] [Preorder Q] {G : Type v} [Group G] in
/-- A cocycle pulls back along a monotone map. -/
def OrdCocycle.comap (f : P → Q) (hf : Monotone f) (c : OrdCocycle Q G) : OrdCocycle P G where
  val a b := c.val (f a) (f b)
  comp hab hbc := c.comp (hf hab) (hf hbc)

section
variable {P : Type u} [Preorder P] {T : Type u}

/-! ### The poset with adjoined cone points -/
/-- The preorder `P` with a new point above the down-closure of `S t` for every `t : T`. -/

def ConeAdj (_S : T → P → Prop) := P ⊕ T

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
theorem inc_le_apex_of_mem {p : P} {t : T} (h : S t p) : (inc p : ConeAdj S) ≤ apex t :=
  ⟨p, h, le_refl p⟩

omit [Preorder P] in
theorem inc_injective : Function.Injective (inc : P → ConeAdj S) := fun _ _ h => Sum.inl_injective h

end ConeAdj

variable {G : Type v} [Group G] {S : T → P → Prop}

/-! ### Extending a cocycle over the cone points -/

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
    (hh : ∀ t {p q : P}, p ≤ q → (ConeAdj.inc q : ConeAdj S) ≤ ConeAdj.apex t →
      c.val p q * h t q = h t p) :
    OrdCocycle (ConeAdj S) G where
  val := c.coneAdjVal h
  comp := by
    rintro (p | t) (q | t') (r | t'') hpq hqr
    · exact c.comp hpq hqr
    · exact hh t'' hpq hqr
    · exact absurd hqr (fun x => x)
    · cases hqr <;> aesop
    · exact absurd hpq (fun x => x)
    · exact absurd hpq (fun x => x)
    · exact absurd hqr (fun x => x)
    · show 1 * 1 = 1
      rw [mul_one]

/-! ### The cone lemma in the form used below -/

/-- **A loop all of whose edges lie under a fixed element is null-homotopic.** -/
theorem htpy_nil_of_pathIn_le {Pp : Type u} [Preorder Pp] d {v : Pp} (hv : v ≤ d)
    {l : List ((orderCx Pp).E × Bool)}
    (hp : IsPath (orderCx Pp).src (orderCx Pp).tgt l v v)
    (hl : PathIn (fun x => x ≤ d) l) :
    Htpy (orderCx Pp) v v l [] :=
  htpy_nil_of_pathIn_le_top (A := fun x => x ≤ d) (le_refl d) (fun _ hx => hx) hv hp hl

end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-! ### Two monotone maps in the relation `f ≤ g` induce homotopic maps of order complexes -/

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
  exact (h3.symm.trans h1.symm).trans h2

/-- **The naturality homotopy.**  For two monotone maps with `f ≤ g` pointwise, the image of a
path under `f` followed by the edge at its end is homotopic to the edge at its start followed by
the image under `g`. -/
theorem htpy_mapPath_le {f g : P → Q} hf hg
    (hfg : ∀ x, f x ≤ g x) :
    ∀ p {u v : P},
      IsPath (orderCx P).src (orderCx P).tgt p u v →
      Htpy (orderCx Q) (f u) (g v)
        (mapPath (orderCxMap f hf) p ++ [ordPos (hfg v)])
        ([ordPos (hfg u)] ++ mapPath (orderCxMap g hg) p) := by
  intro p
  induction p with
  | nil =>
      intro u v hp
      cases hp
      exact Htpy.refl _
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
          exact hgoal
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
          exact hgoal

/-- **The conjugation form of the naturality homotopy for a loop.**  The image of a loop under
`g` is homotopic to the image under `f` conjugated by the edge at the basepoint. -/
theorem htpy_loop_mapPath_le {f g : P → Q} hf hg
    (hfg : ∀ x, f x ≤ g x) {u : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p)
      ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p ++ [ordPos (hfg u)]) := by
  have hnat := htpy_mapPath_le hf hg hfg p hp
  have hfp :=
    isPath_mapPath (orderCxMap f hf) hp
  have hgp :=
    isPath_mapPath (orderCxMap g hg) hp
  -- prepend `[g u, f u]` to the naturality homotopy and cancel a backtrack
  have h1 :=
    hnat.congr_append (isPath_ordNeg (hfg u)) (isPath_nil' (g u))
  have h2 :=
    (htpy_ordNeg_ordPos (hfg u)).congr_append (isPath_nil' (g u)) hgp
  simp only [List.nil_append, List.append_nil, List.cons_append] at h1 h2 ⊢
  exact h2.symm.trans h1.symm

/-! ### Loops dominated by a monotone map into a cone -/

/-- The image of a path under a constant map is null-homotopic: all its edges lie in the
subposet `{c}`, which has a largest element. -/
theorem htpy_nil_mapPath_const (c : Q) {u : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) c c
      (mapPath (orderCxMap (fun _ : P => c) monotone_const) p) [] := by
  have hpath :=
    isPath_mapPath (orderCxMap (fun _ : P => c) monotone_const) hp
  refine htpy_nil_of_pathIn_le_top (A := fun x : Q => x = c) rfl
    (fun x hx => le_of_eq hx) rfl hpath ?_
  intro e he
  simp only [mapPath, List.mem_map] at he
  obtain ⟨e', -, rfl⟩ := he
  exact ⟨rfl, rfl⟩

/-- **Loops dominated by a cone die.**  If the monotone map `g` lies above the monotone map `f`
and above a constant, then the image under `f` of every loop is null-homotopic. -/
theorem htpy_nil_mapPath_of_const_le {f g : P → Q} hf (hg : Monotone g)
    (hfg : ∀ x, f x ≤ g x) c (hcg : ∀ x, c ≤ g x) {u : P}
    {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p u u) :
    Htpy (orderCx Q) (f u) (f u) (mapPath (orderCxMap f hf) p) [] := by
  have hfp :=
    isPath_mapPath (orderCxMap f hf) hp
  have hcp :=
    isPath_mapPath (orderCxMap (fun _ : P => c) monotone_const) hp
  -- both images are conjugate to the image under `g`
  have h1 := htpy_loop_mapPath_le hf hg hfg hp
  have h2 := htpy_loop_mapPath_le monotone_const hg hcg hp
  -- the image under the constant map is trivial
  have h3 :=
    (htpy_nil_mapPath_const c hp).congr_append (isPath_ordNeg (hcg u)) (isPath_ordPos (hcg u))
  have h4 :=
    htpy_ordNeg_ordPos (hcg u)
  have hgnil : Htpy (orderCx Q) (g u) (g u) (mapPath (orderCxMap g hg) p) [] := by
    refine h2.trans (h3.trans ?_)
    exact h4
  -- hence the conjugate of the image under `f` is trivial
  have hconj := h1.symm.trans hgnil
  -- peel the conjugation off
  have hmid : IsPath (orderCx Q).src (orderCx Q).tgt
      ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p ++ [ordPos (hfg u)]) (g u) (g u) :=
    isPath_append_iff.mpr ⟨f u, isPath_append_iff.mpr ⟨f u, isPath_ordNeg (hfg u), hfp⟩,
      isPath_ordPos (hfg u)⟩
  have hstep :=
    hconj.congr_append (isPath_ordPos (hfg u)) (isPath_ordNeg (hfg u))
  have hcancel :=
    htpy_ordPos_ordNeg (hfg u)
  have hleft : Htpy (orderCx Q) (f u) (f u)
      ([ordPos (hfg u)] ++ ([ordNeg (hfg u)] ++ mapPath (orderCxMap f hf) p
        ++ [ordPos (hfg u)]) ++ [ordNeg (hfg u)]) [] := by
    refine hstep.trans ?_
    exact hcancel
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
    have hB :=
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
    {v : P} (hv : A v) {l : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt l v v) (hl : PathIn A l) :
    Htpy (orderCx P) v v l [] := by
  have hlift := isPath_liftPathIn l hl hv hv hp
  have h := htpy_nil_mapPath_of_const_le (f := @Subtype.val P A)
    monotone_subtypeVal hg hfg d hdg hlift
  rw [show mapPath (orderCxMap (fun x : {x : P // A x} => (x : P)) monotone_subtypeVal)
      (liftPathIn l hl) = l from mapPath_liftPathIn l hl] at h
  exact h

end

/-! Null homotopies transfer through an actual order homotopy, including changing bases. -/

theorem htpy_nil_of_conjugate {X : Complex2} {a b : X.V}
    {e p : List (X.E × Bool)} (he : IsPath X.src X.tgt e a b)
    (hp : IsPath X.src X.tgt p a a)
    (h : Htpy X b b (revPath e ++ p ++ e) []) : Htpy X a a p [] := by
  have hc := htpy_append_revPath he
  have hA := hc.congr_append (show IsPath X.src X.tgt [] a a from rfl)
    (hp.append (he.append (isPath_revPath he)))
  have hB := hc.congr_append hp (show IsPath X.src X.tgt [] a a from rfl)
  have hstrip : Htpy X a a (e ++ (revPath e ++ p ++ e) ++ revPath e) p := by
    simpa using hA.trans (by simpa using hB)
  have hstep := h.congr_append he (isPath_revPath he)
  have hkill :=
    hstep.trans (by simpa using hc)
  exact hstrip.symm.trans hkill

section
variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Pointwise comparable monotone maps preserve and reflect null homotopy of their images.
The proof uses the connecting edge at the base and cancels it, so fixed bases are unnecessary. -/
theorem htpy_nil_mapPath_le_iff {f g : P → Q} hf hg
    (hfg : ∀ x, f x ≤ g x) {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx Q) (f a) (f a) (mapPath (orderCxMap f hf) p) [] ↔
      Htpy (orderCx Q) (g a) (g a) (mapPath (orderCxMap g hg) p) [] := by
  have hnat := htpy_loop_mapPath_le hf hg hfg hp
  constructor
  · intro h
    have hh := h.congr_append (isPath_ordNeg (hfg a)) (isPath_ordPos (hfg a))
    exact hnat.trans (hh.trans (htpy_ordNeg_ordPos (hfg a)))
  · intro h
    apply htpy_nil_of_conjugate (isPath_ordPos (hfg a))
      (isPath_mapPath (orderCxMap f hf) hp)
    exact hnat.symm.trans h

/-- An explicit three-step order contraction gives simple connectedness. -/
theorem simplyConnected_orderCx_of_zigzag {f g : P → P}
    (hf : Monotone f) (hg : Monotone g) (hig : ∀ x, x ≤ g x)
    (hfg : ∀ x, f x ≤ g x) d (hfd : ∀ x, f x ≤ d) :
    SimplyConnected (orderCx P) := by
  intro a p hp
  have hc := htpy_nil_mapPath_const d hp
  have hfnil := (htpy_nil_mapPath_le_iff hf monotone_const hfd hp).mpr hc
  have hgnil := (htpy_nil_mapPath_le_iff hf hg hfg hp).mp hfnil
  have hinil := (htpy_nil_mapPath_le_iff monotone_id hg hig hp).mpr hgnil
  simp_all [mapPath, orderCxMap]

/-- The same contraction supplies paths to the common point, hence connectedness. -/
theorem isConnected_orderCx_of_zigzag {f g : P → P}
    (hig : ∀ x, x ≤ g x) (hfg : ∀ x, f x ≤ g x)
    d (hfd : ∀ x, f x ≤ d) : IsConnected (orderCx P) := by
  let p a :=
    [ordPos (hig a), ordNeg (hfg a), ordPos (hfd a)]
  have hp a : IsPath (orderCx P).src (orderCx P).tgt (p a) a d :=
    ⟨rfl, rfl, rfl, rfl⟩
  intro a b
  exact ⟨p a ++ revPath (p b), (hp a).append (isPath_revPath (hp b))⟩

end

section

open Nerve
variable {X Sg : Type u} [Preorder X] [Preorder Sg]

/-! ### The combinatorial mapping cylinder of a map of posets, with its outer end -/
/-- The poset underlying the mapping cylinder of a monotone map `a : Σ →o X`. -/

def CylP (_a : Sg →o X) := X ⊕ Sg

namespace CylP

variable (a : Sg →o X)

/-- The order of the mapping cylinder: the two ends keep their own orders, and an element of the
outer end lies below the elements of `X` above its image. -/
protected def le : CylP a → CylP a → Prop
  | Sum.inl x, Sum.inl y => x ≤ y
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr s, Sum.inl y => a s ≤ y
  | Sum.inr s, Sum.inr t => s ≤ t

instance : Preorder (CylP a) where
  le := CylP.le a
  le_refl p := by
    cases p with
    | inl x => exact le_refl x
    | inr s => exact le_refl s
  le_trans p q r hpq hqr := by
    cases p with
    | inl x =>
        cases q with
        | inl y =>
            cases r with
            | inl z => exact le_trans hpq hqr
            | inr t => exact hqr.elim
        | inr t => exact hpq.elim
    | inr s =>
        cases q with
        | inl y =>
            cases r with
            | inl z => exact le_trans hpq hqr
            | inr t => exact hqr.elim
        | inr t =>
            cases r with
            | inl z => exact le_trans (a.monotone hpq) hqr
            | inr u => exact le_trans hpq hqr

end CylP

variable (a : Sg →o X)

/-- The inclusion of the base. -/
def cylIn (x : X) : CylP a := Sum.inl x

/-- The inclusion of the **outer end**. -/
def cylOuter (s : Sg) : CylP a := Sum.inr s

/-- The retraction of the cylinder onto its base. -/
def cylRetr : CylP a → X := Sum.elim id a

theorem cylIn_injective : Function.Injective (cylIn a) := fun _ _ h => Sum.inl_injective h

theorem cylIn_monotone : Monotone (cylIn a) := fun _ _ h => h

theorem cylRetr_monotone : Monotone (cylRetr a) := by
  intro p q hpq
  cases p with
  | inl x =>
      cases q with
      | inl y => exact hpq
      | inr t => exact hpq.elim
  | inr s =>
      cases q with
      | inl y => exact hpq
      | inr t => exact a.monotone hpq

/-- The composite `ι ∘ r`, the "collapse the cylinder onto its base" map. -/
def cylCollapse := fun p => cylIn a (cylRetr a p)

theorem cylCollapse_monotone : Monotone (cylCollapse a) :=
  (cylIn_monotone a).comp (cylRetr_monotone a)

/-- The identity lies below the collapse: this is what makes the prism operator a chain
homotopy between them. -/
theorem le_cylIn_cylRetr p : p ≤ cylCollapse a p := by
  cases p with
  | inl x => exact le_refl x
  | inr s => exact le_refl (a s)

end

instance cylP_partialOrder {X S : Type u} [PartialOrder X] [PartialOrder S]
    (a : S →o X) : PartialOrder (CylP a) :=
  { (inferInstance : Preorder (CylP a)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · exact False.elim hpq
      · exact False.elim hqp
      · exact congrArg Sum.inr (le_antisymm hpq hqp) }

instance coneAdj_partialOrder {P T : Type u} [PartialOrder P] (S : T → P → Prop) :
    PartialOrder (ConeAdj S) :=
  { (inferInstance : Preorder (ConeAdj S)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · exact False.elim hqp
      · exact False.elim hpq
      · exact congrArg Sum.inr hpq }

section
variable {P Q : Type u} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) (c : Q)
  (hc : ∀ x, c ≤ f x)

/-! Explicit finite cellular cone fillings, rather than unspecified null-homotopy witnesses. -/

def coneRadial (x : P) : (orderCx Q).E := ⟨(c, f x), hc x⟩

def coneEdgeTriangle (e : (orderCx P).E) : (orderCx Q).F :=
  ⟨(c, f e.1.1, f e.1.2), hc _, hf e.2⟩

def coneEdgeChain :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single (coneEdgeTriangle f hf c hc e) (1 : ℤ)

variable {o : Q} (k : UV (orderCx Q) o) (hk : endV k = c)

/-! Actual reference vertices for lifting the explicit cone fan. -/

def coneCoverReference a :=
  extend (coneRadial f c hc a, true) k

include hk

omit [Preorder P] in
theorem coneCoverReference_end a :
    endV (coneCoverReference f c hc k a) = f a :=
  endV_extend hk

/-- The actual surface edge connects the reference vertices in the lifted cone fan. -/
theorem coneCoverReference_edge e :
    extend ((orderCxMap f hf).onE e, true) (coneCoverReference f c hc k e.1.1) =
      coneCoverReference f c hc k e.1.2 := by
  let t := coneEdgeTriangle f hf c hc e
  have ht := hk
  have hloop := extendList_att (f := t) ht
  change extend (coneRadial f c hc e.1.2, false)
    (extend ((orderCxMap f hf).onE e, true)
      (coneCoverReference f c hc k e.1.1)) = k at hloop
  have hsrc : endV (coneCoverReference f c hc k e.1.1) =
      germSrc (orderCx Q).src (orderCx Q).tgt ((orderCxMap f hf).onE e, true) := by
    rw [coneCoverReference_end f c hc k hk]
    rfl
  have hend :=
    endV_extend hsrc
  have h := congrArg (extend (coneRadial f c hc e.1.2, true)) hloop
  have hcancel := extend_revGerm (eb := (coneRadial f c hc e.1.2, false)) hend
  erw [hcancel] at h
  exact h

def coneCoverRadialEdge (a : P) : (uCover (orderCx Q) o).E :=
  ⟨(k, coneRadial f c hc a), hk⟩

def coneCoverSurfaceEdge (e : (orderCx P).E) : (uCover (orderCx Q) o).E :=
  ⟨(coneCoverReference f c hc k e.1.1, (orderCxMap f hf).onE e), by
    rw [coneCoverReference_end f c hc k hk]
    rfl⟩

def coneCoverFace (e : (orderCx P).E) : (uCover (orderCx Q) o).F :=
  ⟨(k, coneEdgeTriangle f hf c hc e), hk⟩

/-- The lifted cone triangle has the two radial edges and the actual surface edge as boundary. -/
theorem coneCoverFace_att e :
    uAtt (coneCoverFace f hf c hc k hk e) =
      [(coneCoverRadialEdge f c hc k hk e.1.1, true),
       (coneCoverSurfaceEdge f hf c hc k hk e, true),
       (coneCoverRadialEdge f c hc k hk e.1.2, false)] := by
  have hs : endV (coneCoverReference f c hc k e.1.1) =
      germSrc (orderCx Q).src (orderCx Q).tgt ((orderCxMap f hf).onE e, true) := by
    rw [coneCoverReference_end f c hc k hk]
    rfl
  have hb : endV (coneCoverReference f c hc k e.1.2) =
      germSrc (orderCx Q).src (orderCx Q).tgt (coneRadial f c hc e.1.2, false) :=
    coneCoverReference_end f c hc k hk _
  have he := coneCoverReference_edge f hf c hc k hk e
  have hcancel := extend_revGerm (eb := (coneRadial f c hc e.1.2, true)) hk
  change extend (coneRadial f c hc e.1.2, false)
    (coneCoverReference f c hc k e.1.2) = k at hcancel
  change uLiftPath [(coneRadial f c hc e.1.1, true),
    ((orderCxMap f hf).onE e, true), (coneRadial f c hc e.1.2, false)] k = _
  rw [uLiftPath_cons]
  erw [uLiftPath_cons, he, uLiftPath_cons hb, uLiftPath_nil]
  simp only [Comb.liftGerm, hcancel]
  rfl

/-- Exact cellular boundary of the actual lifted cone triangle. -/
theorem coneCoverFace_boundary e :
    bdry2 (uCover (orderCx Q) o) (Finsupp.single (coneCoverFace f hf c hc k hk e) 1) =
      Finsupp.single (coneCoverSurfaceEdge f hf c hc k hk e) 1 +
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.1) 1 -
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.2) 1 := by
  rw [bdry2_single, one_smul]
  change pathChain (uAtt (coneCoverFace f hf c hc k hk e)) = _
  rw [coneCoverFace_att]
  simp [pathChain_cons]
  abel

end

section
variable {P : Type u} [PartialOrder P]

/-- The reversed actual reflexive order edge is null-homotopic. -/
theorem htpy_ordNegSelf_nil (a : P) :
    Htpy (orderCx P) a a [ordNeg (le_refl a)] [] := by
  have h := htpy_revPath (isPath_ordPos (le_refl a)) (htpy_ordSelf_nil a)
  assumption

/-- Reflexive edge conjugation does not alter the actual based loop class. -/
theorem htpy_reflexive_conjugation {a : P} p
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx P) a a ([ordNeg (le_refl a)] ++ p ++ [ordPos (le_refl a)]) p := by
  have h1 := (htpy_ordNegSelf_nil a).congr_append (isPath_nil' a)
    (hp.append (isPath_ordPos (le_refl a)))
  have h2 := (htpy_ordSelf_nil a).congr_append hp (isPath_nil' a)
  have h1' : Htpy (orderCx P) a a
      ([ordNeg (le_refl a)] ++ p ++ [ordPos (le_refl a)]) (p ++ [ordPos (le_refl a)]) := by
    assumption
  have h2' : Htpy (orderCx P) a a (p ++ [ordPos (le_refl a)]) p := by
    simp_all
  exact h1'.trans h2'

/-- Order-homotopic actual maps agreeing at the basepoint induce homotopic based loops. -/
theorem htpy_loop_mapPath_le_fixed {Q : Type u} [PartialOrder Q]
    {f g : P → Q} hf hg (hfg : ∀ x, f x ≤ g x)
    {a : P} (hfix : f a = g a) p
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx Q) (f a) (f a) (mapPath (orderCxMap f hf) p)
      (mapPath (orderCxMap g hg) p) := by
  have hn := htpy_loop_mapPath_le hf hg hfg hp
  have he : (⟨(f a, g a), hfg a⟩ : OrdEdge Q) = ⟨(f a, f a), le_refl (f a)⟩ :=
    Subtype.ext (Prod.ext rfl hfix.symm)
  change Htpy (orderCx Q) (g a) (g a) (mapPath (orderCxMap g hg) p)
    ([(⟨(f a, g a), hfg a⟩, false)] ++ mapPath (orderCxMap f hf) p ++
      [(⟨(f a, g a), hfg a⟩, true)]) at hn
  rw [he, ← hfix] at hn
  exact (hn.trans (htpy_reflexive_conjugation _ (isPath_mapPath (orderCxMap f hf) hp))).symm

end

section
variable {X S : Type u} [PartialOrder X] [PartialOrder S] (a : S →o X)

/-- Every actual based cylinder loop is homotopic to its retraction onto the base. -/
theorem cylinder_loop_retraction x
    p
    (hp : IsPath (orderCx (CylP a)).src (orderCx (CylP a)).tgt p (cylIn a x) (cylIn a x)) :
    Htpy (orderCx (CylP a)) (cylIn a x) (cylIn a x) p
      (mapPath (orderCxMap (cylIn a) (cylIn_monotone a))
        (mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p)) := by
  have h := htpy_loop_mapPath_le_fixed monotone_id (cylCollapse_monotone a)
    (le_cylIn_cylRetr a) rfl p hp
  simp_all [mapPath, List.map_cons, List.map_map, Function.comp_def, orderCxMap, cylCollapse, cylIn, cylRetr, id]

/-- The actual base inclusion surjects onto the cylinder fundamental group. -/
theorem cylinder_pi1_surjective x :
    Function.Surjective (pi1Map (orderCxMap (cylIn a) (cylIn_monotone a)) x) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    refine ⟨Pi1.mk ⟨mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p.val,
      isPath_mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p.property⟩,
      Quotient.sound ?_⟩
    exact (cylinder_loop_retraction a x p.val p.property).symm

end

/-- A null loop obtained by closing a path with a reverse path proves the two paths homotopic. -/
theorem htpy_of_append_rev_null {X : Complex2} {a b : X.V}
    {p q : List (X.E × Bool)} (hp : IsPath X.src X.tgt p a b)
    (hq : IsPath X.src X.tgt q a b) (h : Htpy X a a (p ++ revPath q) []) :
    Htpy X a b p q := by
  have hc := (htpy_revPath_append hq).congr_append hp (show IsPath X.src X.tgt [] b b from rfl)
  have hh := h.congr_append (show IsPath X.src X.tgt [] a a from rfl) hq
  have hc' : Htpy X a b ((p ++ revPath q) ++ q) p := by
    simp_all
  have hh' : Htpy X a b ((p ++ revPath q) ++ q) q := by
    assumption
  exact hc'.symm.trans hh'

/-- Every actual path below a fixed apex is homotopic to the two-edge path through that apex. -/
theorem htpy_path_through_upper_bound {P : Type u} [Preorder P]
    d {a b : P} (ha : a ≤ d) (hb : b ≤ d)
    {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hs : PathIn (fun x => x ≤ d) p) :
    Htpy (orderCx P) a b p [ordPos ha, ordNeg hb] := by
  have hq : IsPath (orderCx P).src (orderCx P).tgt [ordPos ha, ordNeg hb] a b :=
    ⟨rfl, rfl, rfl⟩
  have hqs : PathIn (fun x => x ≤ d) [ordPos ha, ordNeg hb] :=
    pathIn_cons ⟨ha, le_refl d⟩ (pathIn_cons ⟨hb, le_refl d⟩ (pathIn_nil _))
  apply htpy_of_append_rev_null hp hq
  exact htpy_nil_of_pathIn_le d ha (hp.append (isPath_revPath hq))
    (pathIn_append hs (pathIn_revPath hqs))

section
variable {P : Type} [PartialOrder P]

/-! Constructed loop representatives under the first elementary collapse deletion. -/

/-- Every loop based in `B` has a representative in `B` under an increasing order map
from `C` to `B`. The connecting germs at its base are included explicitly. -/
theorem loop_representative_of_monotone_map {C B : P → Prop}
    (hBC : ∀ x, B x → C x) (r : {x : P // C x} → P) (hr : Monotone r)
    (hrB : ∀ x, B (r x)) (hle : ∀ x, x.1 ≤ r x)
    {a : P} {p : List ((orderCx P).E × Bool)} (ha : B a)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) (hC : PathIn C p) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a a ∧ PathIn B l ∧
      Htpy (orderCx P) a a p l := by
  let aC : {x : P // C x} := ⟨a, hBC a ha⟩
  let l := mapPath (orderCxMap r hr) (liftPathIn p hC)
  have hl :=
    isPath_mapPath (orderCxMap r hr) (isPath_liftPathIn p hC aC.2 aC.2 hp)
  have hlB : PathIn B l := by
    intro e he
    obtain ⟨eb, _, rfl⟩ := List.mem_map.mp he
    exact ⟨hrB eb.1.1.1, hrB eb.1.1.2⟩
  let e := [ordPos (hle aC)]
  let en := [ordNeg (hle aC)]
  have he : IsPath (orderCx P).src (orderCx P).tgt e a (r aC) := isPath_ordPos _
  have hen : IsPath (orderCx P).src (orderCx P).tgt en (r aC) a := isPath_ordNeg _
  have heB : PathIn B e := pathIn_cons ⟨ha, hrB aC⟩ (pathIn_nil B)
  have henB : PathIn B en := pathIn_cons ⟨ha, hrB aC⟩ (pathIn_nil B)
  have hnat := htpy_mapPath_le (f := @Subtype.val P C) monotone_subtypeVal hr hle
    (liftPathIn p hC) (isPath_liftPathIn p hC aC.2 aC.2 hp)
  erw [mapPath_liftPathIn] at hnat
  have hpush := hnat.congr_append (show IsPath (orderCx P).src (orderCx P).tgt [] a a from rfl) hen
  have hkill := (htpy_ordPos_ordNeg (hle aC)).congr_append hp
    (show IsPath (orderCx P).src (orderCx P).tgt [] a a from rfl)
  refine ⟨e ++ l ++ en, (he.append hl).append hen,
    pathIn_append (pathIn_append heB hlB) henB, ?_⟩
  have hstrip : Htpy (orderCx P) a a p ((p ++ e) ++ en) := by
    simpa [e, en, List.append_assoc] using hkill.symm
  exact hstrip.trans (by simpa only [List.nil_append] using hpush)

/-- Deleting an actual free face preserves representatives of all loops based away from it. -/
theorem loop_representative_delete_free_face {C : P → Prop} {f t a : P}
    (ht : C t) (hft : f ≤ t) (hne : t ≠ f)
    (hunique : ∀ x, C x → f ≤ x → x ≠ f → x = t)
    {p : List ((orderCx P).E × Bool)} (ha : C a ∧ a ≠ f)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) (hC : PathIn C p) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a a ∧
      PathIn (fun x => C x ∧ x ≠ f) l ∧ Htpy (orderCx P) a a p l := by
  let r : {x : P // C x} → P := fun x => if x.1 = f then t else x.1
  have hr : Monotone r := by
    intro x y hxy
    by_cases hx : x.1 = f
    · by_cases hy : y.1 = f
      · simp [r, hx, hy]
      · have hyt := hunique y.1 y.2 (hx ▸ hxy) hy
        simp [r, hx, hyt]
    · by_cases hy : y.1 = f
      · have hxf : x.1 ≤ f := hy ▸ hxy
        simpa [r, hx, hy] using hxf.trans hft
      · simpa [r, hx, hy] using hxy
  apply loop_representative_of_monotone_map (fun _ h => h.1) r hr ?_ ?_ ha hp hC
  · intro x
    by_cases hx : x.1 = f
    · simpa [r, hx] using And.intro ht hne
    · simpa [r, hx] using And.intro x.2 hx
  · intro x
    by_cases hx : x.1 = f
    · simpa [r, hx] using hft
    · simp [r, hx]

end

open CategoryTheory
variable {P : Type u} [Preorder P] {C : Type v} [Groupoid.{w} C]

/-- A choice of arrows from a base object turns a groupoid-valued order functor
into a cocycle. The opposite group makes multiplication follow path order. -/
def orderFunctorCocycle (F : P ⥤ C) a
    (d : ∀ p : P, F.obj a ⟶ F.obj p) : OrdCocycle P (End (F.obj a))ᵐᵒᵖ where
  val p q := if h : p ≤ q then
    MulOpposite.op (d p ≫ F.map (homOfLE h) ≫ Groupoid.inv (d q)) else 1
  comp {p q r} hpq hqr := by
    simp only [dif_pos hpq, dif_pos hqr, dif_pos (hpq.trans hqr)]
    apply MulOpposite.unop_injective
    change (d p ≫ F.map (homOfLE hpq) ≫ Groupoid.inv (d q)) ≫
      (d q ≫ F.map (homOfLE hqr) ≫ Groupoid.inv (d r)) =
      d p ≫ F.map (homOfLE (hpq.trans hqr)) ≫ Groupoid.inv (d r)
    have hc : homOfLE (hpq.trans hqr) = homOfLE hpq ≫ homOfLE hqr := rfl
    rw [hc, F.map_comp]
    simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]

/-- Combinatorial simple connectivity makes the arrows to all vertices coherent
with every order morphism, in an arbitrary target groupoid. -/
theorem orderFunctor_exists_coherent_arrows (F : P ⥤ C) a
    (d : ∀ p : P, F.obj a ⟶ F.obj p)
    (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    ∃ k : ∀ p : P, F.obj a ⟶ F.obj p,
      ∀ {p q : P} h, k p ≫ F.map h = k q := by
  obtain ⟨k, _, hk⟩ := (orderFunctorCocycle F a d).exists_potential_of_simplyConnected
    hconn hsc a
  refine ⟨fun p => (k p).unop ≫ d p, ?_⟩
  intro p q h
  have he : homOfLE (leOfHom h) = h := Subsingleton.elim ..
  have h₁ := congrArg MulOpposite.unop (hk (leOfHom h))
  simp only [orderFunctorCocycle, dif_pos (leOfHom h), MulOpposite.unop_mul,
    MulOpposite.unop_op, End.mul_def, he] at h₁
  have h₂ := congrArg (fun e : End (F.obj a) => e ≫ d q) h₁
  simpa only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id, Category.comp_id] using h₂

end FiniteChains.Comb
