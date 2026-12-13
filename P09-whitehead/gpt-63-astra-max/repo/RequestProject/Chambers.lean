module

public import RequestProject.PresentationPoset
public import RequestProject.Substitution

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.Davis

open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-! ### The complex `Z` of modified chambers, as an explicit poset -/

/-- The nonempty simplices of `L`, ordered by inclusion: the domain of the attaching map.  The
attaching map is **not** required to be defined on the empty simplex: the cone point of a
chamber is exactly what is removed.

The domain consists of the nonempty **simplices** of `L` and not of all nonempty finite sets of
vertices: the order complex of the latter poset is a cone (any finite family of finite sets has
an upper bound, namely their union), so an attaching map defined on it would be null-homotopic
on every loop of the boundary of a chamber and could never realise a nontrivial attaching word.
This is `FiniteChains.Davis.pi1_trivial_of_directed_domain` in
`RequestProject/ChamberAttachingTrivial.lean`. -/
abbrev NeSpx A := {σ : Finset V // σ.Nonempty ∧ IsSimplex A σ}

/-- A cell of the model is a **marked apex** if it is the apex `{w}` of a chamber that is to be
modified. -/
def IsMarkedApex (M : CayGroup A → Prop) (p : Sph A) := p.spx = ∅ ∧ M p.rep

/-- The cells of the model that are retained: everything but the marked apexes. -/
def Zold (A : CommRel V) (M : CayGroup A → Prop) := {p : Sph A // ¬ IsMarkedApex M p}

/-- The adjoined copies of the base poset, one for each marked chamber. -/
def Znew (A : CommRel V) (M : CayGroup A → Prop) (X : Type u) :=
  {w : CayGroup A // M w} × X

/-- **The poset `Z` of modified chambers.** -/
def Zpos (A : CommRel V) X [Preorder X] (M : CayGroup A → Prop)
    (_att : NeSpx A →o X) :=
  Zold A M ⊕ Znew A M X

variable {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-- The old cells of `Z`. -/
def zOld p (hp : ¬ IsMarkedApex M p) : Zpos A X M att := Sum.inl ⟨p, hp⟩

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
theorem spx_nonempty_of_marked {w : CayGroup A} (hw : M w) {p : Sph A}
    (hp : ¬ IsMarkedApex M p) (hpw : InChamber w p) : p.spx.Nonempty := by
  rcases Finset.eq_empty_or_nonempty p.spx with hemp | hne
  · refine absurd ?_ hp
    refine ⟨hemp, ?_⟩
    have h1 : p.rep⁻¹ * w ∈ specialSub A (p.spx : Set V) := hpw
    rw [hemp, Finset.coe_empty, specialSub_empty, Subgroup.mem_bot] at h1
    simp_all [inv_mul_eq_one.1 h1]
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
          erw [← hz]
          exact h.1
      | inr wy =>
          show wy.1.1 = w
          rw [← hz, h.1]

/-- Every element of `Z` lies in a chamber. -/
theorem exists_inZChamber (z : Zpos A X M att) : ∃ w : CayGroup A, InZChamber w z := by
  cases z with
  | inl p => exact ⟨p.1.rep, inChamber_rep p.1⟩
  | inr wx => exact ⟨wx.1.1, rfl⟩

/-! ### Intersections of chambers -/

/-- **A new cell lies in only one chamber.** -/
theorem eq_of_inZChamber_new {w v : CayGroup A} {u : {w : CayGroup A // M w}} {x : X}
    (hw : InZChamber (att := att) w (zNew u x)) (hv : InZChamber (att := att) v (zNew u x)) :
    w = v := by
  rw [← hw, ← hv]

section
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
    (∃ v : CayGroup A, v ≠ w ∧ RACG.clen A v ≤ RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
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
    (∃ v : CayGroup A, RACG.clen A v < RACG.clen A w ∧ InZChamber v z) ↔ ZJSet w z := by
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

end

variable (M att) (w : CayGroup A)

/-! ### Collapsing the copies of the base -/
/-! ### The modified chamber is the mapping cylinder of `att` -/

/-- The modified chamber of `w`, as a subposet of `Z`. -/
abbrev ZChamber := {z : Zpos A X M att // InZChamber w z}

variable {M att w}

/-- The retraction of the modified chamber onto its copy of `X`: an old cell of type `σ` goes to
`att σ`, a new cell stays where it is. -/
def zChamberRetr (hw : M w) : ZChamber M att w → ZChamber M att w := fun z =>
  match z with
  | ⟨Sum.inl p, hp⟩ =>
      ⟨zNew ⟨w, hw⟩ (att ⟨p.1.spx, spx_nonempty_of_marked hw p.2 hp, p.1.isSimplex⟩), rfl⟩
  | ⟨Sum.inr wx, hwx⟩ => ⟨Sum.inr wx, hwx⟩

/-- The retraction lands in the copy of `X`. -/
theorem zChamberRetr_mem (hw : M w) z :
    ∃ x : X, (zChamberRetr hw z).1 = zNew (att := att) ⟨w, hw⟩ x := by
  rcases z with ⟨p | ⟨u, x⟩, hz⟩
  · aesop
  · refine ⟨x, ?_⟩
    show Sum.inr (u, x) = Sum.inr (⟨w, hw⟩, x)
    have hu : u = (⟨w, hw⟩ : {w : CayGroup A // M w}) := Subtype.ext hz
    rw [hu]

/-- **The retraction lies below the identity**: this is the mapping cylinder identity `i r ≤ id`
of the chosen orientation, and it turns the prism operator into a chain homotopy. -/
theorem zChamberRetr_le hw (z : ZChamber M att w) : zChamberRetr hw z ≤ z := by
  rcases z with ⟨p | wx, hz⟩
  · exact ⟨hz, spx_nonempty_of_marked hw p.2 hz, le_refl _⟩
  · exact ⟨rfl, le_refl _⟩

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

end FiniteChains.Davis

namespace FiniteChains.RACG

/-! ### Which complex is compared with which: the levels of the two models -/

open RACG Mirror Comb in
variable {V : Type u} [DecidableEq V] [Fintype V] (A : CommRel V) in
/-- **The parity map is onto the vertices of `C(L)`.** -/
theorem phi_surjective : Function.Surjective (phi A) := by
  intro t
  refine ⟨cword A (Finset.univ.filter fun s : V => t s = 1).toList, ?_⟩
  rw [phi_cword]
  funext v
  have hcount : (Finset.univ.filter fun s : V => t s = 1).toList.count v =
      if t v = 1 then 1 else 0 := by
    by_cases h : t v = 1
    · simp [if_pos, List.count_eq_one_of_mem (Finset.nodup_toList _), h]
    · rw [if_neg h]
      refine List.count_eq_zero_of_not_mem ?_
      simp [h]
  rw [parList, hcount]
  by_cases h : t v = 1
  · simp [h]
  · have : t v = 0 := by
      revert h
      generalize t v = a
      revert a
      decide
    simp [this]

variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! ### The parity map on a special subgroup of a simplex -/

/-- An element of the special subgroup `W_T` has trivial parity outside `T`. -/
theorem phi_eq_zero_of_mem_specialSub {T : Set V} {u : CayGroup A} (hu : u ∈ specialSub A T)
    {v : V} (hv : v ∉ T) : phi A u v = 0 := by
  obtain ⟨l, hl, rfl⟩ := exists_cword_of_mem_specialSub A hu
  rw [phi_cword]
  have := List.count_eq_zero_of_not_mem fun hmem => hv (hl v hmem)
  simp_all [parList]

/-- An element of `W_T` with trivial parity is trivial. -/
theorem eq_one_of_mem_specialSub_of_phi_eq_zero {T : Set V} (hT : Commuting A T)
    {u : CayGroup A} (hu : u ∈ specialSub A T) (hphi : phi A u = 0) : u = 1 := by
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
theorem exists_mem_specialSub_phi_eq (T : Finset V) t
    (ht : ∀ v : V, v ∉ T → t v = 0) :
    ∃ u : CayGroup A, u ∈ specialSub A T ∧ phi A u = t := by
  set l : List V := (T.filter fun v : V => t v = 1).toList with hldef
  have hlmem : ∀ a ∈ l, a ∈ T := by
    intro a ha
    rw [hldef, Finset.mem_toList, Finset.mem_filter] at ha
    exact ha.1
  refine ⟨cword A l, cword_mem_specialSub A hlmem, ?_⟩
  rw [phi_cword]
  funext v
  have hcount : l.count v = if v ∈ T ∧ t v = 1 then 1 else 0 := by
    by_cases h : v ∈ T ∧ t v = 1
    · rw [if_pos h]
      refine List.count_eq_one_of_mem (Finset.nodup_toList _) ?_
      rw [hldef, Finset.mem_toList, Finset.mem_filter]
      exact h
    · rw [if_neg h]
      refine List.count_eq_zero_of_not_mem ?_
      rw [hldef, Finset.mem_toList, Finset.mem_filter]
      exact h
  rw [parList, hcount]
  by_cases h : v ∈ T ∧ t v = 1
  · rw [if_pos h, h.2, Nat.cast_one]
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

end FiniteChains.RACG

namespace FiniteChains.Davis

section

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-! ### The quotient `Q = Z/Γ` of the complex of modified chambers -/
/-! ### The marking by `Γ` -/

/-- The marked chambers of the article: those indexed by `Γ = ker(W → (ℤ/2)^S)`. -/
def IsGamma (A : CommRel V) w := phi A w = 0

theorem isGamma_one : IsGamma A 1 := rfl

/-! ### The cubes of `C(L)` -/

/-- **A closed cube of `C(L)`**: a simplex `T` of `L` (the directions in which the cube is not
degenerate) together with the signs of the remaining coordinates; the signs on `T` are
normalised to zero. -/
structure QCube (A : CommRel V) : Type u where
  /-- The set of directions of the cube: a simplex of `L`. -/
  spx : Finset V
  /-- The fixed signs of the cube. -/
  sgn : V → ZMod 2
  /-- The directions form a simplex of `L`. -/
  isSimplex : IsSimplex A spx
  /-- The signs in the directions of the cube are normalised to zero. -/
  sgn_eq_zero : ∀ v ∈ spx, sgn v = 0

/-- Two cubes with the same directions and the same signs outside them are equal. -/
theorem QCube.ext' {c d : QCube A} (hs : c.spx = d.spx)
    (hv : ∀ v, v ∉ d.spx → c.sgn v = d.sgn v) : c = d := by
  have hsgn : c.sgn = d.sgn := by
    grind [c.sgn_eq_zero, d.sgn_eq_zero]
  obtain ⟨s, e, h1, h2⟩ := c
  simp_all

/-- **The face order of the cubes**: a face has fewer directions and agrees with the signs of
the bigger cube outside it. -/
instance : PartialOrder (QCube A) where
  le c d := c.spx ⊆ d.spx ∧ ∀ v, v ∉ d.spx → c.sgn v = d.sgn v
  le_refl c := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  le_trans c d e hcd hde :=
    ⟨hcd.1.trans hde.1, fun v hv =>
      (hcd.2 v fun h => hv (hde.1 h)).trans (hde.2 v hv)⟩
  le_antisymm c d hcd hdc :=
    QCube.ext' (Finset.Subset.antisymm hcd.1 hdc.1) hcd.2

/-! ### The quotient poset -/

/-- The cubes of `C(L)` other than the all-positive vertex: the vertex `(∅,0)` is removed and
replaced by the copy of the base poset. -/
def QOld (A : CommRel V) := {c : QCube A // ¬ (c.spx = ∅ ∧ c.sgn = 0)}

/-- **The quotient poset `Q = Z/Γ`**: the retained cubes of `C(L)` together with one copy of the
base poset `X`, glued along the same attaching map as in `Z`. -/
def Qpos (A : CommRel V) X [Preorder X] (_att : NeSpx A →o X) : Type u :=
  QOld A ⊕ X

variable {att : NeSpx A →o X}

/-- A retained cube of `Q`. -/
def qOld (c : QCube A) (hc : ¬ (c.spx = ∅ ∧ c.sgn = 0)) : Qpos A X att := Sum.inl ⟨c, hc⟩

/-- An element of the copy of the base poset in `Q`. -/
def qNew (x : X) : Qpos A X att := Sum.inr x

/-- The order of `Q`, the same mapping-cylinder orientation as in `Z`. -/
protected def Qle : Qpos A X att → Qpos A X att → Prop
  | Sum.inl c, Sum.inl d => c.1 ≤ d.1
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr x, Sum.inl d =>
      d.1.sgn = 0 ∧ ∃ h : d.1.spx.Nonempty, x ≤ att ⟨d.1.spx, h, d.1.isSimplex⟩
  | Sum.inr x, Sum.inr y => x ≤ y

instance qposPreorder : Preorder (Qpos A X att) where
  le := Davis.Qle
  le_refl q := by
    cases q with
    | inl c => exact le_refl c.1
    | inr x => exact le_refl x
  le_trans q q' q'' hqq' hq'q'' := by
    cases q with
    | inl c =>
        cases q' with
        | inl d =>
            cases q'' with
            | inl e => exact le_trans hqq' hq'q''
            | inr y => exact hq'q''.elim
        | inr y => exact hqq'.elim
    | inr x =>
        cases q' with
        | inl d =>
            cases q'' with
            | inl e =>
                obtain ⟨hne, hx⟩ := hqq'.2
                have hsgn : e.1.sgn = 0 := by
                  funext v
                  show e.1.sgn v = 0
                  by_cases hv : v ∈ e.1.spx
                  · exact e.1.sgn_eq_zero v hv
                  · have hd : d.1.sgn v = 0 := congrFun (show d.1.sgn = 0 from hqq'.1) v
                    rw [← hq'q''.2 v hv, hd]
                refine ⟨hsgn, Finset.Nonempty.mono hq'q''.1 hne, ?_⟩
                exact le_trans hx (att.monotone (show (⟨d.1.spx, hne, d.1.isSimplex⟩ : NeSpx A) ≤
                  ⟨e.1.spx, Finset.Nonempty.mono hq'q''.1 hne, e.1.isSimplex⟩ from hq'q''.1))
            | inr y => exact hq'q''.elim
        | inr y =>
            cases q'' with
            | inl e =>
                obtain ⟨hne, hy⟩ := hq'q''.2
                exact ⟨hq'q''.1, hne, le_trans hqq' hy⟩
            | inr z => exact le_trans hqq' hq'q''

/-- The inclusion of the copy of the base poset in `Q` is monotone. -/
theorem qNew_monotone : Monotone (qNew (att := att)) := fun _ _ h => h

/-! ### Parity of the representative of a spherical coset -/

/-- The parity of the representative of a spherical coset is well defined outside its type. -/
theorem phi_rep_eq_of_inChamber {x : CayGroup A} {p : Sph A} (h : InChamber x p) {v : V}
    (hv : v ∉ p.spx) : phi A p.rep v = phi A x v := by
  have hmul : phi A x = phi A p.rep + phi A (p.rep⁻¹ * x) := by
    have := phi_mul A p.rep (p.rep⁻¹ * x)
    simpa
  have hzero :=
    phi_eq_zero_of_mem_specialSub A h (by assumption)
  simp_all

/-- `p ≤ q` puts the representative of `p` in the coset of `q`. -/
theorem inChamber_rep_of_le {p q : Sph A} (h : p ≤ q) : InChamber p.rep q := Subgroup.inv_mem _ h.2

/-- **Two cells of one chamber with the same type coincide.** -/
theorem eq_of_inChamber_spx_eq {x : CayGroup A} {r r' : Sph A} (hr : InChamber x r)
    (hr' : InChamber x r') (hs : r.spx = r'.spx) : r = r' := by
  have hT := commuting_of_isSimplex r.isSimplex
  have huniq := existsUnique_shortest_coset A hT x
  refine Sph.ext' (huniq.unique ?_ ?_) hs
  · refine ⟨?_, fun s hs' => r.no_rdesc s (Finset.mem_coe.1 hs')⟩
    have := Subgroup.inv_mem _ hr
    rwa [mul_inv_rev, inv_inv] at this
  · refine ⟨?_, fun s hs' => r'.no_rdesc s (Finset.mem_coe.1 (by rw [← hs]; exact hs'))⟩
    have := Subgroup.inv_mem _ hr'
    rw [mul_inv_rev, inv_inv] at this
    rw [show r.spx = r'.spx by rw [hs]]
    exact this

/-! ### The projection -/

/-- The signs of the cube under a spherical coset. -/
def qProjSgn (p : Sph A) :=
  fun v => if v ∈ p.spx then 0 else phi A p.rep v

/-- **The cube under a spherical coset**: `w W_T ↦ (T, phi w |_{S∖T})`. -/
def qProjCube (p : Sph A) : QCube A where
  spx := p.spx
  sgn := qProjSgn p
  isSimplex := p.isSimplex
  sgn_eq_zero v hv := by simp_all [qProjSgn]

theorem qProjCube_sgn_of_not_mem {p : Sph A} {v : V} (hv : v ∉ p.spx) :
    (qProjCube p).sgn v = phi A p.rep v := by simp_all [qProjCube, qProjSgn]

/-- The formula for the cube under a spherical coset is independent of the representative. -/
theorem qProjCube_eq_iff {p : Sph A} {c : QCube A} :
    qProjCube p = c ↔ p.spx = c.spx ∧ ∀ v, v ∉ c.spx → phi A p.rep v = c.sgn v := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun v hv => (qProjCube_sgn_of_not_mem hv).symm⟩
  · rintro ⟨hs, hv⟩
    refine QCube.ext' hs fun v hvc => ?_
    rw [qProjCube_sgn_of_not_mem (show v ∉ p.spx by simp_all)]
    exact hv v hvc

/-- A cell whose cube is retained is not a marked apex. -/
theorem not_isMarkedApex_of_qProjCube_eq {r : Sph A} {c : QCube A}
    (hc : ¬ (c.spx = ∅ ∧ c.sgn = 0)) (h : qProjCube r = c) :
    ¬ IsMarkedApex (IsGamma A) r := by
  rintro ⟨hemp, hrep⟩
  refine hc ⟨by rw [← h]; exact hemp, ?_⟩
  funext v
  show c.sgn v = 0
  have hv : v ∉ r.spx := by rw [show r.spx = ∅ from hemp]; simp
  rw [← h, qProjCube_sgn_of_not_mem hv]
  exact congrFun (show phi A r.rep = 0 from hrep) v

theorem not_vplus_qProjCube {p : Sph A} (hp : ¬ IsMarkedApex (IsGamma A) p) :
    ¬ ((qProjCube p).spx = ∅ ∧ (qProjCube p).sgn = 0) := by
  rintro ⟨hemp, hsgn⟩
  refine hp ⟨hemp, ?_⟩
  funext v
  show phi A p.rep v = 0
  have hv : v ∉ p.spx := by rw [show p.spx = ∅ from hemp]; simp
  rw [← qProjCube_sgn_of_not_mem hv]
  exact congrFun hsgn v

/-- **The projection `Z → Q`.** -/
def zProj : Zpos A X (IsGamma A) att → Qpos A X att
  | Sum.inl p => qOld (qProjCube p.1) (not_vplus_qProjCube p.2)
  | Sum.inr wx => qNew wx.2

@[simp] theorem zProj_zNew w x :
    zProj (att := att) (zNew w x) = qNew x := rfl

/-- **The projection is monotone.** -/
theorem zProj_monotone : Monotone (zProj (att := att)) := by
  rintro (p | ⟨u, x⟩) (q | ⟨v, y⟩) h
  · refine ⟨h.1, fun w hw => ?_⟩
    have hwp := fun hc => hw (h.1 hc)
    rw [qProjCube_sgn_of_not_mem hwp, qProjCube_sgn_of_not_mem hw]
    exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm
  · exact h.elim
  · obtain ⟨hne, hx⟩ := h.2
    refine ⟨?_, hne, hx⟩
    funext w
    show (qProjCube q.1).sgn w = 0
    by_cases hw : w ∈ q.1.spx
    · exact (qProjCube q.1).sgn_eq_zero w hw
    · rw [qProjCube_sgn_of_not_mem hw, phi_rep_eq_of_inChamber h.1 hw]
      exact congrFun (show phi A u.1 = 0 from u.2) w
  · exact h.2

variable [Fintype V]

/-! ### Surjectivity -/

/-- **Every cube of the quotient is the image of a cell of `Z`.** -/
theorem exists_zOld_qProjCube c :
    ∃ p : Sph A, qProjCube p = c := by
  obtain ⟨w, hw⟩ := phi_surjective A c.sgn
  refine ⟨chamberPt w c.isSimplex, ?_⟩
  rw [qProjCube_eq_iff]
  refine ⟨rfl, fun v hv => ?_⟩
  rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) (by assumption), hw]

/-- **The projection is onto.** -/
theorem zProj_surjective : Function.Surjective (zProj (att := att)) := by
  rintro (⟨c, hc⟩ | x)
  · obtain ⟨p, hp⟩ := exists_zOld_qProjCube c
    refine ⟨zOld p (not_isMarkedApex_of_qProjCube_eq hc hp), ?_⟩
    exact congrArg Sum.inl (Subtype.ext hp)
  · exact ⟨zNew ⟨1, isGamma_one⟩ x, rfl⟩

end

/-! The chamber group injection in the genuine, nondegenerate simplicial model. -/

open RACG Comb in
variable {V X : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} [PartialOrder X]
  {att : NeSpx A →o X} in
instance qposPartialOrder : PartialOrder (Qpos A X att) where
  toPreorder := qposPreorder
  le_antisymm s t hst hts := by
    cases s with
    | inl c =>
      cases t with
      | inl d => exact congrArg Sum.inl (Subtype.ext (le_antisymm hst hts))
      | inr y => exact hst.elim
    | inr x =>
      cases t with
      | inl d => exact hts.elim
      | inr y => exact congrArg Sum.inr (le_antisymm hst hts)

/-! ### When a copy of the base splits off the fundamental group of `Z` -/

open RACG Mirror Comb in
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]
  {M : CayGroup A → Prop} {att : NeSpx A →o X} (attExt : Finset V →o X) in
/-- The inclusion of a copy of the base is monotone. -/
theorem zNew_monotone w :
    Monotone (zNew (M := M) (att := att) w) :=
  fun _ _ h => ⟨rfl, h⟩

section

open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u}

section
variable [Preorder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}

/-! ### Chains of the complex `Z` of modified chambers: only the copies of the base survive -/

/-- **The base subcomplex of `Z`**: the union of the adjoined copies of the base poset. -/
def InZBase : Zpos A X M att → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-! ### Ordinary chambers -/

omit [Fintype V] in
theorem not_isMarkedApex_apex {w : CayGroup A} (hw : ¬ M w) :
    ¬ IsMarkedApex M (chamberPt w isSimplex_empty) := by
  rintro ⟨-, h⟩ <;> simp_all [chamberPt_empty_rep]

/-- The apex of an unmarked chamber, as a cell of `Z`. -/
def zApex {w : CayGroup A} (hw : ¬ M w) : Zpos A X M att :=
  zOld (chamberPt w isSimplex_empty) (not_isMarkedApex_apex hw)

section

omit [Fintype V]

theorem inZChamber_zApex {w : CayGroup A} (hw : ¬ M w) :
    InZChamber w (zApex (att := att) hw) :=
  chamberPt_inChamber w isSimplex_empty

/-- The apex is the least cell of an unmarked chamber. -/
theorem zApex_le {w : CayGroup A} (hw : ¬ M w) {z : Zpos A X M att} (hz : InZChamber w z) :
    zApex hw ≤ z := by
  cases z with
  | inl p =>
      exact le_of_inChamber (chamberPt_inChamber w isSimplex_empty) hz
        (Finset.empty_subset _)
  | inr wx =>
      exact absurd (hz ▸ wx.1.2) hw

end

/-! ### Modified chambers -/
/-! ### The attaching intersection -/

/-- The attaching subcomplex of the chamber of `w` inside `Z` is the attaching subcomplex of the
chamber `F_w` of the Davis poset. -/
def zJSetOrderIso w :
    {z : Zpos A X M att // ZJSet w z} ≃o ChamberInter A w where
  toFun z :=
    match z with
    | ⟨Sum.inl p, h⟩ => ⟨p.1, (jSet_iff.1 h).1, (jSet_iff.1 h).2⟩
    | ⟨Sum.inr _, h⟩ => h.elim
  invFun q :=
    ⟨zOld q.1 (by
        rintro ⟨hemp, -⟩ <;> grind),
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
def ZUpto n (z : Zpos A X M att) := ∃ y : CayGroup A, RACG.clen A y ≤ n ∧ InZChamber y z

/-! ### The whole complex -/

/-- The length of the chamber a cell of `Z` belongs to. -/
def zlen : Zpos A X M att → ℕ
  | Sum.inl p => RACG.clen A p.1.rep
  | Sum.inr wx => RACG.clen A wx.1.1

omit [Fintype V] in
theorem zUpto_zlen (z : Zpos A X M att) : ZUpto (zlen z) z := by
  cases z with
  | inl p => exact ⟨p.1.rep, le_refl _, inChamber_rep p.1⟩
  | inr wx => exact ⟨wx.1.1, le_refl _, rfl⟩

end

/-! Cellular two-cycle generation for the actual modified-chamber poset. -/

variable [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X} in
instance zposPartialOrder : PartialOrder (Zpos A X M att) where
  toPreorder := zposPreorder
  le_antisymm s t hst hts := by
    cases s with
    | inl p =>
      cases t with
      | inl q => exact congrArg Sum.inl (Subtype.ext (le_antisymm hst hts))
      | inr y => exact hst.elim
    | inr wx =>
      cases t with
      | inl p => exact hts.elim
      | inr vy => exact congrArg Sum.inr (Prod.ext hst.1 (le_antisymm hst.2 hts.2))

end

open RACG Mirror Comb PresModel BlockFamily

section
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-! ### The block of the article: its spine, its marked presentation, its loops and its fillings -/

/-- The retained cubes of `C(L)` form a poset: the face order of the cubes. -/
instance : PartialOrder (QOld A) := Subtype.partialOrder _

/-! ### The cut surface inside the block -/

/-- The cube `(σ, 0)` of a nonempty simplex `σ`: a cell of the cut surface, that is, of the part
of the block which is glued to the copy of the base. -/
def posQCube (σ : NeSpx A) : QOld A :=
  ⟨⟨σ.1, 0, σ.2.2, fun _ _ => rfl⟩, fun h => (Finset.nonempty_iff_ne_empty.mp σ.2.1) h.1⟩

omit [Fintype V] in
theorem posQCube_monotone : Monotone (posQCube (A := A)) := fun _ _ h => ⟨h, fun _ _ => rfl⟩

/-- The cut surface as a cellular map into the block. -/
def surfCx (A : CommRel V) : Hom (orderCx (NeSpx A)) (orderCx (QOld A)) :=
  orderCxMap posQCube posQCube_monotone

variable {X : Type u} [Preorder X] {att : NeSpx A →o X}

/-- The block inside the quotient `Q`: a retained cube is a cell of `Q`. -/
def qOldIncl (c : QOld A) : Qpos A X att := qOld c.1 c.2

omit [Fintype V] in
theorem qOldIncl_monotone : Monotone (qOldIncl (att := att)) := fun _ _ h => h

/-- The block as a cellular map into the quotient. -/
def blockCx (A : CommRel V) X [Preorder X] att :
    Hom (orderCx (QOld A)) (orderCx (Qpos A X att)) :=
  orderCxMap qOldIncl qOldIncl_monotone

omit [Fintype V] in
/-- **The defining relation of the cylinder**: the image of a cell of the cut surface under the
attaching map lies below that cell. -/
theorem qNew_att_le_qOldIncl σ :
    (qNew (att := att) (att σ)) ≤ qOldIncl (posQCube σ) :=
  ⟨rfl, σ.2.1, le_refl _⟩

end

/-! ### From a surface filling to the hypothesis `hfill` of the substitution -/
/-! ### Products of commutators -/

/-- The product of the commutators `[f x, f y]` over a list of pairs `(x, y)`. -/
def commWord {ι : Type*} {G : Type*} [Group G] (f : ι → G) (ps : List (ι × ι)) :=
  (ps.map fun p => f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹).prod

@[simp] theorem commWord_nil {ι : Type*} {G : Type*} [Group G] (f : ι → G) :
    commWord f [] = 1 := rfl

theorem commWord_cons {ι : Type*} {G : Type*} [Group G] (f : ι → G) p
    ps :
    commWord f (p :: ps) = (f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹) * commWord f ps := by
  simp [commWord]

/-- A homomorphism carries the product of commutators to the product of commutators of the
images. -/
theorem map_commWord {ι : Type*} {G H : Type*} [Group G] [Group H] (φ : G →* H) (f : ι → G)
    ps : φ (commWord f ps) = commWord (fun i => φ (f i)) ps := by
  induction ps <;> simp_all [commWord_cons]

theorem commWord_congr {ι : Type*} {G : Type*} [Group G] {f g : ι → G} (h : ∀ i, f i = g i)
    ps : commWord f ps = commWord g ps := by
  simp_all [commWord]

/-! ### Two general facts about normal closures -/

/-- A homomorphism carries a normal closure into any normal closure containing the images of the
generators. -/
theorem map_mem_normalClosure {G H : Type*} [Group G] [Group H] (φ : G →* H) {S : Set G}
    {N : Set H} (hS : ∀ g ∈ S, φ g ∈ Subgroup.normalClosure N) {x : G}
    (hx : x ∈ Subgroup.normalClosure S) : φ x ∈ Subgroup.normalClosure N := by
  have hle : Subgroup.normalClosure S ≤ (Subgroup.normalClosure N).comap φ :=
    Subgroup.normalClosure_le_normal fun g hg => hS g hg
  exact hle hx

end FiniteChains.Davis
