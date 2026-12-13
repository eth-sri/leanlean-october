module

public import RequestProject.Bundle02
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib
public import RequestProject.Bundle00
public import RequestProject.Bundle01
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace FiniteChains
namespace Davis

open RACG Mirror


variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]

/-! ### The marking by `Γ` -/

/-- The marked chambers of the article: those indexed by `Γ = ker(W → (ℤ/2)^S)`. -/
def IsGamma (A : CommRel V) (w : CayGroup A) : Prop := phi A w = 0

theorem isGamma_one : IsGamma A (1 : CayGroup A) := rfl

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
    funext v
    by_cases h : v ∈ d.spx
    · rw [c.sgn_eq_zero v (by rw [hs]; exact h), d.sgn_eq_zero v h]
    · exact hv v h
  obtain ⟨s, e, h1, h2⟩ := c
  simp_all

/-- **The face order of the cubes**: a face has fewer directions and agrees with the signs of
the bigger cube outside it. -/
instance : PartialOrder (QCube A) where
  le c d := c.spx ⊆ d.spx ∧ ∀ v, v ∉ d.spx → c.sgn v = d.sgn v
  le_refl c := ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
  le_trans c d e hcd hde :=
    ⟨hcd.1.trans hde.1, fun v hv =>
      (hcd.2 v (fun h => hv (hde.1 h))).trans (hde.2 v hv)⟩
  le_antisymm c d hcd hdc :=
    QCube.ext' (Finset.Subset.antisymm hcd.1 hdc.1) hcd.2

/-! ### The quotient poset -/

/-- The cubes of `C(L)` other than the all-positive vertex: the vertex `(∅,0)` is removed and
replaced by the copy of the base poset. -/
def QOld (A : CommRel V) : Type u := {c : QCube A // ¬ (c.spx = ∅ ∧ c.sgn = 0)}

/-- **The quotient poset `Q = Z/Γ`**: the retained cubes of `C(L)` together with one copy of the
base poset `X`, glued along the same attaching map as in `Z`. -/
def Qpos (A : CommRel V) (X : Type u) [Preorder X] (_att : NeSpx A →o X) : Type u :=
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
                  · have hd : d.1.sgn v = 0 := by
                      simpa using congrFun (show d.1.sgn = 0 from hqq'.1) v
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
theorem qNew_monotone : Monotone (qNew (A := A) (X := X) (att := att)) := fun _ _ h => h

/-! ### Parity of the representative of a spherical coset -/

/-- The parity of the representative of a spherical coset is well defined outside its type. -/
theorem phi_rep_eq_of_inChamber {x} {p} (h : InChamber x p) {v}
    (hv : v ∉ p.spx) : phi A p.rep v = phi A x v := by
  have hmul : phi A x = phi A p.rep + phi A (p.rep⁻¹ * x) := by grind [mul_inv_cancel_left, phi_mul]
  have hzero :=
    phi_eq_zero_of_mem_specialSub A h (by simpa using hv)
  simp_all

/-- `p ≤ q` puts the representative of `p` in the coset of `q`. -/
theorem inChamber_rep_of_le {p q : Sph A} (h : p ≤ q) : InChamber p.rep q := by
  have := Subgroup.inv_mem _ h.2
  rwa [mul_inv_rev, inv_inv] at this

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
    rw [show (r.spx : Set V) = (r'.spx : Set V) by rw [hs]]
    exact this

/-! ### The projection -/

/-- The signs of the cube under a spherical coset. -/
def qProjSgn (p : Sph A) : V → ZMod 2 :=
  fun v => if v ∈ p.spx then 0 else phi A p.rep v

/-- **The cube under a spherical coset**: `w W_T ↦ (T, phi w |_{S∖T})`. -/
def qProjCube (p : Sph A) : QCube A where
  spx := p.spx
  sgn := qProjSgn p
  isSimplex := p.isSimplex
  sgn_eq_zero v hv := by simp [qProjSgn, hv]


theorem qProjCube_sgn_of_not_mem {p} {v} (hv : v ∉ p.spx) :
    (qProjCube p).sgn v = phi A p.rep v := by simp [qProjCube, qProjSgn, hv]

/-- The formula for the cube under a spherical coset is independent of the representative. -/
theorem qProjCube_eq_iff {p : Sph A} {c : QCube A} :
    qProjCube p = c ↔ p.spx = c.spx ∧ ∀ v, v ∉ c.spx → phi A p.rep v = c.sgn v := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun v hv => (qProjCube_sgn_of_not_mem hv).symm⟩
  · rintro ⟨hs, hv⟩
    refine QCube.ext' hs (fun v hvc => ?_)
    rw [qProjCube_sgn_of_not_mem (show v ∉ p.spx by rw [hs]; exact hvc)]
    exact hv v hvc

/-- A cell whose cube is retained is not a marked apex. -/
theorem not_isMarkedApex_of_qProjCube_eq {r} {c}
    (hc : ¬ (c.spx = ∅ ∧ c.sgn = 0)) (h : qProjCube r = c) :
    ¬ IsMarkedApex (IsGamma A) r := by
  rintro ⟨hemp, hrep⟩
  refine hc ⟨by rw [← h]; exact hemp, ?_⟩
  funext v
  have hv : v ∉ r.spx := by rw [show r.spx = ∅ from hemp]; simp
  rw [← h, qProjCube_sgn_of_not_mem hv]
  simpa using congrFun (show phi A r.rep = 0 from hrep) v

theorem not_vplus_qProjCube {p} (hp : ¬ IsMarkedApex (IsGamma A) p) :
    ¬ ((qProjCube p).spx = ∅ ∧ (qProjCube p).sgn = 0) := by
  rintro ⟨hemp, hsgn⟩
  refine hp ⟨hemp, ?_⟩
  funext v
  have hv : v ∉ p.spx := by rw [show p.spx = ∅ from hemp]; simp
  rw [← qProjCube_sgn_of_not_mem hv]
  simp_all

/-- **The projection `Z → Q`.** -/
def zProj : Zpos A X (IsGamma A) att → Qpos A X att
  | Sum.inl p => qOld (qProjCube p.1) (not_vplus_qProjCube p.2)
  | Sum.inr wx => qNew wx.2

@[simp] theorem zProj_zNew w x :
    zProj (A := A) (att := att) (zNew w x) = qNew x := rfl

/-- **The projection is monotone.** -/
theorem zProj_monotone : Monotone (zProj (A := A) (X := X) (att := att)) := by
  rintro (p | ⟨u, x⟩) (q | ⟨v, y⟩) h
  · refine ⟨h.1, fun w hw => ?_⟩
    have hwp := fun hc => hw (h.1 hc)
    rw [qProjCube_sgn_of_not_mem hwp, qProjCube_sgn_of_not_mem hw]
    exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm
  · exact h.elim
  · obtain ⟨hne, hx⟩ := h.2
    refine ⟨?_, hne, hx⟩
    funext w
    by_cases hw : w ∈ q.1.spx
    · exact (qProjCube q.1).sgn_eq_zero w hw
    · rw [qProjCube_sgn_of_not_mem hw, phi_rep_eq_of_inChamber h.1 hw]
      simpa using congrFun (show phi A u.1 = 0 from u.2) w
  · exact h.2

/-! ### Surjectivity -/

section Surjective

variable [Fintype V]

/-- **Every cube of the quotient is the image of a cell of `Z`.** -/
theorem exists_zOld_qProjCube c :
    ∃ p : Sph A, qProjCube p = c := by
  obtain ⟨w, hw⟩ := phi_surjective A c.sgn
  refine ⟨chamberPt w c.isSimplex, ?_⟩
  rw [qProjCube_eq_iff]
  refine ⟨rfl, fun v hv => ?_⟩
  rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) (by simpa using hv), hw]

/-- **The projection is onto.** -/
theorem zProj_surjective : Function.Surjective (zProj (A := A) (X := X) (att := att)) := by
  rintro (⟨c, hc⟩ | x)
  · obtain ⟨p, hp⟩ := exists_zOld_qProjCube c
    refine ⟨zOld p (not_isMarkedApex_of_qProjCube_eq hc hp), ?_⟩
    exact congrArg Sum.inl (Subtype.ext hp)
  · exact ⟨zNew ⟨1, isGamma_one⟩ x, rfl⟩

end Surjective

/-! ### `Γ`-invariance and the fibres -/

variable {k : CayGroup A}

end Davis

namespace Davis

open RACG Mirror Comb


variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [Preorder X]
  {att : NeSpx A →o X}

/-! ### The unique element of `Γ` in a coset with vanishing outer signs -/

/-- **A coset whose signs outside its type vanish contains exactly one element of `Γ`.** -/
theorem existsUnique_isGamma_inChamber {p}
    (h : ∀ v, v ∉ p.spx → phi A p.rep v = 0) :
    ∃! g : CayGroup A, IsGamma A g ∧ InChamber g p := by
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then phi A p.rep v else 0) (fun v hv => by simp [hv])
  refine ⟨p.rep * u, ⟨?_, ?_⟩, ?_⟩
  · show phi A (p.rep * u) = 0
    funext v
    simp only [phi_mul, Pi.add_apply, Pi.zero_apply, hphiu]
    by_cases hv : v ∈ p.spx
    · grind
    · simp_all
  · show p.rep⁻¹ * (p.rep * u) ∈ specialSub A (p.spx : Set V)
    rw [inv_mul_cancel_left]
    exact hu
  · rintro g ⟨hg, hgp⟩
    have hmem : (p.rep * u)⁻¹ * g ∈ specialSub A (p.spx : Set V) := by
      have h1 : (p.rep * u)⁻¹ * g = u⁻¹ * (p.rep⁻¹ * g) := by group
      rw [h1]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hgp
    have hzero : phi A ((p.rep * u)⁻¹ * g) = 0 := by
      funext v
      have hpu : phi A (p.rep * u) = 0 := by
        funext w
        simp only [phi_mul, Pi.add_apply, Pi.zero_apply, hphiu]
        by_cases hw : w ∈ p.spx
        · grind
        · simp_all
      simp only [phi_mul, phi_inv, Pi.add_apply, Pi.zero_apply, hpu,
        show phi A g = 0 from hg]
      simp
    have := eq_one_of_mem_specialSub_of_phi_eq_zero A
      (commuting_of_isSimplex p.isSimplex) hmem hzero
    exact (inv_mul_eq_one.mp this).symm

/-! ### Unique lifts of the cofaces and the faces of an old cell -/

/-- **Unique lift of a coface of an old cell.** -/
theorem existsUnique_up_old {p : Sph A} {c : QCube A} (hle : qProjCube p ≤ c) :
    ∃! r : Sph A, p ≤ r ∧ qProjCube r = c := by
  refine ⟨chamberPt p.rep c.isSimplex, ⟨⟨hle.1, ?_⟩, ?_⟩, ?_⟩
  · have hin :=
      chamberPt_inChamber p.rep c.isSimplex
    have := Subgroup.inv_mem _ hin
    rw [mul_inv_rev, inv_inv] at this
    exact this
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    have hv' : v ∉ (chamberPt p.rep c.isSimplex).spx := by simpa using hv
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber p.rep c.isSimplex) hv']
    have hvp := fun hc => hv (hle.1 hc)
    rw [← qProjCube_sgn_of_not_mem hvp]
    exact hle.2 v hv
  · rintro r ⟨hpr, hrc⟩
    refine eq_of_inChamber_spx_eq (x := p.rep) (inChamber_rep_of_le hpr)
      (chamberPt_inChamber p.rep c.isSimplex) ?_
    rw [(qProjCube_eq_iff.1 hrc).1]
    rfl

/-- **Unique lift of a cube inside a chamber**: a cube of the quotient with vanishing signs has
exactly one lift in the chamber of a given element of `Γ`. -/
theorem existsUnique_up_inChamber {w : CayGroup A} (hw : IsGamma A w) {c : QCube A}
    (hsgn : c.sgn = 0) :
    ∃! r : Sph A, InChamber w r ∧ qProjCube r = c := by
  refine ⟨chamberPt w c.isSimplex, ⟨chamberPt_inChamber w c.isSimplex, ?_⟩, ?_⟩
  · rw [qProjCube_eq_iff]
    refine ⟨rfl, fun v hv => ?_⟩
    have hv' : v ∉ (chamberPt w c.isSimplex).spx := by simpa using hv
    rw [phi_rep_eq_of_inChamber (chamberPt_inChamber w c.isSimplex) hv', show phi A w v = 0 from by simpa using congrFun (show phi A w = 0 from hw) v]
    exact (congrFun hsgn v).symm
  · rintro r ⟨hwr, hrc⟩
    refine eq_of_inChamber_spx_eq (x := w) hwr (chamberPt_inChamber w c.isSimplex) ?_
    rw [(qProjCube_eq_iff.1 hrc).1]
    rfl

/-- **Unique lift of a face of an old cell.**  The face directions fix the element of `W_T`
modulo the special subgroup of the face, by the parity description of `W_T`. -/
theorem existsUnique_down_old {p} {c} (hle : c ≤ qProjCube p) :
    ∃! r : Sph A, r ≤ p ∧ qProjCube r = c := by
  have hout v (hv : v ∉ p.spx) : c.sgn v = phi A p.rep v := by rw [hle.2 v hv, qProjCube_sgn_of_not_mem hv]
  obtain ⟨u, hu, hphiu⟩ := exists_mem_specialSub_phi_eq A p.spx
    (fun v => if v ∈ p.spx then c.sgn v + phi A p.rep v else 0) (fun v hv => by simp [hv])
  let r := chamberPt (p.rep * u) c.isSimplex
  have hinr : InChamber (p.rep * u) r := chamberPt_inChamber _ _
  have hrc := qProjCube_eq_iff.2 ⟨rfl, fun v hv => by
    rw [phi_rep_eq_of_inChamber hinr hv]; simp only [phi_mul, Pi.add_apply, hphiu]
    by_cases hvT : v ∈ p.spx
    · rw [if_pos hvT, add_left_comm, zmod2_add_self, add_zero]
    · simp_all⟩
  have hrp : r ≤ p := ⟨hle.1, by
    rw [show r.rep⁻¹ * p.rep = (r.rep⁻¹ * (p.rep * u)) * u⁻¹ by group]
    exact Subgroup.mul_mem _ (specialSub_mono (by exact_mod_cast hle.1) hinr) (Subgroup.inv_mem _ hu)⟩
  refine ⟨r, ⟨hrp, hrc⟩, fun r' ⟨hr'p, hr'c⟩ => ?_⟩
  have hspx := (qProjCube_eq_iff.1 hr'c).1.symm
  let k := r.rep⁻¹ * r'.rep
  have hkT : k ∈ specialSub A (p.spx : Set V) := by
    rw [show k = (r.rep⁻¹ * p.rep) * (r'.rep⁻¹ * p.rep)⁻¹ by dsimp [k]; group]
    exact Subgroup.mul_mem _ hrp.2 (Subgroup.inv_mem _ hr'p.2)
  obtain ⟨k0, hk0U, hk0⟩ := exists_mem_specialSub_phi_eq A c.spx (phi A k) fun v hv => by
    simp [k, phi_mul, phi_inv, (qProjCube_eq_iff.1 hrc).2 v hv, (qProjCube_eq_iff.1 hr'c).2 v hv, zmod2_add_self]
  have hkk0 := phi_injOn_specialSub A (commuting_of_isSimplex p.isSimplex) hkT
    (specialSub_mono (by exact_mod_cast hle.1) hk0U) hk0.symm
  exact (eq_of_inChamber_spx_eq (x := r'.rep) (by aesop : InChamber r'.rep r) (inChamber_rep r') hspx).symm

/-! ### The projection is a covering of posets -/

/-- **Unique lifting of the cells above a cell of `Z`.** -/
theorem zProj_up z q
    (h : zProj z ≤ q) : ∃! b : Zpos A X (IsGamma A) att, z ≤ b ∧ zProj b = q := by
  cases z with
  | inl p =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨r, ⟨hpr, hrc⟩, huniq⟩ := existsUnique_up_old (p := p.1) (c := c) h
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hpr, ?_⟩, ?_⟩
          · aesop
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj (fun hcon => by cases hcon)
      | inr y => exact h.elim
  | inr wx =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨hsgn, hne, hx⟩ := h
          obtain ⟨r, ⟨hwr, hrc⟩, huniq⟩ :=
            existsUnique_up_inChamber (w := wx.1.1) wx.1.2 (c := c) hsgn
          have hspx := (qProjCube_eq_iff.1 hrc).1
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨⟨hwr, ?_⟩, ?_⟩, ?_⟩
          · simp_all
          · exact congrArg Sum.inl (Subtype.ext hrc)
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle.1, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj (fun hcon => by cases hcon)
      | inr y =>
          refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj (fun hcon => by cases hcon)
          · have hy := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext ?_ hy)
            exact hle.1.symm

/-- **Unique lifting of the cells below a cell of `Z`.** -/
theorem zProj_down z q
    (h : q ≤ zProj z) : ∃! b : Zpos A X (IsGamma A) att, b ≤ z ∧ zProj b = q := by
  cases z with
  | inl p =>
      cases q with
      | inl cc =>
          obtain ⟨c, hc⟩ := cc
          obtain ⟨r, ⟨hrp, hrc⟩, huniq⟩ := existsUnique_down_old (p := p.1) (c := c) h
          refine ⟨zOld r (not_isMarkedApex_of_qProjCube_eq hc hrc), ⟨hrp, ?_⟩, ?_⟩
          · aesop
          · rintro (r' | ⟨v, y⟩) ⟨hle, hproj⟩
            · have hr'c := congrArg Subtype.val (Sum.inl.inj hproj)
              have := huniq r'.1 ⟨hle, hr'c⟩
              exact congrArg Sum.inl (Subtype.ext this)
            · exact absurd hproj (fun hcon => by cases hcon)
      | inr y =>
          obtain ⟨hsgn, hne, hy⟩ := h
          have hzero : ∀ v, v ∉ p.1.spx → phi A p.1.rep v = 0 := by
            intro v hv
            rw [← qProjCube_sgn_of_not_mem hv]
            simpa using congrFun hsgn v
          obtain ⟨g, ⟨hg, hgp⟩, huniq⟩ := existsUnique_isGamma_inChamber hzero
          refine ⟨zNew ⟨g, hg⟩ y, ⟨⟨hgp, hne, hy⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj (fun hcon => by cases hcon)
          · have hy' := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) hy')
            exact huniq v.1 ⟨v.2, hle.1⟩
  | inr wx =>
      cases q with
      | inl cc => exact h.elim
      | inr y =>
          refine ⟨zNew wx.1 y, ⟨⟨rfl, h⟩, rfl⟩, ?_⟩
          rintro (r' | ⟨v, y'⟩) ⟨hle, hproj⟩
          · exact absurd hproj (fun hcon => by cases hcon)
          · have hy := Sum.inr.inj hproj
            refine congrArg Sum.inr (Prod.ext ?_ hy)
            exact hle.1

/-- **The projection `Z → Q` is a covering of posets.** -/
theorem zProj_isPosetCover :
    Comb.IsPosetCover (zProj (A := A) (X := X) (att := att)) where
  mono := zProj_monotone
  surj := zProj_surjective
  up := zProj_up
  down := zProj_down

/-- **The projection induces a combinatorial covering of the order complexes.** -/
theorem isCovering_orderCxMap_zProj :
    Comb.IsCovering (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone) :=
  Comb.isCovering_orderCxMap zProj_isPosetCover

/-! ### The copy of the base is injective in `π₁(Q)` -/

theorem mapPath_zProj_zNew w
    l :
    Comb.mapPath (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
        (Comb.mapPath (orderCxMap (zNew (A := A) (X := X) (M := IsGamma A) (att := att) w)
          (zNew_monotone w)) l)
      = Comb.mapPath (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [Comb.mapPath, List.map_cons] at ih ⊢
      rw [ih]
      congr 1

/-- The inclusion of the base in the quotient factors as the inclusion of a copy of the base in
`Z` followed by the covering projection. -/
theorem pi1Map_qNew_eq_comp w x :
    Comb.pi1Map (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) x
      = (Comb.pi1Map (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
          (zNew (A := A) (X := X) (M := IsGamma A) (att := att) w x)).comp
        (Comb.pi1Map (orderCxMap (zNew (A := A) (X := X) (M := IsGamma A) (att := att) w)
          (zNew_monotone w)) x) := by
  ext g
  induction g using Quotient.inductionOn with
  | h l =>
      refine Quotient.sound ?_
      show Comb.Htpy (orderCx (Qpos A X att)) (qNew (A := A) (att := att) x)
        (qNew (A := A) (att := att) x)
        (Comb.mapPath (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) l.1)
        (Comb.mapPath (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
          (Comb.mapPath (orderCxMap (zNew (A := A) (X := X) (M := IsGamma A) (att := att) w)
            (zNew_monotone w)) l.1))
      rw [mapPath_zProj_zNew w l.1]
      exact Comb.Htpy.refl _

/-- **The inclusion of the base poset in the quotient is injective on fundamental groups.**
The covering datum comes from the construction: `Z → Q` is the covering
`isCovering_orderCxMap_zProj`, and a copy of the base is injective in `π₁(Z)` by
`pi1Map_zNew_injective_uncond`. -/
theorem pi1Map_qNew_injective x :
    Function.Injective
      (Comb.pi1Map (orderCxMap (qNew (A := A) (X := X) (att := att)) qNew_monotone) x) := by
  rw [pi1Map_qNew_eq_comp ⟨1, isGamma_one⟩ x]
  exact pi1Map_zNew_covering_injective
    (orderCxMap (zProj (A := A) (X := X) (att := att)) zProj_monotone)
    isCovering_orderCxMap_zProj ⟨1, isGamma_one⟩ x

end Davis

def reducedSimplex n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Reinsert the first barycentric coordinate into reduced simplex coordinates. -/
def reducedSimplexToStandard n (x : reducedSimplex n) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (1 - ∑ i, x.val i) x.val,
    (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using sub_nonneg.mpr x.property.2
      · simpa using x.property.1 j),
    (by simp [Fin.sum_univ_succ])⟩

/-- Omit the first barycentric coordinate. -/
def standardSimplexToReduced n (z : stdSimplex ℝ (Fin (n + 1))) :
    reducedSimplex n :=
  ⟨fun i => z.val i.succ, (fun i => z.property.1 i.succ), by
    have hs := z.property.2
    rw [Fin.sum_univ_succ] at hs
    have h0 := z.property.1 0
    linarith⟩

/-- The actual standard simplex is homeomorphic to the reduced-coordinate simplex. -/
def reducedSimplexHomeomorph n :
    reducedSimplex n ≃ₜ stdSimplex ℝ (Fin (n + 1)) where
  toFun := reducedSimplexToStandard n
  invFun := standardSimplexToReduced n
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [standardSimplexToReduced, reducedSimplexToStandard]
  right_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := z.property.2
      rw [Fin.sum_univ_succ] at hs
      change 1 - ∑ j : Fin n, z.val j.succ = z.val 0
      linarith
    · simp [standardSimplexToReduced, reducedSimplexToStandard]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.sub (continuous_finset_sum _ (fun j _ =>
        (continuous_apply j).comp continuous_subtype_val))
    · exact (continuous_apply j).comp continuous_subtype_val
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_pi (fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)) _

/-- The reduced simplex is closed in its ambient finite-dimensional space. -/
theorem reducedSimplex_isClosed n : IsClosed (reducedSimplex n) := by
  change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ 1})
  apply IsClosed.inter
  · simp [Set.setOf_forall]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  · exact isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const

/-- The reduced simplex is convex. -/
theorem reducedSimplex_convex n : Convex ℝ (reducedSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i : Fin n, (a * x i + b * y i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hax := mul_le_mul_of_nonneg_left hx.2 ha
    have hby := mul_le_mul_of_nonneg_left hy.2 hb
    nlinarith

/-- The reduced simplex is compact. -/
theorem reducedSimplex_isCompact n : IsCompact (reducedSimplex n) := by
  letI : CompactSpace (reducedSimplex n) := (reducedSimplexHomeomorph n).symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance


/-- Strict reduced-coordinate inequalities define the simplex interior candidate. -/
def reducedSimplexPositive n : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

 theorem reducedSimplexPositive_isOpen (n : ℕ) : IsOpen (reducedSimplexPositive n) := by
  change IsOpen ({x : Fin n → ℝ | ∀ i, 0 < x i} ∩ {x | ∑ i, x i < 1})
  apply IsOpen.inter
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  · exact isOpen_lt (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const

 theorem reducedSimplexPositive_subset (n : ℕ) : reducedSimplexPositive n ⊆ reducedSimplex n :=
  fun _ hx => ⟨fun i => le_of_lt (hx.1 i), le_of_lt hx.2⟩

/-- The reduced simplex has nonempty interior, including dimension zero. -/
theorem reducedSimplex_interior_nonempty n : (interior (reducedSimplex n)).Nonempty := by
  let c : ℝ := 1 / ((n : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hsum : (∑ _ : Fin n, c) < 1 := by
    simp
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hx : (fun _ => c) ∈ reducedSimplexPositive n := ⟨fun _ => hc, hsum⟩
  exact ⟨_, (interior_maximal (reducedSimplexPositive_subset n)
    (reducedSimplexPositive_isOpen n)) hx⟩

/-- A genuine ambient homeomorphism takes the reduced simplex to the closed unit ball,
its interior to the open unit ball and its frontier to the unit sphere. -/
theorem reducedSimplex_exists_ball_homeomorph n :
    ∃ h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      h '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
      h '' reducedSimplex n = Metric.closedBall 0 1 ∧
      h '' frontier (reducedSimplex n) = Metric.sphere 0 1 := by
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (reducedSimplex_convex n) (reducedSimplex_interior_nonempty n) ((fun n => (reducedSimplex_isCompact n).isBounded) n)
  rw [(reducedSimplex_isClosed n).closure_eq] at hc
  grind

theorem reducedSimplex_interior_eq n :
    interior (reducedSimplex n) = reducedSimplexPositive n := by
  apply Set.Subset.antisymm
  · intro x hx
    constructor
    · intro i
      have hi := interior_mono (show reducedSimplex n ⊆
          (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Set.Ici 0 from fun _ h => h.1 i) hx
      have ht := (isOpenMap_eval i).interior_preimage_subset_preimage_interior hi
      simpa using ht
    · cases n with
      | zero => simp
      | succ n =>
        let L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          { toFun := fun y => ∑ i, y i
            map_add' := by intro y z; simp [Finset.sum_add_distrib]
            map_smul' := by intro a y; simp [Finset.mul_sum]
            cont := continuous_finset_sum _ (fun i _ => continuous_apply i) }
        have hs : Function.Surjective L := by
          intro r
          refine ⟨Pi.single (0 : Fin (n + 1)) r, ?_⟩
          simp [L, Pi.single_apply, Finset.sum_ite_eq']
        have hi := interior_mono (show reducedSimplex (n + 1) ⊆
            L ⁻¹' Set.Iic 1 from fun _ h => h.2) hx
        have ht := (L.isOpenMap hs).interior_preimage_subset_preimage_interior hi
        aesop
  · exact interior_maximal (reducedSimplexPositive_subset n) (reducedSimplexPositive_isOpen n)

/-- Reinserted barycentric coordinates are all positive exactly on the reduced simplex interior. -/
theorem reducedSimplexToStandard_positive_iff n x :
    (∀ i, 0 < (reducedSimplexToStandard n x).val i) ↔ x.val ∈ interior (reducedSimplex n) := by
  rw [reducedSimplex_interior_eq]
  change (∀ i, 0 < (Fin.cons (1 - (∑ j : Fin n, x.val j)) x.val : Fin (n + 1) → ℝ) i) ↔
    (∀ j, 0 < x.val j) ∧ ∑ j, x.val j < 1
  constructor
  · intro h
    constructor
    · intro j
      simpa using h j.succ
    · have h0 := h 0
      simp [Fin.cons_zero] at h0
      linarith
  · rintro ⟨hp, hs⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using sub_pos.mpr hs
    · simpa using hp j

def reducedSimplexBallAmbient n : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (reducedSimplex_exists_ball_homeomorph n).choose

 theorem reducedSimplexBallAmbient_properties (n : ℕ) :
    reducedSimplexBallAmbient n '' interior (reducedSimplex n) = Metric.ball 0 1 ∧
    reducedSimplexBallAmbient n '' reducedSimplex n = Metric.closedBall 0 1 ∧
    reducedSimplexBallAmbient n '' frontier (reducedSimplex n) = Metric.sphere 0 1 :=
  (reducedSimplex_exists_ball_homeomorph n).choose_spec

/-- The standard simplex, in every dimension, is homeomorphic to the closed unit ball. -/
def standardSimplexClosedBallHomeomorph n :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ (Metric.closedBall 0 1 : Set (Fin n → ℝ)) :=
  (reducedSimplexHomeomorph n).symm.trans
    (((reducedSimplexBallAmbient n).image (reducedSimplex n)).trans
      (Homeomorph.setCongr (reducedSimplexBallAmbient_properties n).2.1))

 theorem standardSimplexClosedBallHomeomorph_val (n : ℕ)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    (standardSimplexClosedBallHomeomorph n z).val =
      reducedSimplexBallAmbient n (standardSimplexToReduced n z).val := rfl

/-- Positive barycentric coordinates correspond exactly to the open unit ball. -/
theorem standardSimplexClosedBallHomeomorph_positive_iff n
    z :
    (∀ i, 0 < z.val i) ↔ (standardSimplexClosedBallHomeomorph n z).val ∈ Metric.ball 0 1 := by
  have hz := (reducedSimplexHomeomorph n).apply_symm_apply z
  have hp := reducedSimplexToStandard_positive_iff n (standardSimplexToReduced n z)
  change (∀ i, 0 < (reducedSimplexHomeomorph n
      ((reducedSimplexHomeomorph n).symm z)).val i) ↔ _ at hp
  rw [hz] at hp
  rw [hp, standardSimplexClosedBallHomeomorph_val,
    ← (reducedSimplexBallAmbient_properties n).1]
  simp_all

section
variable {α : Type*} (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
def cosetLengths (q : FreeGroup α ⧸ Nsub) : Set ℕ :=
  {n | ∃ L, L.length = n ∧
    (QuotientGroup.mk (FreeGroup.mk L) : FreeGroup α ⧸ Nsub) = q}

/-- The length of a shortest word representing the coset `q`. -/
def clen (q : FreeGroup α ⧸ Nsub) : ℕ := sInf (cosetLengths Nsub q)

omit [Nsub.Normal] in
theorem cosetLengths_nonempty q : (cosetLengths Nsub q).Nonempty := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective (s := Nsub) q
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  exact ⟨L.length, L, rfl, rfl⟩

theorem clen_mem q : clen Nsub q ∈ cosetLengths Nsub q :=
  Nat.sInf_mem (cosetLengths_nonempty Nsub q)

theorem clen_le {q} {L}
    (h : (QuotientGroup.mk (FreeGroup.mk L) : FreeGroup α ⧸ Nsub) = q) :
    clen Nsub q ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, h⟩

theorem clen_eq_zero_iff {q} : clen Nsub q = 0 ↔ q = 1 := by
  constructor
  · intro h
    obtain ⟨L, hL, hLq⟩ := clen_mem Nsub q
    rw [h, List.length_eq_zero_iff] at hL
    subst hL
    rw [← hLq, ← FreeGroup.one_eq_mk, QuotientGroup.mk_one]
  · rintro rfl
    have :=
      clen_le Nsub (by
        show (QuotientGroup.mk (1 : FreeGroup α) : FreeGroup α ⧸ Nsub) = 1
        rfl)
    simpa using this

/-- Every nontrivial coset is obtained from a coset of smaller minimal length by
appending one letter. -/
theorem exists_parent {q} (h : clen Nsub q ≠ 0) :
    ∃ py : (FreeGroup α ⧸ Nsub) × (α × Bool),
      clen Nsub py.1 + 1 = clen Nsub q ∧
        py.1 * (QuotientGroup.mk (FreeGroup.mk [py.2]) : FreeGroup α ⧸ Nsub) = q := by
  obtain ⟨L, hL, hLq⟩ := clen_mem Nsub q
  rcases List.eq_nil_or_concat L with rfl | ⟨L', y, rfl⟩
  · tauto
  · rw [List.concat_eq_append] at hL hLq
    refine ⟨⟨QuotientGroup.mk (FreeGroup.mk L'), y⟩, ?_, ?_⟩
    · have hmul : (QuotientGroup.mk (FreeGroup.mk L') : FreeGroup α ⧸ Nsub) *
          (QuotientGroup.mk (FreeGroup.mk [y])) = q := by
        rw [← QuotientGroup.mk_mul]
        rw [show FreeGroup.mk L' * FreeGroup.mk [y] = FreeGroup.mk (L' ++ [y]) from rfl]
        exact hLq
      have hup : clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) ≤ L'.length :=
        clen_le Nsub rfl
      have hdown : clen Nsub q ≤ clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) + 1 := by
        obtain ⟨M, hM, hMq⟩ := clen_mem Nsub (QuotientGroup.mk (FreeGroup.mk L'))
        have : (QuotientGroup.mk (FreeGroup.mk (M ++ [y])) : FreeGroup α ⧸ Nsub) = q := by
          rw [show FreeGroup.mk (M ++ [y]) = FreeGroup.mk M * FreeGroup.mk [y] from rfl,
            QuotientGroup.mk_mul, hMq, hmul]
        have := clen_le Nsub this
        simpa [hM] using this
      have hlen : (L' ++ [y]).length = L'.length + 1 := by simp
      have hp : clen Nsub (QuotientGroup.mk (FreeGroup.mk L')) + 1 = clen Nsub q := by omega
      exact hp
    · tauto

/-- The parent coset and the last letter chosen for a nontrivial coset. -/
def parentData {q} (h : clen Nsub q ≠ 0) :
    (FreeGroup α ⧸ Nsub) × (α × Bool) :=
  (exists_parent Nsub h).choose

theorem parentData_clen {q} (h : clen Nsub q ≠ 0) :
    clen Nsub (parentData Nsub h).1 + 1 = clen Nsub q :=
  (exists_parent Nsub h).choose_spec.1

theorem parentData_mul {q} (h : clen Nsub q ≠ 0) :
    (parentData Nsub h).1 *
      (QuotientGroup.mk (FreeGroup.mk [(parentData Nsub h).2]) : FreeGroup α ⧸ Nsub) = q :=
  (exists_parent Nsub h).choose_spec.2

theorem parentData_clen_lt {q} (h : clen Nsub q ≠ 0) :
    clen Nsub (parentData Nsub h).1 < clen Nsub q := by grind [parentData_clen]

/-- The chosen representative of a coset: the Schreier transversal. -/
def rep (q : FreeGroup α ⧸ Nsub) : FreeGroup α :=
  if h : clen Nsub q = 0 then 1
  else rep (parentData Nsub h).1 * FreeGroup.mk [(parentData Nsub h).2]
termination_by clen Nsub q
decreasing_by exact parentData_clen_lt Nsub h

theorem rep_of_clen_eq_zero {q} (h : clen Nsub q = 0) : rep Nsub q = 1 := by
  rw [rep]
  simp [h]

@[simp] theorem rep_one : rep Nsub (1 : FreeGroup α ⧸ Nsub) = 1 :=
  rep_of_clen_eq_zero Nsub ((clen_eq_zero_iff Nsub).2 rfl)

/-- The recursive shape of the representatives: a nontrivial representative is a shorter
representative followed by one letter. -/
theorem rep_mul_letter {q} (h : clen Nsub q ≠ 0) :
    rep Nsub q = rep Nsub (parentData Nsub h).1 * FreeGroup.mk [(parentData Nsub h).2] := by
  rw [rep]
  simp [h]

/-- The chosen representative does represent the coset. -/
@[simp] theorem mk_rep q :
    (QuotientGroup.mk (rep Nsub q) : FreeGroup α ⧸ Nsub) = q := by
  have key : ∀ n, ∀ q, clen Nsub q ≤ n →
      (QuotientGroup.mk (rep Nsub q) : FreeGroup α ⧸ Nsub) = q := by
    intro n
    induction n with
    | zero => simp [rep_of_clen_eq_zero, clen_eq_zero_iff]
    | succ n ih =>
        intro q hq
        by_cases h : clen Nsub q = 0
        · simp_all
        · grind [parentData_clen, rep_mul_letter, QuotientGroup.mk_mul, parentData_mul]
  exact key (clen Nsub q) q le_rfl

/-- The Schreier transversal. -/
def repSet : Set (FreeGroup α) := Set.range (rep Nsub)

theorem rep_mem_repSet q : rep Nsub q ∈ repSet Nsub := ⟨q, rfl⟩

theorem rep_mk_of_mem {t} (ht : t ∈ repSet Nsub) :
    rep Nsub (QuotientGroup.mk t) = t := by
  obtain ⟨q, rfl⟩ := ht
  rw [mk_rep]

/-- Distinct elements of the transversal lie in distinct cosets. -/
theorem eq_of_mk_eq {t t'} (ht : t ∈ repSet Nsub) (ht' : t' ∈ repSet Nsub)
    (h : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) = QuotientGroup.mk t') : t = t' := by
  rw [← rep_mk_of_mem Nsub ht, ← rep_mk_of_mem Nsub ht', h]

/-! ### The Schreier generators -/

/-- The Schreier generator attached to a transversal element `t` and a generator `x`. -/
def schreierGen (t : FreeGroup α) (x : α) : FreeGroup α :=
  t * FreeGroup.of x * (rep Nsub (QuotientGroup.mk (t * FreeGroup.of x)))⁻¹

theorem schreierGen_mem t x : schreierGen Nsub t x ∈ Nsub := by
  rw [← QuotientGroup.eq_one_iff, schreierGen, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_rep]
  group

/-- The set of Schreier generators. -/
def schreierSet : Set (FreeGroup α) :=
  Set.range fun p : (FreeGroup α ⧸ Nsub) × α => schreierGen Nsub (rep Nsub p.1) p.2


/-- The rewriting process: for every word `w`, the element `w · rep(w)⁻¹` is a product of
Schreier generators. -/
theorem mul_inv_rep_mem_closure w :
    w * (rep Nsub (QuotientGroup.mk w))⁻¹ ∈ Subgroup.closure (schreierSet Nsub) := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep w
  induction L using List.reverseRecOn with
  | nil =>
      show FreeGroup.mk ([] : List (α × Bool)) *
        (rep Nsub (QuotientGroup.mk (FreeGroup.mk ([] : List (α × Bool)))))⁻¹ ∈ _
      have h1 : (FreeGroup.mk ([] : List (α × Bool))) = 1 := rfl
      rw [h1]
      simp
  | append_singleton L' y ih =>
      have hsplit : FreeGroup.mk (L' ++ [y]) = FreeGroup.mk L' * FreeGroup.mk [y] := rfl
      set w' := FreeGroup.mk L' with hw'
      set t : FreeGroup α := rep Nsub (QuotientGroup.mk w') with ht
      have htmem : t ∈ repSet Nsub := rep_mem_repSet Nsub _
      have hmkt : (QuotientGroup.mk t : FreeGroup α ⧸ Nsub) = QuotientGroup.mk w' := by simp_all
      have hmk : (QuotientGroup.mk (w' * FreeGroup.mk [y]) : FreeGroup α ⧸ Nsub)
          = QuotientGroup.mk (t * FreeGroup.mk [y]) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hmkt]
      -- the one-letter step
      have hstep : t * FreeGroup.mk [y] *
          (rep Nsub (QuotientGroup.mk (t * FreeGroup.mk [y])))⁻¹
            ∈ Subgroup.closure (schreierSet Nsub) := by
        obtain ⟨x, b⟩ := y
        cases b with
        | true =>
            have hof : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
            rw [hof]
            obtain ⟨q, hq⟩ := htmem
            refine Subgroup.subset_closure ⟨⟨q, x⟩, ?_⟩
            show schreierGen Nsub (rep Nsub q) x = _
            rw [hq, schreierGen]
        | false =>
            have hof : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ :=
              inv_eq_iff_eq_inv.mp rfl
            rw [hof]
            set t' : FreeGroup α := rep Nsub (QuotientGroup.mk (t * (FreeGroup.of x)⁻¹)) with ht'
            have hmkt' : (QuotientGroup.mk (t' * FreeGroup.of x) : FreeGroup α ⧸ Nsub)
                = QuotientGroup.mk t := by
              rw [QuotientGroup.mk_mul, ht', mk_rep, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
              group
            have hrep : rep Nsub (QuotientGroup.mk (t' * FreeGroup.of x)) = t := by simp_all
            have hgen : schreierGen Nsub t' x = t' * FreeGroup.of x * t⁻¹ := by
              rw [schreierGen, hrep]
            have hmem : schreierGen Nsub t' x ∈ Subgroup.closure (schreierSet Nsub) := by
              refine Subgroup.subset_closure ⟨⟨QuotientGroup.mk (t * (FreeGroup.of x)⁻¹), x⟩, ?_⟩
              rw [ht']
            have : t * (FreeGroup.of x)⁻¹ * t'⁻¹ = (schreierGen Nsub t' x)⁻¹ := by
              rw [hgen]; group
            rw [this]
            exact Subgroup.inv_mem _ hmem
      have hprod : FreeGroup.mk (L' ++ [y]) *
          (rep Nsub (QuotientGroup.mk (FreeGroup.mk (L' ++ [y]))))⁻¹
          = (w' * (rep Nsub (QuotientGroup.mk w'))⁻¹) *
            (t * FreeGroup.mk [y] *
              (rep Nsub (QuotientGroup.mk (t * FreeGroup.mk [y])))⁻¹) := by
        rw [hsplit, hmk, ← ht]
        group
      aesop

/-- **The Schreier generators generate `Ñ`.** -/
theorem closure_schreierGen : Subgroup.closure (schreierSet Nsub) = Nsub := by
  refine le_antisymm ((by
                        rw [Subgroup.closure_le]
                        rintro _ ⟨p, rfl⟩
                        exact schreierGen_mem Nsub _ _)) ?_
  intro w hw
  have hmk := (QuotientGroup.eq_one_iff w).2 hw
  have := mul_inv_rep_mem_closure Nsub w
  rwa [hmk, rep_one, inv_one, mul_one] at this
end

namespace Comb


variable {K : Complex2.{u}}

/-- A **spanning tree** of the one-skeleton of a combinatorial two-complex, described by the
data used in the collapse: a root, a height function vanishing exactly at the root, and for
every non-root vertex `a` an oriented edge `up a` starting at `a` and ending one step lower.
The predicate `isTree` marks the edges used, and the last axiom says that these are exactly
the edges `up a`. -/
structure SpanningTree (K : Complex2.{u}) where
  /-- The base vertex. -/
  root : K.V
  /-- The distance to the root. -/
  ht : K.V → ℕ
  /-- The edges of the tree. -/
  isTree : K.E → Prop
  /-- The oriented edge from a non-root vertex towards the root. -/
  up : ∀ a : K.V, a ≠ root → K.E × Bool
  /-- The root has height zero. -/
  ht_root : ht root = 0
  /-- Only the root has height zero. -/
  ht_eq_zero : ∀ a, ht a = 0 → a = root
  /-- `up a` starts at `a`. -/
  up_src : ∀ (a : K.V) (ha : a ≠ root), germSrc K.src K.tgt (up a ha) = a
  /-- `up a` ends one step closer to the root. -/
  up_ht : ∀ (a : K.V) (ha : a ≠ root), ht (germTgt K.src K.tgt (up a ha)) + 1 = ht a
  /-- The tree edges are exactly the edges `up a`, `a ≠ root`. -/
  isTree_iff : ∀ e, isTree e ↔ ∃ (a : K.V) (ha : a ≠ root), (up a ha).1 = e

namespace SpanningTree

variable (T : SpanningTree K)

/-- The parent of a non-root vertex: the other endpoint of its tree edge. -/
def parent a (ha : a ≠ T.root) : K.V := germTgt K.src K.tgt (T.up a ha)

theorem ht_parent {a} ha : T.ht (T.parent a ha) + 1 = T.ht a :=
  T.up_ht a ha

theorem isTree_up {a} ha : T.isTree (T.up a ha).1 :=
  (T.isTree_iff _).2 ⟨a, ha, rfl⟩

open Classical in
/-- The tree path from the root to a vertex. -/
def treePath (T : SpanningTree K) (a : K.V) : List (K.E × Bool) :=
  if h : a = T.root then [] else
    treePath T (T.parent a h) ++ [revGerm (T.up a h)]
  termination_by T.ht a
  decreasing_by
    have h' := T.ht_parent h
    omega

@[simp] theorem treePath_root : T.treePath T.root = [] := by
  rw [treePath]
  simp

theorem treePath_of_ne {a} ha :
    T.treePath a = T.treePath (T.parent a ha) ++ [revGerm (T.up a ha)] := by
  rw [treePath]
  simp [ha]

/-- The tree path from the root to `a` is an edge path from the root to `a`. -/
theorem treePath_isPath a : IsPath K.src K.tgt (T.treePath a) T.root a := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
      by_cases ha : a = T.root
      · simp_all
      · have hp := T.ht_parent ha
        have hlt : T.ht (T.parent a ha) < n := by omega
        have hrest := ih _ hlt (T.parent a ha) rfl
        rw [T.treePath_of_ne ha]
        refine isPath_append_iff.mpr ⟨T.parent a ha, hrest, ?_⟩
        have h1 : germSrc K.src K.tgt (revGerm (T.up a ha)) = T.parent a ha := by
          simp [parent]
        have h2 : germTgt K.src K.tgt (revGerm (T.up a ha)) = a := by
          simpa using T.up_src a ha
        exact ⟨h1.symm, by simp [h2]⟩

/-- Every edge of a tree path is a tree edge. -/
theorem isTree_of_mem_treePath a {g} (hg : g ∈ T.treePath a) :
    T.isTree g.1 := by
  induction hn : T.ht a using Nat.strong_induction_on generalizing a g with
  | _ n ih =>
      by_cases ha : a = T.root
      · simp_all
      · have hp := T.ht_parent ha
        have hlt : T.ht (T.parent a ha) < n := by omega
        rw [T.treePath_of_ne ha, List.mem_append] at hg
        rcases hg with hg | hg
        · tauto
        · simp at hg
          subst hg
          exact T.isTree_up ha

/-! ### Existence -/

section Existence

/-- The lengths of edge paths from a fixed vertex. -/
def reach (K : Complex2.{u}) (r a : K.V) : Set ℕ := {n | ∃ p,
  p.length = n ∧ IsPath K.src K.tgt p r a}

theorem reach_nonempty (hconn : IsConnected K) r a :
    (reach K r a).Nonempty := by
  obtain ⟨p, hp⟩ := hconn r a
  exact ⟨p.length, p, rfl, hp⟩

/-- **Every connected two-complex has a spanning tree**, rooted at any prescribed vertex. -/
theorem exists_of_isConnected (hconn : IsConnected K) r :
    ∃ T : SpanningTree K, T.root = r := by
  set d := fun a => sInf (reach K r a) with hd
  have hmem : ∀ a, d a ∈ reach K r a := fun a =>
    Nat.sInf_mem (reach_nonempty hconn r a)
  have hle : ∀ (a : K.V) (p : List (K.E × Bool)), IsPath K.src K.tgt p r a → d a ≤ p.length :=
    fun a p hp => Nat.sInf_le ⟨p, rfl, hp⟩
  have hd_root := Nat.le_antisymm (hle r [] rfl) (Nat.zero_le _)
  have hd_eq_zero : ∀ a, d a = 0 → a = r := by
    intro a ha
    obtain ⟨p, hlen, hp⟩ := hmem a
    rw [ha, List.length_eq_zero_iff] at hlen
    subst hlen
    exact hp.symm
  have hstep : ∀ a : K.V, a ≠ r → ∃ g : K.E × Bool,
      germSrc K.src K.tgt g = a ∧ d (germTgt K.src K.tgt g) + 1 = d a := by
    intro a ha
    obtain ⟨p, hlen, hp⟩ := hmem a
    have hne : p ≠ [] := by grind
    obtain ⟨q, g, rfl⟩ : ∃ (q : List (K.E × Bool)) (g : K.E × Bool), p = q ++ [g] :=
      ⟨p.dropLast, p.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨m, hq, hg⟩ := isPath_append_iff.1 hp
    have hgs := hg.1.symm
    have hgt : germTgt K.src K.tgt g = a := by simp_all
    refine ⟨revGerm g, by simpa using hgt, ?_⟩
    have h1 := hle m q hq
    have h2 : d a ≤ d m + 1 := by
      obtain ⟨q', hlen', hq'⟩ := hmem m
      have hpath :=
        isPath_append_iff.mpr ⟨m, hq', hg⟩
      have := hle a _ hpath
      simpa [hlen'] using this
    have h3 : q.length + 1 = d a := by simp_all
    have hmt : germTgt K.src K.tgt (revGerm g) = m := by simpa using hgs
    rw [hmt]
    omega
  choose upg hupsrc hupht using hstep
  exact ⟨{ root := r
           ht := d
           isTree := fun e => ∃ (a : K.V) (ha : a ≠ r), (upg a ha).1 = e
           up := upg
           ht_root := hd_root
           ht_eq_zero := hd_eq_zero
           up_src := hupsrc
           up_ht := hupht
           isTree_iff := fun _ => Iff.rfl }, rfl⟩

end Existence

end SpanningTree
end Comb

section
variable {G : Type*} [Group G]
def FinitelyDetermined {ι : Type*} (Sat : Subgroup G → ι → Prop) : Prop :=
  ∀ v : ι, ∃ F : Finset G, ∀ N N' : Subgroup G,
    (∀ g ∈ F, (g ∈ N ↔ g ∈ N')) → (Sat N v ↔ Sat N' v)

section Compactness

/-- The indicator functions of normal subgroups, inside the compact space `G → Bool`. -/
def NSSet (G : Type*) [Group G] : Set (G → Bool) :=
  {f | f 1 = true ∧ (∀ a b, f a = true → f b = true → f (a * b) = true) ∧
    (∀ a, f a = true → f a⁻¹ = true) ∧ (∀ g a, f a = true → f (g * a * g⁻¹) = true)}

/-- The normal subgroup with a given indicator function. -/
def toSubgroup f (hf : f ∈ NSSet G) : Subgroup G where
  carrier := {g | f g = true}
  one_mem' := hf.1
  mul_mem' ha hb := hf.2.1 _ _ ha hb
  inv_mem' ha := hf.2.2.1 _ ha

theorem mem_toSubgroup {f : G → Bool} (hf : f ∈ NSSet G) g :
    g ∈ toSubgroup f hf ↔ f g = true := Iff.rfl

theorem toSubgroup_normal {f : G → Bool} (hf : f ∈ NSSet G) :
    (toSubgroup f hf).Normal :=
  ⟨fun n hn g => hf.2.2.2 g n hn⟩

/-- A condition on `G → Bool` that only depends on finitely many coordinates is closed. -/
theorem isClosed_of_finite_determination (P : (G → Bool) → Prop) (F : Finset G)
    (hF : ∀ f f', (∀ g ∈ F, f g = f' g) → P f → P f') :
    IsClosed {f | P f} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro f hf
  refine ⟨{f' | ∀ g ∈ F, f' g = f g}, ?_, ?_, fun g _ => rfl⟩
  · tauto
  · have hset : {f' : G → Bool | ∀ g ∈ F, f' g = f g}
        = ⋂ g ∈ F, (fun h => h g) ⁻¹' {f g} := by
      ext f'; simp
    rw [hset]
    exact isOpen_biInter_finset fun g _ => (isOpen_discrete _).preimage (continuous_apply g)

theorem isClosed_NSSet : IsClosed (NSSet G) := by
  classical
  have h1 : IsClosed {f : G → Bool | f 1 = true} :=
    isClosed_of_finite_determination _ {1} (by
      intro f f' hff' hf
      simpa [← hff' 1 (by simp)] using hf)
  have h2 : ∀ a b : G, IsClosed {f : G → Bool | f a = true → f b = true → f (a * b) = true} := by
    intro a b
    refine isClosed_of_finite_determination _ {a, b, a * b} ?_
    intro f f' hff' hf ha hb
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha) (by rw [hff' _ (by simp)]; exact hb)
  have h3 : ∀ a : G, IsClosed {f : G → Bool | f a = true → f a⁻¹ = true} := by
    intro a
    refine isClosed_of_finite_determination _ {a, a⁻¹} ?_
    intro f f' hff' hf ha
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha)
  have h4 : ∀ g a : G, IsClosed {f : G → Bool | f a = true → f (g * a * g⁻¹) = true} := by
    intro g a
    refine isClosed_of_finite_determination _ {a, g * a * g⁻¹} ?_
    intro f f' hff' hf ha
    rw [← hff' _ (by simp)]
    exact hf (by rw [hff' _ (by simp)]; exact ha)
  have hset : NSSet G = {f : G → Bool | f 1 = true}
      ∩ ((⋂ p : G × G, {f : G → Bool | f p.1 = true → f p.2 = true → f (p.1 * p.2) = true})
      ∩ ((⋂ a : G, {f : G → Bool | f a = true → f a⁻¹ = true})
      ∩ (⋂ p : G × G, {f : G → Bool | f p.2 = true → f (p.1 * p.2 * p.1⁻¹) = true}))) := by
    ext f
    simp [NSSet, Set.mem_inter_iff, Set.mem_iInter, Prod.forall]
  rw [hset]
  exact h1.inter ((isClosed_iInter fun p : G × G => h2 p.1 p.2).inter
    ((isClosed_iInter fun a => h3 a).inter (isClosed_iInter fun p : G × G => h4 p.1 p.2)))

/-- **The compactness step of Section 2.**  If every finite family of finitely determined
requirements is satisfied by some normal subgroup, then all requirements are satisfied
simultaneously by a single normal subgroup. -/
theorem exists_normal_subgroup_forall {ι : Type*} (Sat : Subgroup G → ι → Prop)
    (hdet : FinitelyDetermined Sat)
    (hfin : ∀ S : Finset ι, ∃ N : Subgroup G, N.Normal ∧ ∀ v ∈ S, Sat N v) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ v, Sat N v := by
  classical
  choose F hF using hdet
  -- the closed set of indicator functions satisfying the requirement `v`
  set B := fun v =>
    NSSet G ∩ {f | ∀ N : Subgroup G, (∀ g, g ∈ N ↔ f g = true) → Sat N v} with hB
  have hBclosed : ∀ v, IsClosed (B v) := by
    intro v
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro f hf
    by_cases hfZ : f ∈ NSSet G
    · have hnot : ¬ ∀ N : Subgroup G, (∀ g, g ∈ N ↔ f g = true) → Sat N v := fun h => hf ⟨hfZ, h⟩
      push Not at hnot
      obtain ⟨N, hNmem, hNsat⟩ := hnot
      refine ⟨{f' | ∀ g ∈ F v, f' g = f g}, ?_, ?_, fun g _ => rfl⟩
      · intro f' hf' hf'B
        obtain ⟨hf'Z, hf'sat⟩ := hf'B
        have hNN' : Sat N v ↔ Sat (toSubgroup f' hf'Z) v := by
          refine hF v N (toSubgroup f' hf'Z) ?_
          intro g hg
          rw [hNmem g, mem_toSubgroup hf'Z g, hf' g hg]
        exact hNsat (hNN'.mpr (hf'sat _ (mem_toSubgroup hf'Z)))
      · have hset : {f' : G → Bool | ∀ g ∈ F v, f' g = f g}
            = ⋂ g ∈ F v, (fun h : G → Bool => h g) ⁻¹' {f g} := by
          ext f'; simp
        rw [hset]
        exact isOpen_biInter_finset fun g _ => (isOpen_discrete _).preimage (continuous_apply g)
    · exact ⟨(NSSet G)ᶜ, fun f' hf' hf'B => hf' hf'B.1, isClosed_NSSet.isOpen_compl, hfZ⟩
  -- the indicator function of a normal subgroup lies in the corresponding closed sets
  have hmemZ : ∀ N : Subgroup G, N.Normal → (fun g => decide (g ∈ N)) ∈ NSSet G := by
    intro N hN
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro a b ha hb
      simp only [decide_eq_true_eq] at ha hb ⊢
      exact N.mul_mem ha hb
    · simp_all
    · intro g a ha
      simp only [decide_eq_true_eq] at ha ⊢
      exact hN.conj_mem a ha g
  have hmemB : ∀ (N : Subgroup G), N.Normal → ∀ v, Sat N v →
      (fun g => decide (g ∈ N)) ∈ B v := by
    intro N hN v hNv
    refine ⟨hmemZ N hN, ?_⟩
    intro N' hN'
    have : N' = N := by aesop
    rwa [this]
  -- compactness
  have hne : (NSSet G ∩ ⋂ v, B v).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
    obtain ⟨u, hu⟩ := isClosed_NSSet.isCompact.elim_finite_subfamily_closed B hBclosed hempty
    obtain ⟨N, hN, hNu⟩ := hfin u
    have hmem : (fun g => decide (g ∈ N)) ∈ NSSet G ∩ ⋂ v ∈ u, B v :=
      ⟨hmemZ N hN, Set.mem_iInter₂.mpr fun v hv => hmemB N hN v (hNu v hv)⟩
    exact absurd hmem.2 (Set.disjoint_left.mp hu hmem.1)
  obtain ⟨f, hfZ, hfB⟩ := hne
  refine ⟨toSubgroup f hfZ, toSubgroup_normal hfZ, fun v => ?_⟩
  exact (Set.mem_iInter.mp hfB v).2 _ (mem_toSubgroup hfZ)

end Compactness

/-- **The minimality step of Section 2.**  If the requirements pass to intersections of
decreasing chains, then a normal subgroup satisfying them all contains a minimal such
normal subgroup. -/
theorem exists_minimal_normal_sat (Sat : Subgroup G → Prop)
    (hchain : ∀ C, IsChain (· ≤ ·) C → C.Nonempty →
      (∀ N ∈ C, N.Normal ∧ Sat N) → Sat (sInf C))
    M (hM : M.Normal) (hMs : Sat M) :
    ∃ N, N ≤ M ∧ N.Normal ∧ Sat N ∧
      ∀ N', N' ≤ N → N'.Normal → Sat N' → N' = N := by
  set s := {N | N ≤ M ∧ N.Normal ∧ Sat N} with hs
  have hMem : M ∈ s := ⟨le_rfl, hM, hMs⟩
  have hub : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, ub ≤ z := by
    intro c hcs hchain' y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sInf c, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (sInf_le hy).trans (hcs hy).1
    · constructor
      intro n hn g
      rw [Subgroup.mem_sInf] at hn ⊢
      intro N hN
      exact ((hcs hN).2.1).conj_mem n (hn N hN) g
    · grind
    · intro z hz
      exact sInf_le hz
  obtain ⟨m, -, hmax⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ) s
    (fun c hcs hc y hy => hub c hcs hc.symm y hy) M hMem
  obtain ⟨hmM, hmN, hmS⟩ := hmax.1
  refine ⟨m, hmM, hmN, hmS, ?_⟩
  intro N' hN' hN'norm hN'sat
  have hN's : N' ∈ s := ⟨hN'.trans hmM, hN'norm, hN'sat⟩
  exact le_antisymm hN' (hmax.2 hN's hN')

theorem exists_lower_bound_of_chain {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (T : Finset (Subgroup G)) (hT : ↑T ⊆ C) :
    ∃ N ∈ C, ∀ x ∈ T, N ≤ x := by
  classical
  induction T using Finset.induction with
  | empty => aesop
  | insert a T _ ih =>
      have hTsub : ↑T ⊆ C := fun x hx => hT (by simp [hx])
      have haC : a ∈ C := hT (by simp)
      obtain ⟨N, hNC, hN⟩ := ih hTsub
      rcases eq_or_ne N a with rfl | hne'
      · grind
      · rcases hC hNC haC hne' with hle | hle
        · grind
        · grind

/-- **The requirements pass to intersections of decreasing chains.**  If every requirement
depends on finitely many membership decisions, and if every member of a nonempty chain of
subgroups satisfies all requirements, then so does the intersection of the chain. -/
theorem sat_sInf_of_finitelyDetermined {ι : Type*} (Sat : Subgroup G → ι → Prop)
    (det : FinitelyDetermined Sat) {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (hsat : ∀ N ∈ C, ∀ v, Sat N v) (v : ι) : Sat (sInf C) v := by
  classical
  obtain ⟨F, hF⟩ := det v
  -- for each element of `F` missing from the intersection, a member of the chain missing it
  have hchoice : ∀ g, ∃ N, N ∈ C ∧ (g ∉ sInf C → g ∉ N) := by
    intro g
    by_cases hg : g ∈ sInf C
    · aesop
    · simp_all
  choose wit hwitC hwit using hchoice
  obtain ⟨N, hNC, hNle⟩ :=
    exists_lower_bound_of_chain hC hne (F.image wit)
      (by
        intro x hx
        simp at hx
        obtain ⟨g, -, rfl⟩ := hx
        exact hwitC g)
  have hagree : ∀ g ∈ F, (g ∈ sInf C ↔ g ∈ N) := by
    intro g hg
    refine ⟨fun hmem => (sInf_le hNC) hmem, fun hmem => ?_⟩
    by_contra hcon
    exact hwit g hcon (hNle _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩) hmem)
  exact (hF (sInf C) N hagree).2 (hsat N hNC v)

open scoped Classical in
def VanishesMod (N : Subgroup G) (x : G →₀ ℤ) : Prop :=
  ∀ g, ∑ h ∈ x.support.filter (fun h => h * g⁻¹ ∈ N), x h = 0


variable {I J : Type*}

/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, with respect
to the boundary data `b i j = ∂r_j/∂x_i` read in the group ring. -/
def foxBoundary (b : I → J → MonoidAlgebra ℤ G)
    (v : J →₀ MonoidAlgebra ℤ G) (i : I) : MonoidAlgebra ℤ G :=
  ∑ j ∈ v.support, v j * b i j

/-- The requirement (2.2) attached to the coefficient vector `v`: if the reduced boundary
of `v` vanishes, then the reduced `v` vanishes. -/
def FoxSat (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    (N : Subgroup G) : Prop :=
  (∀ i, VanishesMod N (foxBoundary b v i).coeff) → ∀ j, VanishesMod N (v j).coeff
end

section
open scoped Classical in
theorem uniqueSums_of_isAddTorsionFree (A : Type*) [AddCommGroup A] [IsAddTorsionFree A] :
    UniqueSums A := by
  constructor
  intro S T hS hT
  -- the finitely generated subgroup containing both finite sets
  set G := AddSubgroup.closure ((S ∪ T : Finset A) : Set A) with hG
  haveI : AddGroup.FG G := by
    rw [hG]; exact AddGroup.closure_finset_fg (S ∪ T)
  haveI : Module.Finite ℤ G := inferInstance
  haveI : IsAddTorsionFree G := Function.Injective.isAddTorsionFree
    (f := (AddSubgroup.subtype G)) Subtype.val_injective
  haveI : Module.IsTorsionFree ℤ G := inferInstance
  haveI : Module.Free ℤ G := Module.free_of_finite_type_torsion_free' (R := ℤ) (M := G)
  haveI : TwoUniqueSums G :=
    TwoUniqueSums.of_injective_addHom
      ((Module.Free.chooseBasis ℤ G).repr.toLinearMap.toAddMonoidHom.toAddHom)
      (Module.Free.chooseBasis ℤ G).repr.injective inferInstance
  haveI : UniqueSums G := inferInstance
  -- pull the two finite sets back into the subgroup
  have hSG : ∀ a ∈ S, a ∈ G := fun a ha =>
    AddSubgroup.subset_closure (by simp [ha])
  have hTG : ∀ b ∈ T, b ∈ G := fun b hb =>
    AddSubgroup.subset_closure (by simp [hb])
  set S' := S.subtype (· ∈ G) with hS'
  set T' : Finset G := T.subtype (· ∈ G) with hT'
  have hS'ne : S'.Nonempty := by
    obtain ⟨a, ha⟩ := hS
    exact ⟨⟨a, hSG a ha⟩, by simpa [hS', Finset.mem_subtype] using ha⟩
  have hT'ne : T'.Nonempty := by
    obtain ⟨b, hb⟩ := hT
    exact ⟨⟨b, hTG b hb⟩, by simpa [hT', Finset.mem_subtype] using hb⟩
  obtain ⟨a0, ha0, b0, hb0, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hS'ne hT'ne
  refine ⟨(a0 : A), by simpa [hS', Finset.mem_subtype] using ha0,
    (b0 : A), by simpa [hT', Finset.mem_subtype] using hb0, ?_⟩
  intro a b ha hb hab
  have ha' : (⟨a, hSG a ha⟩ : G) ∈ S' := by simpa [hS', Finset.mem_subtype] using ha
  have hb' : (⟨b, hTG b hb⟩ : G) ∈ T' := by simpa [hT', Finset.mem_subtype] using hb
  have : ((⟨a, hSG a ha⟩ : G) + ⟨b, hTG b hb⟩) = a0 + b0 := Subtype.ext (by simpa using hab)
  obtain ⟨h1, h2⟩ := huniq ha' hb' this
  grind

/-- **A torsion-free abelian group has unique products** (multiplicative form). -/
theorem uniqueProds_of_isMulTorsionFree (H : Type*) [CommGroup H] [IsMulTorsionFree H] :
    UniqueProds H := by
  haveI : IsAddTorsionFree (Additive H) := inferInstance
  haveI : UniqueSums (Additive H) := uniqueSums_of_isAddTorsionFree (Additive H)
  haveI : UniqueProds (Multiplicative (Additive H)) := inferInstance
  tauto

/-- **The group ring of a torsion-free abelian group over an integral domain is an integral
domain.**  This is the hypothesis on the coefficient ring `k[H]` used in Lemma 2.1, for
`k = ℤ` and `k = 𝔽ₚ`. -/
theorem monoidAlgebra_isDomain (k : Type*) [CommRing k] [IsDomain k]
    (H : Type*) [CommGroup H] [IsMulTorsionFree H] :
    IsDomain (MonoidAlgebra k H) := by
  haveI : UniqueProds H := uniqueProds_of_isMulTorsionFree H
  infer_instance
end

section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
def posCube (σ : Finset V) : Cube V := fun v => if v ∈ σ then CubeCoord.free else CubeCoord.pos

omit [LinearOrder V] in
@[simp] theorem freeSet_posCube (σ : Finset V) : freeSet (posCube σ) = σ := by
  ext v
  by_cases hv : v ∈ σ <;> simp [posCube, hv]

theorem update_posCube (σ : Finset V) j :
    Function.update (posCube σ) j CubeCoord.free = posCube (insert j σ) := by grind [posCube, Function.update_apply]

@[simp] theorem cubeChain_posCube o (σ : Finset V) :
    cubeChain o (posCube σ) = o σ := by
  have : ∏ h ∈ univ \ σ, ((posCube σ) h).sgn = 1 := by simp_all [posCube, CubeCoord.sgn, Finset.prod_eq_one]
  simp [cubeChain, this]

/-- The sign with which the cut cell `Δ_σ` occurs in the boundary of the truncated cube
with free set `σ` and remaining coordinates `+1`. -/
def cutSign (σ : Finset V) : ℤ := (-1) ^ σ.card

/-- A chain of the truncated complex: coefficients on the cubes and on the cut cells. -/
abbrev TChain (V : Type) := (Cube V → ℤ) × (Finset V → ℤ)

/-- The boundary operator of the truncated complex. -/
def bdryT (x : TChain V) : TChain V :=
  (bdry x.1, fun τ => cutSign τ * x.1 (posCube τ) + simpBdry x.2 τ)

/-- The cubical boundary of the cube `posCube τ`, written out. -/
theorem bdry_posCube c (τ : Finset V) :
    bdry c (posCube τ)
      = ∑ j ∈ univ.filter (fun j => j ∉ τ),
          (-1 : ℤ) ^ (τ.filter (fun i => i < j)).card * c (posCube (insert j τ)) := by
  have hidx : (univ.filter fun j => (posCube τ) j ≠ CubeCoord.free)
      = univ.filter fun j => j ∉ τ := by
    ext j; simp [posCube]
  rw [bdry, hidx]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjτ : j ∉ τ := by simpa using hj
  simp_all [update_posCube, incid, freeSet_posCube, posCube, CubeCoord.sgn]

/-- **Lemma 3.2 (iii): the cut surface bounds.**  Let `o` be the fundamental cycle of an
oriented triangulated closed surface `L` (a simplicial cycle supported on the triangles).
Then the signed sum of the three-cubes of `C(L)`, viewed in the truncated complex, has
boundary equal to the fundamental cycle of the cut copy of `L`, up to sign.  In particular
the class of the cut surface vanishes in `H₂(M)`. -/
theorem cutSurface_isBoundary {o} (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ : Finset V, σ.card ≠ 3 → o σ = 0) :
    bdryT (cubeChain o, 0) = (0, -o) := by
  refine Prod.ext ?_ ?_
  · exact cubeChain_cycle hcyc
  · funext τ
    show cutSign τ * cubeChain o (posCube τ) + simpBdry 0 τ = -o τ
    have hzero : simpBdry (0 : Finset V → ℤ) τ = 0 := by simp [simpBdry]
    rw [hzero, add_zero, cubeChain_posCube]
    by_cases h3 : τ.card = 3
    · simp [cutSign, h3]
    · simp [hsupp τ h3]
def IsTri (L : ASC V) (σ : Finset V) : Prop := σ ∈ L.faces ∧ σ.card = 3

/-- Adjacency of triangles in the dual graph of `L`: they share an edge. -/
def TriAdj (L : ASC V) (σ σ' : Finset V) : Prop :=
  IsTri L σ ∧ IsTri L σ' ∧ (σ ∩ σ').card = 2

/-- The vertices at which a cube has the sign `-1`. -/
def negSet (f : Cube V) : Finset V := univ.filter fun v => f v = CubeCoord.neg

omit [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_negSet {f : Cube V} {v : V} : v ∈ negSet f ↔ f v = CubeCoord.neg := by
  simp [negSet]

omit [LinearOrder V] in
theorem eq_posCube_of_negSet_empty {f : Cube V} (h : negSet f = ∅) :
    f = posCube (freeSet f) := by
  funext v
  by_cases hv : f v = CubeCoord.free
  · simp [posCube, hv]
  · have hvn : f v ≠ CubeCoord.neg := by
      intro hn
      have : v ∈ negSet f := by simpa using hn
      simp [h] at this
    have hvp : f v = CubeCoord.pos := by
      cases hfv : f v with
      | free => exact absurd hfv hv
      | pos => rfl
      | neg => exact absurd hfv hvn
    have : v ∉ freeSet f := by simpa using hv
    simp [posCube, this, hvp]

/-- An elementary move of the adjacency graph: free the coordinate `c'` and fix the
coordinate `c`, leaving the other coordinates untouched.  Both cubes are required to lie in
`C(L)`. -/
def Move (L : ASC V) (f g : Cube V) : Prop :=
  ∃ c c', c ≠ c' ∧ f c = CubeCoord.free ∧ f c' ≠ CubeCoord.free ∧
    g c ≠ CubeCoord.free ∧ g c' = CubeCoord.free ∧
    (∀ v, v ≠ c → v ≠ c' → f v = g v) ∧ freeSet f ∈ L.faces ∧ freeSet g ∈ L.faces

omit [LinearOrder V] in
theorem Move.symm {L : ASC V} {f g : Cube V} (h : Move L f g) : Move L g f := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, hfL, hgL⟩ := h
  exact ⟨c', c, hcc.symm, hgc', hgc, hfc', hfc, fun v hv hv' => (hagree v hv' hv).symm, hgL, hfL⟩

omit [LinearOrder V] in
/-- Two cubes joined by a move share a codimension one face: the cube obtained by fixing
the coordinate `c` as in `g` and the coordinate `c'` as in `f`. -/
theorem Move.shares_square {L} {f g} (h : Move L f g) :
    ∃ s : Cube V, (∃ j, s j ≠ CubeCoord.free ∧ f = Function.update s j CubeCoord.free) ∧
      (∃ j, s j ≠ CubeCoord.free ∧ g = Function.update s j CubeCoord.free) := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, -⟩ := h
  refine ⟨fun v => if v = c then g c else if v = c' then f c' else f v, ⟨c, ?_, ?_⟩,
    ⟨c', ?_, ?_⟩⟩
  all_goals grind

/-- The result of a single move which frees `c'` and gives the sign `+1` to `c`. -/
def moveTo (f : Cube V) (c c' : V) : Cube V := fun v =>
  if v = c then CubeCoord.pos else if v = c' then CubeCoord.free else f v

omit [LinearOrder V] in
theorem freeSet_moveTo {f : Cube V} {c c' : V} (hcc : c ≠ c') (hfc : f c = CubeCoord.free) :
    freeSet (moveTo f c c') = insert c' ((freeSet f).erase c) := by
  ext v
  by_cases hv : v = c
  · subst hv
    simp [moveTo, hcc]
  · by_cases hv' : v = c'
    · simp_all [moveTo]
    · simp [moveTo, hv, hv']

omit [LinearOrder V] in
theorem negSet_moveTo_subset (f : Cube V) (c c' : V) : negSet (moveTo f c c') ⊆ negSet f := by
  intro v hv
  simp [mem_negSet, moveTo] at hv ⊢
  grind

omit [LinearOrder V] in
/-- An elementary move along an edge of the dual graph of `L`. -/
theorem move_moveTo {L : ASC V} {f : Cube V} {c c' : V} (hcc : c ≠ c')
    (hfc : f c = CubeCoord.free) (hfc' : f c' ≠ CubeCoord.free) (hfL : freeSet f ∈ L.faces)
    (hgL : freeSet (moveTo f c c') ∈ L.faces) : Move L f (moveTo f c c') := by
  refine ⟨c, c', hcc, hfc, hfc', ?_, ?_, ?_, hfL, hgL⟩
  · simp [moveTo]
  · simp [moveTo, hcc.symm]
  · simp_all [moveTo]

omit [Fintype V] [LinearOrder V] in
/-- Two triangles sharing an edge differ in exactly one vertex each. -/
theorem exists_pair_of_triAdj {L} {σ σ' : Finset V} (h : TriAdj L σ σ') :
    ∃ c c', c ≠ c' ∧ c ∈ σ ∧ c ∉ σ' ∧ c' ∈ σ' ∧ c' ∉ σ ∧ σ' = insert c' (σ.erase c) := by
  obtain ⟨⟨-, hcard⟩, ⟨-, hcard'⟩, hint⟩ := h
  have hdiff : (σ \ σ').card = 1 := by grind
  have hdiff' : (σ' \ σ).card = 1 := by grind
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hdiff
  obtain ⟨c', hc'⟩ := Finset.card_eq_one.1 hdiff'
  have hcmem : c ∈ σ \ σ' := by rw [hc]; simp
  have hc'mem : c' ∈ σ' \ σ := by rw [hc']; simp
  simp [Finset.mem_sdiff] at hcmem hc'mem
  refine ⟨c, c', ?_, hcmem.1, hcmem.2, hc'mem.1, hc'mem.2, ?_⟩
  · grind
  · apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp
      by_cases hzc' : z = c'
      · exact Or.inl hzc'
      · refine Or.inr ⟨?_, ?_⟩
        · grind
        · by_contra hzσ
          have := Finset.mem_sdiff.2 ⟨hz, hzσ⟩
          rw [hc'] at this
          exact hzc' (Finset.mem_singleton.1 this)
    · simp_all

omit [LinearOrder V] in
/-- **Moving along a path in the dual graph of `L`.**  A cube over the triangle `σ` can be
driven to a cube over any triangle joined to `σ` in the dual graph, and the moves never
create new `-1` signs. -/
theorem exists_move_path {L : ASC V} {σ σ' : Finset V}
    (hpath : Relation.ReflTransGen (TriAdj L) σ σ') :
    ∀ f, freeSet f = σ → ∃ g, freeSet g = σ' ∧ negSet g ⊆ negSet f ∧
      Relation.ReflTransGen (Move L) f g := by
  induction hpath with
  | refl => tauto
  | @tail τ τ' hchain hstep ih =>
      intro f hf
      obtain ⟨g, hgfree, hgneg, hgpath⟩ := ih f hf
      obtain ⟨c, c', hcc, hcτ, hcτ', hc'τ', hc'τ, hτ'⟩ := exists_pair_of_triAdj hstep
      have hgc : g c = CubeCoord.free := by
        have : c ∈ freeSet g := by rw [hgfree]; exact hcτ
        simpa using this
      have hgc' : g c' ≠ CubeCoord.free := by
        intro hcon
        have : c' ∈ freeSet g := by simpa using hcon
        rw [hgfree] at this
        exact hc'τ this
      have hfreeNew : freeSet (moveTo g c c') = τ' := by simp_all [freeSet_moveTo]
      refine ⟨moveTo g c c', hfreeNew, (negSet_moveTo_subset g c c').trans hgneg, ?_⟩
      refine hgpath.tail (move_moveTo hcc hgc hgc' ?_ ?_)
      · rw [hgfree]; exact hstep.1.1
      · rw [hfreeNew]; exact hstep.2.1.1

omit [LinearOrder V] in
/-- Every cube of `C(L)` over a triangle can be driven to the all-`+1` cube over a fixed
triangle. -/
theorem reflTransGen_move_posCube {L} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v, ∃ σ, IsTri L σ ∧ v ∈ σ) {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∀ (n : ℕ) (f : Cube V), IsTri L (freeSet f) → (negSet f).card ≤ n →
      Relation.ReflTransGen (Move L) f (posCube σ₀)
  | 0, f, hf, hn => by
      have hempty : negSet f = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      obtain ⟨g, hgfree, hgneg, hgpath⟩ :=
        exists_move_path (hdual _ _ hf hσ₀) f rfl
      have hgempty := Finset.subset_empty.1 (hempty ▸ hgneg)
      have : g = posCube σ₀ := by
        rw [eq_posCube_of_negSet_empty hgempty, hgfree]
      rwa [this] at hgpath
  | n + 1, f, hf, hn => by
      rcases (negSet f).eq_empty_or_nonempty with hempty | ⟨v, hv⟩
      · exact reflTransGen_move_posCube hdual hcover hσ₀ 0 f hf (by simp [hempty])
      · obtain ⟨τ, hτ, hvτ⟩ := hcover v
        obtain ⟨g, hgfree, hgneg, hgpath⟩ := exists_move_path (hdual _ _ hf hτ) f rfl
        have hvg : v ∉ negSet g := by
          intro hcon
          have hvfree : g v = CubeCoord.free := by
            have : v ∈ freeSet g := by rw [hgfree]; exact hvτ
            simpa using this
          rw [mem_negSet] at hcon
          rw [hvfree] at hcon
          exact CubeCoord.noConfusion hcon
        have hstrict :=
          Finset.card_lt_card ⟨hgneg, fun hcon => hvg (hcon hv)⟩
        have hgtri : IsTri L (freeSet g) := by rw [hgfree]; exact hτ
        have : (negSet g).card ≤ n := by omega
        exact hgpath.trans (reflTransGen_move_posCube hdual hcover hσ₀ n g hgtri this)

omit [LinearOrder V] in
/-- **The adjacency graph of the three-cubes of `C(L)` is connected.**  The hypotheses are
the two combinatorial properties of a triangulated closed surface that the paper uses: the
dual graph of `L` is connected, and every vertex of `L` lies in a triangle. -/
theorem reflTransGen_move {L} (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' →
      Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) {f g}
    (hf : IsTri L (freeSet f)) (hg : IsTri L (freeSet g)) :
    Relation.ReflTransGen (Move L) f g := by
  have hfp := reflTransGen_move_posCube hdual hcover hf (negSet f).card f hf le_rfl
  have hgp := reflTransGen_move_posCube hdual hcover hf (negSet g).card g hg le_rfl
  have hgp_rev : Relation.ReflTransGen (Move L) (posCube (freeSet f)) g := by
    exact Relation.ReflTransGen.mono (fun _ _ (step : Move L _ _) => step.symm) _ _
      (Relation.ReflTransGen.swap _ _ hgp)
  exact hfp.trans hgp_rev

end

namespace ASC

open Relation

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

/-! ### Flags -/

omit [Fintype P] [DecidableEq P] in
/-- The ranks of a two-step chain in a two-dimensional cell poset are `0, 1, 2`. -/
theorem SurfaceRank.rk_flag (S : SurfaceRank P) {x y z} (hxy : x < y) (hyz : y < z) :
    S.rk x = 0 ∧ S.rk y = 1 ∧ S.rk z = 2 := by
  have h1 := S.rk_lt_of_lt hxy
  have h2 := S.rk_lt_of_lt hyz
  have h3 := S.rk_le_two z
  omega

omit [Fintype P] in
/-- A flag spans a triangle of the order complex. -/
theorem isTri_of_flag {v e f} (hve : v < e) (hef : e < f) :
    IsTri (orderComplex P) ({v, e, f} : Finset P) := by
  refine ⟨?_, ?_⟩
  · rw [mem_orderComplex]
    have :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simpa [Finset.coe_insert] using this
  · grind

omit [Fintype P] in
/-- **Every triangle of the order complex is a flag.** -/
theorem orderComplex_exists_flag_of_isTri {σ : Finset P}
    (h : IsTri (orderComplex P) σ) :
    ∃ v e f, v < e ∧ e < f ∧ σ = ({v, e, f} : Finset P) := by
  obtain ⟨hface, hcard⟩ := h
  have hchain := (mem_orderComplex).1 hface
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have hmem : ∀ x ∈ ({a, b, c} : Finset P), x ∈ (({a, b, c} : Finset P) : Set P) := by simp_all
  have cmp : ∀ x ∈ ({a, b, c} : Finset P), ∀ y ∈ ({a, b, c} : Finset P), x ≠ y →
      x < y ∨ y < x := by
    intro x hx y hy hxy
    rcases hchain (hmem x hx) (hmem y hy) hxy with h | h
    · simp_all [lt_of_le_of_ne]
    · grind [lt_of_le_of_ne]
  grind

/-! ### Adjacent flags -/

omit [Fintype P] in
/-- Two flags over the same edge and face, with different vertices, are adjacent. -/
theorem triAdj_vtx {v v' e f} (hve : v < e) (hef : e < f) (hv'e : v' < e) (hvv' : v ≠ v') :
    TriAdj (orderComplex P) ({v, e, f} : Finset P) ({v', e, f} : Finset P) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hv'e hef, ?_⟩
  grind

/-- Two flags over the same vertex and face, with different edges, are adjacent. -/
theorem triAdj_edge {v e e' f} (hve : v < e) (hef : e < f) (hve' : v < e') (he'f : e' < f)
    (hee' : e ≠ e') :
    TriAdj (orderComplex P) ({v, e, f} : Finset P) ({v, e', f} : Finset P) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hve' he'f, ?_⟩
  grind

/-- Two flags over the same vertex and edge, with different faces, are adjacent. -/
theorem triAdj_face {v e f f'} (hve : v < e) (hef : e < f) (hef' : e < f') (hff' : f ≠ f') :
    TriAdj (orderComplex P) ({v, e, f} : Finset P) ({v, e, f'} : Finset P) := by
  refine ⟨isTri_of_flag hve hef, isTri_of_flag hve hef', ?_⟩
  grind

/-! ### The two global conditions -/

/-- Two faces are adjacent when they share an edge. -/
def FaceAdj (S : SurfaceRank P) (f f' : P) : Prop := ∃ e, S.rk e = 1 ∧ e < f ∧ e < f'

/-- **The faces of the cell structure are connected through shared edges.** -/
def FacesConnected (S : SurfaceRank P) : Prop :=
  ∀ f f', S.rk f = 2 → S.rk f' = 2 → ReflTransGen (FaceAdj S) f f'

/-- **Two distinct vertices of a face are joined by an edge of that face.**  This holds for a
face with three vertices; it is what makes the flags of a fixed face connected. -/
def FaceEdges (S : SurfaceRank P) : Prop :=
  ∀ v v' f, S.rk v = 0 → S.rk v' = 0 → S.rk f = 2 → v < f → v' < f → v ≠ v' →
    ∃ e, v < e ∧ v' < e ∧ e < f

namespace SurfaceRank

variable (S : SurfaceRank P)

/-- A face of rank two carries a flag. -/
theorem exists_flag_of_rk_two {f} (hf : S.rk f = 2) :
    ∃ v e, S.rk v = 0 ∧ v < e ∧ e < f := by
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf
  tauto

/-- **The flags of a fixed face are connected in the dual graph.** -/
theorem conn_in_face (hfe : FaceEdges S) {f v e v' e'} (hf : S.rk f = 2)
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f : e' < f) :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f} : Finset P) := by
  by_cases hvv' : v = v'
  · subst hvv'
    by_cases hee' : e = e'
    · grind
    · simp_all [ReflTransGen.single, triAdj_edge]
  · obtain ⟨e'', hve'', hv'e'', he''f⟩ :=
      hfe v v' f hv hv' hf (hve.trans hef) (hv'e'.trans he'f) hvv'
    have s1 : ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P)
        ({v, e'', f} : Finset P) := by
      by_cases h : e = e''
      · grind
      · simp_all [ReflTransGen.single, triAdj_edge]
    have s2 :=
      ReflTransGen.single (triAdj_vtx hve'' he''f hv'e'' hvv')
    have s3 : ReflTransGen (TriAdj (orderComplex P)) ({v', e'', f} : Finset P)
        ({v', e', f} : Finset P) := by
      by_cases h : e'' = e'
      · grind
      · simp_all [ReflTransGen.single, triAdj_edge]
    exact (s1.trans s2).trans s3

/-- Crossing a shared edge: any flag of `f` is connected to any flag of an adjacent face `f'`. -/
theorem conn_face_step (hfe : FaceEdges S) {f f' v e v' e'} (hadj : FaceAdj S f f')
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f'} : Finset P) := by
  obtain ⟨d, hd, hdf, hdf'⟩ := hadj
  have hf : S.rk f = 2 := by have := S.rk_lt_of_lt hdf; have := S.rk_le_two f; omega
  have hf' : S.rk f' = 2 := by have := S.rk_lt_of_lt hdf'; have := S.rk_le_two f'; omega
  obtain ⟨w, -, -, hwd, -, -⟩ := S.two_vertices d hd
  have hw : S.rk w = 0 := by have := S.rk_lt_of_lt hwd; omega
  have s1 := S.conn_in_face hfe hf hv hve hef hw hwd hdf
  have s2 : ReflTransGen (TriAdj (orderComplex P)) ({w, d, f} : Finset P)
      ({w, d, f'} : Finset P) := by
    by_cases hff' : f = f'
    · grind
    · simp_all [ReflTransGen.single, triAdj_face]
  have s3 := S.conn_in_face hfe hf' hw hwd hdf' hv' hv'e' he'f'
  exact (s1.trans s2).trans s3

/-- Flags over faces joined by a chain of adjacent faces are connected. -/
theorem conn_along_faces (hfe : FaceEdges S) {f f'} (hchain : ReflTransGen (FaceAdj S) f f')
    (hf : S.rk f = 2) {v e v' e'}
    (hv : S.rk v = 0) (hve : v < e) (hef : e < f)
    (hv' : S.rk v' = 0) (hv'e' : v' < e') (he'f' : e' < f') :
    ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({v', e', f'} : Finset P) := by
  have key : ∀ {b}, ReflTransGen (FaceAdj S) f b → ∀ x y, S.rk x = 0 → x < y → y < b →
      ReflTransGen (TriAdj (orderComplex P)) ({v, e, f} : Finset P) ({x, y, b} : Finset P) := by
    intro b hb
    induction hb with
    | refl =>
        intro x y hx hxy hyb
        exact S.conn_in_face hfe hf hv hve hef hx hxy hyb
    | @tail c d hfc hcd ih =>
        intro x y hx hxy hyd
        obtain ⟨g, hg, hgc, -⟩ := id hcd
        have hc : S.rk c = 2 := by
          have := S.rk_lt_of_lt hgc
          have := S.rk_le_two c
          omega
        obtain ⟨w, d', hw, hwd', hd'c⟩ := S.exists_flag_of_rk_two hc
        exact (ih w d' hw hwd' hd'c).trans
          (S.conn_face_step hfe hcd hw hwd' hd'c hx hxy hyd)
  simp_all

/-- **The dual graph of the order complex is connected.** -/
theorem dual_connected (hfe : FaceEdges S) (hfc : FacesConnected S) :
    ∀ σ σ' : Finset P, IsTri (orderComplex P) σ → IsTri (orderComplex P) σ' →
      ReflTransGen (TriAdj (orderComplex P)) σ σ' := by
  intro σ σ' hσ hσ'
  obtain ⟨v, e, f, hve, hef, rfl⟩ := orderComplex_exists_flag_of_isTri hσ
  obtain ⟨v', e', f', hv'e', he'f', rfl⟩ := orderComplex_exists_flag_of_isTri hσ'
  obtain ⟨hv, -, hf⟩ := S.rk_flag hve hef
  obtain ⟨hv', -, hf'⟩ := S.rk_flag hv'e' he'f'
  exact S.conn_along_faces hfe (hfc f f' hf hf') hf hv hve hef hv' hv'e' he'f'

end SurfaceRank

end ASC

section
open Finset
instance : Fintype CubeCoord :=
  ⟨{CubeCoord.free, CubeCoord.pos, CubeCoord.neg}, fun x => by cases x <;> decide⟩

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The three-cubes of `C(L)`: the top cells of the complex. -/
def topCubes (L : ASC V) : Finset (Cube V) :=
  univ.filter fun f => IsTri L (freeSet f)

open scoped Classical in
@[simp] theorem mem_topCubes {L : ASC V} {f : Cube V} :
    f ∈ topCubes L ↔ IsTri L (freeSet f) := by
  simp [topCubes]

open scoped Classical in
/-- The codimension one faces used in the collapse of `M`, and the three-cubes containing
each of them: a square `g` lies in its cofaces, and the cut face attached to the truncated
corner cube over a triangle `σ` lies in that cube alone. -/
def spineInc (L : ASC V) : Cube V ⊕ Finset V → Finset (Cube V)
  | Sum.inl g => if (freeSet g).card = 2 then cofaces L g else ∅
  | Sum.inr σ => if IsTri L σ then {posCube σ} else ∅

open scoped Classical in
/-- **Every codimension one face lies in at most two three-cubes.**  For squares this is the
incidence count of Lemma 3.2 ("every square meets exactly two three-cubes, because every
edge of `L` meets two triangles"); a cut face lies in the single cube it truncates. -/
theorem spineInc_card_le_two {L}
    (hedge : ∀ e : Finset V, e.card = 2 →
      ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2)
    f : (spineInc L f).card ≤ 2 := by
  cases f with
  | inl g =>
      by_cases hg : (freeSet g).card = 2
      · simp [spineInc, if_pos hg]
        rw [card_cofaces]
        exact hedge _ hg
      · simp [spineInc, hg]
  | inr σ =>
      by_cases hσ : IsTri L σ <;> simp [spineInc, hσ]

/-- A move keeps a cube among the three-cubes: it exchanges one free coordinate for
another, so the dimension is unchanged. -/
theorem mem_topCubes_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) : g ∈ topCubes L := by
  obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', hagree, -, hgL⟩ := h
  rw [mem_topCubes] at hf ⊢
  refine ⟨hgL, ?_⟩
  -- `freeSet g = insert c' ((freeSet f).erase c)`
  have hset : freeSet g = insert c' ((freeSet f).erase c) := by
    ext v
    simp
    constructor
    · intro hv
      by_cases hvc' : v = c'
      · exact Or.inl hvc'
      · grind
    · rintro (rfl | ⟨hvc, hv⟩)
      · exact hgc'
      · grind
  have hc : c ∈ freeSet f := by simpa using hfc
  have hc' : c' ∉ (freeSet f).erase c := by simp_all
  rw [hset, Finset.card_insert_of_notMem hc', Finset.card_erase_of_mem hc, hf.2]

/-- **A move is an adjacency of the collapse**: the two cubes are distinct and share a
square. -/
theorem adj_of_move {L : ASC V} {f g : Cube V} (h : Move L f g)
    (hf : f ∈ topCubes L) (hg : g ∈ topCubes L) :
    Collapse.Adj (spineInc L) f g := by
  obtain ⟨s, ⟨j, hsj, hfs⟩, ⟨k, hsk, hgs⟩⟩ := h.shares_square
  have hfree : freeSet f = insert j (freeSet s) := by
    rw [hfs, freeSet_update_free]
  have hjs : j ∉ freeSet s := by simpa using hsj
  have hcard : (freeSet s).card = 2 := by
    have := (mem_topCubes.1 hf).2
    rw [hfree, Finset.card_insert_of_notMem hjs] at this
    omega
  have hne : f ≠ g := by
    obtain ⟨c, c', hcc, hfc, hfc', hgc, hgc', -, -, -⟩ := h
    intro hfg
    rw [hfg] at hfc
    exact hgc hfc
  refine ⟨hne, Sum.inl s, ?_, ?_⟩
  · simp [spineInc, if_pos hcard]
    exact mem_cofaces.2 ⟨j, hsj, by rw [← hfree]; exact (mem_topCubes.1 hf).1, hfs⟩
  · simp [spineInc, if_pos hcard]
    refine mem_cofaces.2 ⟨k, hsk, ?_, hgs⟩
    have : freeSet g = insert k (freeSet s) := by rw [hgs, freeSet_update_free]
    rw [← this]
    exact (mem_topCubes.1 hg).1

/-- **The adjacency graph of the three-cubes of `C(L)` is connected**, in the form required
by the collapse theorem. -/
theorem connected_topCubes {L : ASC V}
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ) :
    Collapse.Connected (spineInc L) (topCubes L) := by
  intro f hf g hg
  have hpath :=
    reflTransGen_move hdual hcover (mem_topCubes.1 hf) (mem_topCubes.1 hg)
  -- transport the path to the relation restricted to the three-cubes
  have key : ∀ {a b : Cube V}, Relation.ReflTransGen (Move L) a b → a ∈ topCubes L →
      b ∈ topCubes L ∧ Relation.ReflTransGen
        (fun x y => x ∈ topCubes L ∧ y ∈ topCubes L ∧ Collapse.Adj (spineInc L) x y) a b := by
    intro a b hab ha
    induction hab with
    | refl => tauto
    | tail hxy hyz ih => grind [mem_topCubes_of_move, adj_of_move]
  simp_all

/-- The cut face of the truncated corner cube over a triangle `σ` is free: that cube is the
only three-cube containing it. -/
theorem hasFreeFace_posCube {L : ASC V} {σ : Finset V} (hσ : IsTri L σ) :
    Collapse.HasFreeFace (spineInc L) (topCubes L) (posCube σ) := by
  refine ⟨Sum.inr σ, ?_⟩
  have hmem : posCube σ ∈ topCubes L := by simp_all
  simp only [Collapse.IsFree, spineInc, if_pos hσ]
  simp_all

open scoped Classical in
/-- **Lemma 3.2 (ii) in the explicit model.**  For a simplicial complex `L` each of whose
edges lies in at most two triangles, whose dual graph is connected and each of whose
vertices lies in a triangle, all three-cubes of the truncated complex
`M = C(L) ∖ (neighbourhood of the corner)` can be removed by elementary collapses: the
spanning-tree argument of the paper is carried out, and `M` collapses onto a
two-dimensional spine. -/
theorem exists_spine_collapse {L : ASC V}
    (hedge : ∀ e : Finset V, e.card = 2 →
      ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v : V, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l : List (Cube V), Collapse.IsCollapse (spineInc L) l (topCubes L) := by
  refine Collapse.exists_isCollapse_of_connected (spineInc_card_le_two hedge)
    (connected_topCubes hdual hcover) (t₀ := posCube σ₀) ?_ (hasFreeFace_posCube hσ₀)
  simp_all

/-! ### The incidence hypothesis from the closed surface condition -/

open scoped Classical in
/-- If every edge of `L` lies in exactly two triangles, then the incidence hypothesis of the
collapse holds: an edge is enlarged to a triangle by at most two vertices.  (An `e` which is
not a face of `L` is enlarged by none.) -/
theorem hedge_of_edgeInTwoTriangles {L : ASC V} (h : ASC.EdgeInTwoTriangles L)
    (e : Finset V) (he : e.card = 2) :
    ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces).card ≤ 2 := by
  by_cases hef : e ∈ L.faces
  · obtain ⟨v₁, v₂, -, -, -, huniq⟩ := h e hef he
    refine le_trans (Finset.card_le_card (?_ : _ ⊆ ({v₁, v₂} : Finset V))) (by
      simpa [Finset.card_singleton] using Finset.card_insert_le v₁ {v₂})
    intro j hj
    simp at hj
    rcases huniq j ⟨hj.1, hj.2⟩ with rfl | rfl <;> simp
  · have : ((univ.filter fun j => j ∉ e).filter fun j => insert j e ∈ L.faces) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 ?_
      intro j _ hcon
      exact hef (L.down_closed hcon (Finset.subset_insert _ _))
    rw [this]
    simp

open scoped Classical in
/-- **The collapse of Lemma 3.2 (ii) for a closed surface `L`.**  This is
`FiniteChains.exists_spine_collapse` with the incidence hypothesis replaced by the closed
surface condition itself. -/
theorem exists_spine_collapse_of_surface {L} (hsurf : ASC.EdgeInTwoTriangles L)
    (hdual : ∀ σ σ', IsTri L σ → IsTri L σ' → Relation.ReflTransGen (TriAdj L) σ σ')
    (hcover : ∀ v, ∃ σ, IsTri L σ ∧ v ∈ σ)
    {σ₀ : Finset V} (hσ₀ : IsTri L σ₀) :
    ∃ l, Collapse.IsCollapse (spineInc L) l (topCubes L) :=
  exists_spine_collapse (hedge_of_edgeInTwoTriangles hsurf) hdual hcover hσ₀

/-! ### A nonempty instance: the boundary of the tetrahedron -/
end

section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
def cubeBdry (t : Cube V) : Cube V ⊕ Finset V → ℤ :=
  Sum.elim (fun g => bdry (fun f => if f = t then 1 else 0) g)
    (fun τ => cutSign τ * (if posCube τ = t then 1 else 0))

theorem cubeBdry_inl (t g : Cube V) :
    cubeBdry t (Sum.inl g)
      = ∑ j ∈ univ.filter (fun j => g j ≠ CubeCoord.free),
          incid g j * (if Function.update g j CubeCoord.free = t then 1 else 0) := rfl

theorem cubeBdry_inr t (τ : Finset V) :
    cubeBdry t (Sum.inr τ) = cutSign τ * (if posCube τ = t then 1 else 0) := rfl

/-- Freeing a coordinate of a square determines that coordinate: distinct coordinates give
distinct cubes above it. -/
theorem update_free_injective {g : Cube V} {j k : V} (hj : g j ≠ CubeCoord.free)
    (h : Function.update g j CubeCoord.free = Function.update g k CubeCoord.free) : j = k := by
  by_contra hjk
  have hval := congrFun h j
  simp_all


/-- **The boundary of a three-cube on a square face is `±1` when the cube lies above that
face.** -/
theorem cubeBdry_inl_eq_unit {L : ASC V} {g t : Cube V} (ht : t ∈ cofaces L g) :
    cubeBdry t (Sum.inl g) = 1 ∨ cubeBdry t (Sum.inl g) = -1 := by
  obtain ⟨j, hj, -, rfl⟩ := mem_cofaces.1 ht
  have hmem : j ∈ univ.filter (fun k => g k ≠ CubeCoord.free) := by simp [hj]
  rw [cubeBdry_inl, Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
    have hs : (g j).sgn = 1 ∨ (g j).sgn = -1 := by
      rcases h : g j with _ | _ | _
      · exact absurd h hj
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases Nat.even_or_odd ((freeSet g).filter (fun i => i < j)).card with he | ho
    · rw [incid, he.neg_one_pow, one_mul]
      exact hs
    · rw [incid, ho.neg_one_pow]
      rcases hs with h | h <;> rw [h] <;> simp
  · intro k hk hkj
    have hk' : g k ≠ CubeCoord.free := by simpa using hk
    rw [if_neg, mul_zero]
    intro hcon
    exact hkj (update_free_injective hk' hcon)
  · tauto

/-- **A three-cube not lying above a square has zero boundary coefficient there.** -/
theorem cubeBdry_inl_eq_zero {L : ASC V} {g t : Cube V} (htop : t ∈ topCubes L)
    (ht : t ∉ cofaces L g) : cubeBdry t (Sum.inl g) = 0 := by
  rw [cubeBdry_inl]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : g j ≠ CubeCoord.free := by simpa using hj
  rw [if_neg, mul_zero]
  intro hcon
  refine ht (mem_cofaces.2 ⟨j, hj', ?_, hcon.symm⟩)
  have hfree : freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rw [← hfree, hcon]
  exact (mem_topCubes.1 htop).1

/-- **The boundary of the truncated corner cube over a triangle on its cut face is `-1`.** -/
theorem cubeBdry_inr_eq_neg_one {τ : Finset V} (hτ : τ.card = 3) :
    cubeBdry (posCube τ) (Sum.inr τ) = -1 := by simp_all [cubeBdry_inr, mul_one, cutSign]

/-- A three-cube other than the truncated corner cube over `τ` has zero coefficient on the
cut face of `τ`. -/
theorem cubeBdry_inr_eq_zero {t} {τ : Finset V} (h : t ≠ posCube τ) :
    cubeBdry t (Sum.inr τ) = 0 := by
  rw [cubeBdry_inr, if_neg (Ne.symm h), mul_zero]

/-! ### From a combinatorial collapse to a chain collapse -/

/-- A collapse removes every cell of the collapsed set. -/
theorem Collapse.mem_list_of_isCollapse {T F : Type*} [DecidableEq T] {inc : F → Finset T}
    {l} {S} (h : Collapse.IsCollapse inc l S) : ∀ t ∈ S, t ∈ l := by
  induction l generalizing S with
  | nil =>
      intro t ht
      rw [show S = ∅ from h] at ht
      exact absurd ht (Finset.notMem_empty t)
  | cons u l ih =>
      obtain ⟨huS, -, hrest⟩ := h
      intro t ht
      by_cases htu : t = u
      · exact htu ▸ List.mem_cons_self
      · aesop

/-! ### The boundary of a three-chain, cell by cell -/

/-- The boundary of a three-chain of the truncated complex, written as the combination of the
boundaries of its three-cubes. -/
theorem bdryT_eq_sum {c : Cube V → ℤ} {S : Finset (Cube V)} (hc : ∀ t, c t ≠ 0 → t ∈ S)
    (f : Cube V ⊕ Finset V) :
    Sum.elim (bdryT (c, 0)).1 (bdryT (c, 0)).2 f = ∑ t ∈ S, c t * cubeBdry t f := by
  cases f with
  | inl g =>
      show bdry c g = _
      rw [bdry]
      have hswap : ∑ t ∈ S, c t * cubeBdry t (Sum.inl g)
          = ∑ j ∈ univ.filter (fun j => g j ≠ CubeCoord.free),
              incid g j * c (Function.update g j CubeCoord.free) := by
        simp only [cubeBdry_inl, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ∀ t ∈ S, c t * (incid g j * if Function.update g j CubeCoord.free = t then 1
            else 0) = if t = Function.update g j CubeCoord.free then
              c t * incid g j else 0 := by
          intro t _
          by_cases htj : t = Function.update g j CubeCoord.free
          · subst htj; simp
          · grind
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' S
          (Function.update g j CubeCoord.free) (fun t => c t * incid g j)]
        by_cases hmem : Function.update g j CubeCoord.free ∈ S
        · grind
        · grind
      rw [hswap]
  | inr τ =>
      show cutSign τ * c (posCube τ) + simpBdry 0 τ = _
      have hz : simpBdry (0 : Finset V → ℤ) τ = 0 := by simp [simpBdry]
      rw [hz, add_zero]
      have : ∀ t ∈ S, c t * cubeBdry t (Sum.inr τ)
          = if t = posCube τ then cutSign τ * c t else 0 := by
        intro t _
        rw [cubeBdry_inr]
        by_cases htp : t = posCube τ
        · subst htp; ring_nf; simp
        · grind
      rw [Finset.sum_congr rfl this,
        Finset.sum_ite_eq' S (posCube τ) (fun t => cutSign τ * c t)]
      by_cases hmem : posCube τ ∈ S
      · rw [if_pos hmem]
      · grind

/-! ### Lemma 3.3 (iii) after the collapse -/

/-- **The cut surface collapses to the zero chain.**  Let `o` be the fundamental cycle of an
oriented triangulated closed surface `L`, so that the cut surface of the truncated complex
`M = C(L) ∖ (neighbourhood of the corner)` carries the cycle `-o` on its cut cells.  Then
after the collapse of all three-cubes of `M` — the collapse of Lemma 3.3 (ii) — the cellular
chain of the cut surface is zero.  This is Lemma 3.3 (iii) in the form used by the capping
argument of (B3): the image of `[Σ_q]` in the two-dimensional spine is the zero chain. -/
theorem cutSurface_cmap_eq_zero {L} {o : Finset V → ℤ} (hcyc : simpBdry o = 0)
    (hsupp : ∀ σ : Finset V, σ.card ≠ 3 → o σ = 0)
    (hfaces : ∀ σ : Finset V, σ ∉ L.faces → o σ = 0)
    {l} (hl : Collapse.IsCollapse (spineInc L) l (topCubes L))
    {lp} (hmap : lp.map Prod.fst = l)
    (hchain : CollapseChain.IsChainCollapse (cubeBdry (V := V)) lp) :
    CollapseChain.cmap (cubeBdry (V := V)) lp (Sum.elim 0 (fun τ => -o τ)) = 0 := by
  have hc : ∀ t, cubeChain o t ≠ 0 → t ∈ topCubes L := by
    intro t ht
    rw [mem_topCubes]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      exact ht (by simp [cubeChain, hfaces _ hcon])
    · by_contra hcon
      exact ht (by simp [cubeChain, hsupp _ hcon])
  have hx : ∀ f,
      Sum.elim (0 : Cube V → ℤ) (fun τ => -o τ) f
        = ∑ t ∈ topCubes L, cubeChain o t * cubeBdry t f := by
    intro f
    rw [← bdryT_eq_sum hc f, cutSurface_isBoundary hcyc hsupp]
    cases f <;> rfl
  have hsub : ∀ t ∈ topCubes L, ∃ f, (t, f) ∈ lp := by
    intro t ht
    have htl := Collapse.mem_list_of_isCollapse hl t ht
    rw [← hmap] at htl
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 htl
    exact ⟨p.2, by rw [← hp1]; simpa using hp⟩
  exact CollapseChain.cmap_eq_zero_of_isBoundary hchain hsub hx
end

end FiniteChains

section
/-! Group-valued edge labels and path choices. These read actual edge-path
homotopy classes and will detect the two factors in the descent pushout.
Unverified source. -/

open scoped Classical


namespace FiniteChains.Comb
variable {X Y : Complex2.{u}} {G : Type v} [Group G]

namespace EdgeLabels
def germ (w : X.E → G) (e : X.E × Bool) : G := if e.2 then w e.1 else (w e.1)⁻¹
def read (w : X.E → G) (p : List (X.E × Bool)) : G := (p.map (germ w)).prod

@[simp] theorem read_cons (w : X.E → G) e p :
    read w (e :: p) = germ w e * read w p := rfl
theorem read_append (w : X.E → G) p q :
    read w (p ++ q) = read w p * read w q := by simp [read, List.prod_append]
theorem germ_rev (w : X.E → G) e : germ w (revGerm e) = (germ w e)⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [germ, revGerm]

theorem read_cancels (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {p q} (h : Cancels X p q) : read w p = read w q := by
  rcases h with ⟨a, b, e, rfl, rfl⟩ | ⟨a, b, f, rfl, rfl⟩
  · simp [read_append, read_cons, germ_rev]
  · simp_all [read_append]

theorem read_htpy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1)
    {a b} {p q} (h : Htpy X a b p q) : read w p = read w q := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
      rcases hs with hs | hs
      · exact ih.trans (read_cancels w hw hs.2.2)
      · exact ih.trans (read_cancels w hw hs.2.2).symm

def monodromy (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1) (a : X.V) : Pi1 X a →* G where
  toFun := Quotient.lift (fun p => read w p.val) (fun _ _ h => read_htpy w hw h)
  map_one' := rfl
  map_mul' := by rintro ⟨p⟩ ⟨q⟩; exact read_append w p.val q.val

theorem read_mapPath (w : Y.E → G) (f : Hom X Y) (p : List (X.E × Bool)) :
    read w (mapPath f p) = read (w ∘ f.onE) p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [mapPath, List.map_cons, read_cons] at *; rw [ih]; rfl

theorem read_potential (w : X.E → G) (v : X.V → G)
    (hw : ∀ e, w e = (v (X.src e))⁻¹ * v (X.tgt e))
    {p} {a b} (hp : IsPath X.src X.tgt p a b) :
    read w p = (v a)⁻¹ * v b := by
  have hg (e : X.E × Bool) : germ w e =
      (v (germSrc X.src X.tgt e))⁻¹ * v (germTgt X.src X.tgt e) := by
    rcases e with ⟨e, b⟩
    cases b <;> simp [germ, germSrc, germTgt, hw, mul_inv_rev]
  induction p generalizing a with
  | nil => aesop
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

def choose (hc : IsConnected X) (a : X.V) : RootPaths X a where
  path b := if b = a then [] else Classical.choose (hc a b)
  valid b := by
    split
    · rename_i h; cases h; rfl
    · exact Classical.choose_spec (hc a b)
  at_root := by simp

def conjugate (p : List (X.E × Bool)) (b c : X.V) := r.path b ++ p ++ revPath (r.path c)

theorem conjugate_valid {p} {b c} (hp : IsPath X.src X.tgt p b c) :
    IsPath X.src X.tgt (r.conjugate p b c) a a :=
  isPath_append_iff.mpr ⟨c, isPath_append_iff.mpr ⟨b, r.valid b, hp⟩, isPath_revPath (r.valid c)⟩

def classOf {p} {b c} (hp : IsPath X.src X.tgt p b c) : Pi1 X a :=
  Pi1.mk ⟨r.conjugate p b c, r.conjugate_valid hp⟩

theorem classOf_htpy {p q : List (X.E × Bool)} {b c : X.V}
    (hp : IsPath X.src X.tgt p b c) (hq : IsPath X.src X.tgt q b c)
    (h : Htpy X b c p q) : r.classOf hp = r.classOf hq :=
  Quotient.sound (h.congr_append (r.valid b) (isPath_revPath (r.valid c)))

@[simp] theorem classOf_nil b : r.classOf (p := []) (b := b) (c := b) rfl = 1 := by
  apply Quotient.sound
  change Htpy X a a _ _
  simpa [loopSetoid, Pi1, Loop, conjugate] using htpy_append_revPath (r.valid b)

theorem classOf_mul {p q : List (X.E × Bool)} {b c d : X.V}
    (hp : IsPath X.src X.tgt p b c) (hq : IsPath X.src X.tgt q c d) :
    r.classOf hp * r.classOf hq = r.classOf (isPath_append_iff.mpr ⟨c, hp, hq⟩) := by
  apply Quotient.sound
  change Htpy X a a _ _
  have h := (htpy_revPath_append (r.valid c)).congr_append
    (isPath_append_iff.mpr ⟨b, r.valid b, hp⟩)
    (isPath_append_iff.mpr ⟨d, hq, isPath_revPath (r.valid d)⟩)
  simpa [loopSetoid, Pi1, Loop, conjugate, List.append_assoc] using h

theorem classOf_rev {p : List (X.E × Bool)} {b c : X.V} (hp : IsPath X.src X.tgt p b c) :
    r.classOf (isPath_revPath hp) = (r.classOf hp)⁻¹ := by
  apply Quotient.sound
  simp only [conjugate, revPath_append, revPath_revPath, List.append_assoc]
  exact Htpy.refl _

def edge (e : X.E) : Pi1 X a := r.classOf (isPath_single (e, true))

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
      rw [EdgeLabels.read_cons, r.germ_classOf, ih hp]
      exact r.classOf_mul (isPath_single e) hp

theorem edge_rel (f : X.F) : EdgeLabels.read r.edge (X.att f) = 1 := by
  rw [r.read_classOf (X.att_isLoop f)]
  have h : Htpy X (X.base f) (X.base f) (X.att f) [] :=
    Htpy.of_step ⟨X.att_isLoop f, rfl, Or.inr ⟨[], [], f, by simp, rfl⟩⟩
  exact (r.classOf_htpy (q := []) (X.att_isLoop f) rfl h).trans (r.classOf_nil _)

theorem read_loop (p : Loop X a) : EdgeLabels.read r.edge p.val = Pi1.mk p := by
  rw [r.read_classOf p.property]
  apply Quotient.sound
  simp only [conjugate, r.at_root, List.nil_append, revPath_nil, List.append_nil]
  exact Htpy.refl _

end RootPaths
end FiniteChains.Comb
end

section
/-!
# Words with vanishing exponent sums are products of commutators

Rule 3 of Section 3.4 factors a word `r⁰` with zero exponent sums in every
generator as a product `∏_{h=1}^q [u_h, v_h]`, padding with `[1,1]` until
`q ≥ 2`.  The paper gives an explicit sorting algorithm; what the construction
actually uses is the existence of such a factorization, i.e. that the kernel of
the exponent-sum homomorphism on a free group is its commutator subgroup.
-/


open scoped commutatorElement

namespace FiniteChains

variable {α : Type*} [DecidableEq α]

/-- The total exponent-sum homomorphism of a free group. -/
def expSumTotal : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (Finsupp.single k (1 : ℤ))

theorem expSumTotal_apply (w : FreeGroup α) (i : α) :
    Multiplicative.toAdd (expSumTotal w) i = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp [expSumTotal]
  | of k =>
      simp [expSumTotal, expSum, FreeGroup.lift_apply_of, Finsupp.single_apply, eq_comm]
  | inv_of k h => simp_all
  | mul u v hu hv => simp_all

/-- A word with vanishing exponent sums lies in the commutator subgroup. -/
theorem mem_commutator_of_expSum_eq_zero w
    (h : ∀ i, Multiplicative.toAdd (expSum i w) = 0) :
    w ∈ commutator (FreeGroup α) := by
  have hw : expSumTotal w = 1 := by
    have h0 : Multiplicative.toAdd (expSumTotal w) = 0 := by grind [expSumTotal_apply]
    simpa using h0
  -- the retraction of the abelianization onto the free abelian group on the generators
  set psi :=
    MonoidHom.mk' (fun x => Additive.toMul
        (Finsupp.liftAddHom
          (fun k => (zmultiplesHom (Additive (Abelianization (FreeGroup α))))
            (Additive.ofMul (Abelianization.of (FreeGroup.of k))))
          (Multiplicative.toAdd x)))
      (fun x y => by simp [map_add]) with hpsi
  set phi : Abelianization (FreeGroup α) →* Multiplicative (α →₀ ℤ) :=
    Abelianization.lift expSumTotal with hphi
  have hcomp : psi.comp phi = MonoidHom.id (Abelianization (FreeGroup α)) := by
    refine Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun k => ?_)
    simp [hpsi, hphi, expSumTotal, FreeGroup.lift_apply_of]
  have hof : Abelianization.of w = 1 := by
    have h1 : phi (Abelianization.of w) = 1 := by simp [hphi, hw]
    calc Abelianization.of w
        = psi (phi (Abelianization.of w)) := by
          rw [← MonoidHom.comp_apply, hcomp, MonoidHom.id_apply]
      _ = 1 := by rw [h1, map_one]
  rwa [show Abelianization.of w = QuotientGroup.mk' (commutator (FreeGroup α)) w from rfl,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hof

/-- **Rule 3 of Section 3.4.**  A word with vanishing exponent sums in every generator is a
product of `q ≥ 2` commutators, as required before substituting a block `B_q`. -/
theorem exists_commutator_factorization w
    (h : ∀ i : α, Multiplicative.toAdd (expSum i w) = 0) :
    ∃ (q : ℕ) (u v : Fin q → FreeGroup α), 2 ≤ q ∧
      w = (List.ofFn fun j : Fin q => ⁅u j, v j⁆).prod := by
  have hw := mem_commutator_of_expSum_eq_zero w h
  have hsub : w ∈ Submonoid.closure (commutatorSet (FreeGroup α)) := by
    have h1 : w ∈ Submonoid.closure
        (commutatorSet (FreeGroup α) ∪ (commutatorSet (FreeGroup α))⁻¹) := by
      rw [← Subgroup.closure_toSubmonoid]
      rwa [commutator_eq_closure] at hw
    have h2 : (commutatorSet (FreeGroup α) ∪ (commutatorSet (FreeGroup α))⁻¹)
        = commutatorSet (FreeGroup α) := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx
        · obtain ⟨a, b, hab⟩ := hx
          exact ⟨b, a, by rw [← commutatorElement_inv, hab, inv_inv]⟩
      · exact fun hx => Or.inl hx
    rwa [h2] at h1
  obtain ⟨l, hl, hlp⟩ := Submonoid.exists_list_of_mem_closure hsub
  -- pad with two trivial commutators so that `q ≥ 2`
  set l' := l ++ [1, 1] with hl'
  have hmem : ∀ x ∈ l', ∃ ab : FreeGroup α × FreeGroup α, x = ⁅ab.1, ab.2⁆ := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, b, hab⟩ := hl x hx
      exact ⟨(a, b), hab.symm⟩
    · have : x = 1 := by
        rcases List.mem_cons.mp hx with h1 | h1
        · exact h1
        · simp_all
      exact ⟨(1, 1), by simp [this]⟩
  choose ab hab using hmem
  refine ⟨l'.length, fun j => (ab l'[(j : ℕ)] (List.getElem_mem j.2)).1,
    fun j => (ab l'[(j : ℕ)] (List.getElem_mem j.2)).2, ?_, ?_⟩
  · simp [hl']
  · have hofn : (List.ofFn fun j : Fin l'.length =>
        ⁅(ab l'[(j : ℕ)] (List.getElem_mem j.2)).1,
          (ab l'[(j : ℕ)] (List.getElem_mem j.2)).2⁆) = l' := by
      rw [show (fun j : Fin l'.length =>
          ⁅(ab l'[(j : ℕ)] (List.getElem_mem j.2)).1,
            (ab l'[(j : ℕ)] (List.getElem_mem j.2)).2⁆)
          = fun j : Fin l'.length => l'[(j : ℕ)] from
        funext fun j => (hab _ (List.getElem_mem j.2)).symm]
      exact List.ofFn_getElem
    rw [hofn, hl', List.prod_append, hlp]
    simp

end FiniteChains
end

section
/-! Actual continuous realizations of finite oriented edge words. The open
cover criterion retains a finite word, not merely a replacement continuous
path. Pending Lean verification. -/

open scoped Classical unitInterval

namespace FiniteChains.ContinuousEdgeWords

variable {V E X : Type} [TopologicalSpace X]
  (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))

def germPath g : Path (v (Comb.germSrc src tgt g))
    (v (Comb.germTgt src tgt g)) :=
  match g with
  | (e, true) => edge e
  | (e, false) => (edge e).symm

/-- Read a genuinely composable finite list as a continuous path. -/
def realize : (l : List (E × Bool)) → {a b : V} →
    Comb.IsPath src tgt l a b → Path (v a) (v b)
  | [], a, _, h => (Path.refl (v a)).cast rfl (congrArg v h.symm)
  | g :: l, _, _, h =>
      ((germPath src tgt v edge g).cast (congrArg v h.1) rfl).trans
        (realize l h.2)


theorem realize_append (l m : List (E × Bool)) {a b c : V}
    (hl : Comb.IsPath src tgt l a b) (hm : Comb.IsPath src tgt m b c) :
    Path.Homotopic
      ((realize src tgt v edge l hl).trans (realize src tgt v edge m hm))
      (realize src tgt v edge (l ++ m) (hl.append hm)) := by
  induction l generalizing a with
  | nil =>
    subst b
    exact Path.Homotopic.refl_trans _
  | cons g l ih =>
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      ((Path.Homotopic.refl _).hcomp (ih hl.2))

def IsWord {a b} (p : Path (v a) (v b)) : Prop :=
  ∃ l, ∃ hl,
    Path.Homotopic p (realize src tgt v edge l hl)

theorem isWord_refl a : IsWord src tgt v edge (Path.refl (v a)) :=
  ⟨[], rfl, Path.Homotopic.refl _⟩

variable {src tgt v edge} in
theorem IsWord.trans {a b c : V} {p : Path (v a) (v b)} {q : Path (v b) (v c)}
    (hp : IsWord src tgt v edge p) (hq : IsWord src tgt v edge q) :
    IsWord src tgt v edge (p.trans q) := by
  obtain ⟨l, hl, hpl⟩ := hp
  obtain ⟨m, hm, hqm⟩ := hq
  exact ⟨l ++ m, hl.append hm,
    (hpl.hcomp hqm).trans (realize_append src tgt v edge l m hl hm)⟩

variable {src tgt v edge} in
theorem IsWord.of_homotopic {a b : V} {p q : Path (v a) (v b)}
    (hq : IsWord src tgt v edge q) (hpq : Path.Homotopic p q) :
    IsWord src tgt v edge p := by
  obtain ⟨l, hl, hq⟩ := hq
  exact ⟨l, hl, hpq.trans hq⟩

variable {src tgt v edge} in
theorem IsWord.pathCast {a b a' b'} {p}
    (hp : IsWord src tgt v edge p) (ha : a' = a) (hb : b' = b) :
    IsWord src tgt v edge (p.cast (congrArg v ha) (congrArg v hb)) := by
  subst a'
  subst b'
  exact hp

theorem isWord_concat {n} (a : Fin (n + 1) → V)
    (G : ∀ i : Fin n, Path (v (a i.castSucc)) (v (a i.succ)))
    (hG : ∀ i, IsWord src tgt v edge (G i)) :
    IsWord src tgt v edge (Path.concat (v ∘ a) G) := by
  induction n with
  | zero => simp [Path.concat_zero, isWord_refl]
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih (a ∘ Fin.castSucc) (fun i => G i.castSucc)
      (fun i => hG i.castSucc)).trans (hG (Fin.last n))

/-- An open-cover subdivision yields a finite edge word. Local connectors
may move subdivision points to vertices; no finiteness of the graph is used. -/
theorem isWord_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    (a : X → V) (C : ∀ x, Path x (v (a x)))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      IsWord src tgt v edge (((C x).symm.trans p).trans (C y)))
    {x y} p :
    IsWord src tgt v edge (((C x).symm.trans p).trans (C y)) := by
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => p ⁻¹' U i) (fun i => (hU i).preimage p.continuous)
      (by intro s _; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (p s)))
          exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  let ts : Fin (n + 1) → I := fun i => t i.val
  let points := p ∘ ts
  let F : ∀ i : Fin n, Path (points i.castSucc) (points i.succ) :=
    fun i => p.subpath (ts i.castSucc) (ts i.succ)
  let G :=
    fun i => ((C (points i.castSucc)).symm.trans (F i)).trans (C (points i.succ))
  have hG (i : Fin n) : IsWord src tgt v edge (G i) := by
    obtain ⟨j, hj⟩ := htU i.val
    apply hlocal j (F i)
    rw [show Set.range (F i) = p '' Set.Icc (t i.val) (t (i.val + 1)) from
      p.range_subpath_of_le _ _ (htm (Nat.le_succ i.val))]
    rintro _ ⟨s, hs, rfl⟩
    exact hj hs
  have hcat' :=
    (((Path.Homotopic.refl _).hcomp (Path.Homotopic.concat_subpath p ts).symm).hcomp (Path.Homotopic.refl _)).trans
      (PathReplacement.concat_conjugate points (v ∘ a ∘ points) (fun i => C (points i)) F G
        fun _ => Path.Homotopic.refl _)
  have hp0 : points 0 = x := by change p (t 0) = x; rw [ht0, p.source]
  have hp1 : points (Fin.last n) = y := by grind
  have hc := hcat'.pathCast (congrArg (v ∘ a) hp0.symm) (congrArg (v ∘ a) hp1.symm)
  have hc0 : (C (points 0)).cast hp0.symm (congrArg (v ∘ a) hp0.symm) = C x :=
    Path.ext (funext fun s => by change C (points 0) s = C x s; rw [hp0])
  have hc1 : (C (points (Fin.last n))).cast hp1.symm (congrArg (v ∘ a) hp1.symm) = C y :=
    Path.ext (funext fun s => by change C (points (Fin.last n)) s = C y s; rw [hp1])
  have hps : (p.subpath (ts 0) (ts (Fin.last n))).cast hp0.symm hp1.symm = p :=
    Path.ext (funext fun s => by
      change p (Path.subpathAux (ts 0) (ts (Fin.last n)) s) = p s
      rw [show ts 0 = 0 from ht0, show ts (Fin.last n) = 1 from htn n le_rfl]
      congr 1; exact Subtype.ext (by simp [Path.subpathAux]))
  rw [Path.cast_trans _ _ (congrArg (v ∘ a) hp0.symm) hp1.symm (congrArg (v ∘ a) hp1.symm),
    Path.cast_trans _ _ (congrArg (v ∘ a) hp0.symm) hp0.symm hp1.symm,
    Path.cast_symm, hc0, hps, hc1] at hc
  exact ((isWord_concat src tgt v edge (a ∘ points) G hG).pathCast
    (congrArg a hp0.symm) (congrArg a hp1.symm)).of_homotopic hc

end FiniteChains.ContinuousEdgeWords
end

section
/-! Endpoint-preserving reversal and naturality for actual finite edge-word
paths. These statements concern continuous paths, not only their fundamental
group classes. Pending Lean verification. -/

open scoped Classical unitInterval Topology


namespace FiniteChains.ContinuousEdgeWords

theorem realize_congr_list {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    {l m : List (E × Bool)} {a b : V}
    (hl : Comb.IsPath src tgt l a b) (hm : Comb.IsPath src tgt m a b) (he : l = m) :
    realize src tgt v edge l hl = realize src tgt v edge m hm := by
  subst m
  rfl

variable {K : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (v : K.V → X) (edge : ∀ e, Path (v (K.src e)) (v (K.tgt e)))

theorem reversed_single g :
    (germPath K.src K.tgt v edge g).symm.Homotopic
      (realize K.src K.tgt v edge [Comb.revGerm (X := K) g]
        (by simp [Comb.IsPath])) := by
  rcases g with ⟨e, b⟩
  cases b
  · simpa [Comb.germSrc, Comb.germTgt, germPath, Comb.revGerm, Bool.not, Bool.not_false, realize, Path.cast_rfl_rfl,
      Path.symm_symm] using (Path.Homotopic.trans_refl (edge e)).symm
  · simpa [Comb.germSrc, Comb.germTgt, germPath, Comb.revGerm, Bool.not, Bool.not_true, realize, Path.cast_rfl_rfl]
      using (Path.Homotopic.trans_refl (edge e).symm).symm

theorem realize_revPath (l : List (K.E × Bool)) {a b : K.V}
    (hl : Comb.IsPath K.src K.tgt l a b) :
    (realize K.src K.tgt v edge l hl).symm.Homotopic
      (realize K.src K.tgt v edge (Comb.revPath (X := K) l) (Comb.isPath_revPath hl)) := by
  induction l generalizing a with
  | nil =>
    cases hl
    exact Path.Homotopic.refl _
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    rw [realize_congr_list K.src K.tgt v edge
      (Comb.isPath_revPath (p := g :: l) ⟨rfl, ht⟩)
      ((Comb.isPath_revPath ht).append (by simp [Comb.IsPath])) (Comb.revPath_cons g l)]
    erw [Path.trans_symm]
    exact ((ih ht).hcomp (reversed_single v edge g)).trans
      (realize_append K.src K.tgt v edge (Comb.revPath l) [Comb.revGerm g]
        (Comb.isPath_revPath ht) (by simp [Comb.IsPath]))

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.Comb

theorem isPath_ofFn {V E : Type} (src tgt : E → V) n
    (a : Fin (n + 1) → V) (g : Fin n → E × Bool)
    (hs : ∀ i, a i.castSucc = germSrc src tgt (g i))
    (ht : ∀ i, germTgt src tgt (g i) = a i.succ) :
    IsPath src tgt (List.ofFn g) (a 0) (a (Fin.last n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact (ih (a ∘ Fin.castSucc) (fun i => g i.castSucc)
      (fun i => hs i.castSucc) (fun i => ht i.castSucc)).append
      ⟨hs (Fin.last n), ht (Fin.last n)⟩

end FiniteChains.Comb

namespace FiniteChains.ContinuousEdgeWords

variable {V E X : Type} [TopologicalSpace X]
  (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))

theorem concat_homotopic_realize_ofFn n
    (a : Fin (n + 1) → V) (g : Fin n → E × Bool)
    (hs : ∀ i, a i.castSucc = Comb.germSrc src tgt (g i))
    (ht : ∀ i, Comb.germTgt src tgt (g i) = a i.succ)
    (F : ∀ i : Fin n, Path (v (a i.castSucc)) (v (a i.succ)))
    (hF : ∀ i, (F i).Homotopic
      (realize src tgt v edge [g i] ⟨hs i, ht i⟩)) :
    (Path.concat (v ∘ a) F).Homotopic
      (realize src tgt v edge (List.ofFn g) (Comb.isPath_ofFn src tgt n a g hs ht)) := by
  induction n with
  | zero => aesop
  | succ n ih =>
    rw [Path.concat_succ]
    have he : List.ofFn g = List.ofFn (fun i : Fin n => g i.castSucc) ++ [g (Fin.last n)] := by ext <;> grind
    rw [realize_congr_list src tgt v edge (Comb.isPath_ofFn src tgt (n + 1) a g hs ht)
      ((Comb.isPath_ofFn src tgt n (a ∘ Fin.castSucc) (fun i => g i.castSucc)
        (fun i => hs i.castSucc) (fun i => ht i.castSucc)).append
          (show Comb.IsPath src tgt [g (Fin.last n)]
            ((a ∘ Fin.castSucc) (Fin.last n)) (a (Fin.last (n + 1))) from
              ⟨hs (Fin.last n), ht (Fin.last n)⟩)) he]
    exact ((ih (a ∘ Fin.castSucc) (fun i => g i.castSucc)
      (fun i => hs i.castSucc) (fun i => ht i.castSucc)
      (fun i => F i.castSucc) (fun i => hF i.castSucc)).hcomp (hF (Fin.last n))).trans
      (realize_append src tgt v edge
        (List.ofFn (fun i : Fin n => g i.castSucc)) [g (Fin.last n)]
        (Comb.isPath_ofFn src tgt n (a ∘ Fin.castSucc) (fun i => g i.castSucc)
          (fun i => hs i.castSucc) (fun i => ht i.castSucc))
        ⟨hs (Fin.last n), ht (Fin.last n)⟩)

end FiniteChains.ContinuousEdgeWords
end

section
/-!
# Rule 2 of Section 3.4: cancelling the exponent sums by core relators

The replacement operation `T` of Section 3.4 proceeds in three rules.  Rule 1 (the
substitution `z ↦ [a_z, b_z]`) has its group-theoretic input in
`RequestProject/HNNEmbedding.lean`, and rule 3 (factorization into `q ≥ 2` commutators) is
`RequestProject/Commutators.lean`.  This file contains rule 2:

> For a substituted extra relator `r*`, let `e ∈ ℤ^{(I)}` be its exponent vector on the
> `x_i`.  Compute `c = -M⁻¹ e` and replace this entry by `r⁰ = r* ∏_j r_j^{c_j}` in a fixed
> order.  This word has zero exponent sums in every generator.

The paper's reason for the existence of `c` is that the exponent-sum map `M` of the acyclic
core `D` is an isomorphism.  Accordingly the hypothesis used here is that `M` — the linear
map sending a coefficient vector to the corresponding combination of the exponent vectors
of the core relators — is surjective; this is all the correction needs.

The final statement, `exists_correction_commutator_factorization`, is exactly the input of
rule 3: the corrected word is a product of `q ≥ 2` commutators, so a block `B_q` can be
substituted for it.
-/



namespace FiniteChains


variable {α J : Type*} [DecidableEq α]

/-- The exponent vector of a word: its exponent sum in every generator. -/
def expVec (w : FreeGroup α) : α →₀ ℤ :=
  Multiplicative.toAdd (expSumTotal w)

@[simp] theorem expVec_apply (w : FreeGroup α) (i : α) :
    expVec w i = Multiplicative.toAdd (expSum i w) := by
  rw [expVec, expSumTotal_apply]

theorem expVec_mul (w w' : FreeGroup α) : expVec (w * w') = expVec w + expVec w' := by
  simp [expVec, map_mul]


/-- **The exponent-sum map `M` of the core presentation** (formula (3.1) of the paper):
a coefficient vector `c` is sent to `∑_j c_j · (exponent vector of r_j)`. -/
def expMatrix (r : J → FreeGroup α) : (J →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun j => expVec (r j)

theorem expMatrix_apply (r : J → FreeGroup α) (c : J →₀ ℤ) :
    expMatrix r c = c.sum fun j n => n • expVec (r j) :=
  Finsupp.linearCombination_apply _ _

/-- The correcting word `∏_j r_j^{c_j}`, taken in a fixed order. -/
def correctionWord (r : J → FreeGroup α) (c : J →₀ ℤ) : FreeGroup α :=
  (c.support.toList.map fun j => r j ^ c j).prod

theorem expVec_list_prod (L : List (FreeGroup α)) :
    expVec L.prod = (L.map expVec).sum := by
  induction L with
  | nil => simp [expVec]
  | cons a t ih => simp [expVec_mul, ih]

theorem expVec_correctionWord (r : J → FreeGroup α) (c : J →₀ ℤ) :
    expVec (correctionWord r c) = expMatrix r c := by
  rw [correctionWord, expVec_list_prod, List.map_map, expMatrix_apply, Finsupp.sum]
  have : ((expVec ∘ fun j => r j ^ c j) = fun j => c j • expVec (r j)) := by aesop
  simp_all

/-- **Rule 2.**  If the exponent-sum map of the core relators is surjective — which is the
case for an acyclic core, where it is even bijective — then every word can be corrected by
a product of core relators so that all its exponent sums vanish. -/
theorem exists_correction (r : J → FreeGroup α) (w : FreeGroup α)
    (hM : Function.Surjective (expMatrix r)) :
    ∃ c, expVec (w * correctionWord r c) = 0 := by
  obtain ⟨c, hc⟩ := hM (-expVec w)
  exact ⟨c, by rw [expVec_mul, expVec_correctionWord, hc, add_neg_cancel]⟩

end FiniteChains
end

/-! Chosen free faces of geometric collapses, retained alongside their chain retractions. -/

namespace FiniteChains.Collapse
variable {T F : Type*} [DecidableEq T] (inc : F → Finset T)

/-- Each pair records the actual free face at the time its top cell is removed. -/
def IsPairCollapse : List (T × F) → Finset T → Prop
  | [], S => S = ∅
  | (t, f) :: lp, S => t ∈ S ∧ IsFree inc S f t ∧ IsPairCollapse lp (S.erase t)

variable {inc}

/-- The actual top cells left after deleting a prefix of recorded cell pairs. -/
def remainingTops : Finset T → List (T × F) → Finset T
  | S, [] => S
  | S, p :: lp => remainingTops (S.erase p.1) lp

theorem mem_remainingTops (S : Finset T) (lp : List (T × F)) (t : T) :
    t ∈ remainingTops S lp ↔ t ∈ S ∧ t ∉ lp.map Prod.fst := by
  induction lp generalizing S with
  | nil => simp [remainingTops]
  | cons p lp ih => grind [remainingTops]

theorem IsPairCollapse.suffix {left right} {S}
    (h : IsPairCollapse inc (left ++ right) S) :
    IsPairCollapse inc right (remainingTops S left) := by
  induction left generalizing S with
  | nil => exact h
  | cons p left ih => exact ih h.2.2

theorem IsPairCollapse.top_mem {lp} {S}
    (h : IsPairCollapse inc lp S) {p} (hp : p ∈ lp) : p.1 ∈ S := by
  induction lp generalizing S with
  | nil => simp at hp
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact Finset.mem_of_mem_erase (ih h.2.2 hp)

theorem IsPairCollapse.map_fst {lp} {S}
    (h : IsPairCollapse inc lp S) : IsCollapse inc (lp.map Prod.fst) S := by
  induction lp generalizing S with
  | nil => exact h
  | cons p lp ih => exact ⟨h.1, ⟨p.2, h.2.1⟩, ih h.2.2⟩

theorem IsPairCollapse.pair_inc {lp} {S}
    (h : IsPairCollapse inc lp S) {p} (hp : p ∈ lp) : p.1 ∈ inc p.2 := by
  induction lp generalizing S with
  | nil => simp at hp
  | cons q lp ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · have hm : p.1 ∈ inc p.2 ∩ S := by
        rw [h.2.1]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hm).1
    · exact ih h.2.2 hp

/-- No later top cell meets the face deleted by the first elementary collapse. -/
theorem IsPairCollapse.later_top_not_inc {t} {f} {lp}
    {S} (h : IsPairCollapse inc ((t, f) :: lp) S)
    {p} (hp : p ∈ lp) : p.1 ∉ inc f := by
  intro hi
  have hs := h.2.2.top_mem hp
  have hm := Finset.mem_inter.mpr ⟨hi, Finset.mem_of_mem_erase hs⟩
  rw [h.2.1] at hm
  simp_all

/-- Earlier deleted faces never occur on the boundary of any later top cell. -/
theorem IsPairCollapse.prefix_faces_avoid_suffix_tops {left right}
    {S} (h : IsPairCollapse inc (left ++ right) S)
    {p r} (hp : p ∈ left) (hr : r ∈ right) : r.1 ∉ inc p.2 := by
  induction left generalizing S with
  | nil => simp at hp
  | cons a left ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.later_top_not_inc (List.mem_append.mpr (Or.inr hr))
    · exact ih h.2.2 hp

theorem IsPairCollapse.covers {lp} {S}
    (h : IsPairCollapse inc lp S) {t} (ht : t ∈ S) : ∃ f, (t, f) ∈ lp := by
  have hm := mem_list_of_isCollapse h.map_fst t ht
  simp_all

/-- Choose the free faces without losing their geometric certificates. -/
theorem exists_pairCollapse {l} {S} (h : IsCollapse inc l S) :
    ∃ lp, lp.map Prod.fst = l ∧ IsPairCollapse inc lp S := by
  induction l generalizing S with
  | nil => tauto
  | cons t l ih =>
    obtain ⟨ht, ⟨f, hf⟩, hr⟩ := h
    obtain ⟨lp, hm, hp⟩ := ih hr
    exact ⟨(t, f) :: lp, by simp [hm], ht, hf, hp⟩

/-- A genuine free-face collapse is also an oriented chain collapse whenever the
differential has unit incidences and vanishes outside actual face incidences. -/
theorem IsPairCollapse.chainCollapse {R : Type*} [Ring R]
    {d : T → F → R} {tops S} {lp}
    (hunit : ∀ t ∈ tops, ∀ f, t ∈ inc f → IsUnit (d t f))
    (hzero : ∀ t ∈ tops, ∀ f, t ∉ inc f → d t f = 0)
    (hS : S ⊆ tops) (h : IsPairCollapse inc lp S) : CollapseChain.IsChainCollapse d lp := by
  induction lp generalizing S with
  | nil => trivial
  | cons p lp ih =>
    have hpinc : p.1 ∈ inc p.2 := by
      have hm : p.1 ∈ inc p.2 ∩ S := by
        rw [h.2.1]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hm).1
    refine ⟨hunit p.1 (hS h.1) p.2 hpinc, ?_,
      ih (fun t ht => hS (Finset.mem_of_mem_erase ht)) h.2.2⟩
    intro q hq
    have hqS := h.2.2.top_mem hq
    apply hzero q.1 (hS (Finset.mem_of_mem_erase hqS)) p.2
    intro hqi
    have hqt : q.1 = p.1 := by
      have hm :=
        Finset.mem_inter.mpr ⟨hqi, Finset.mem_of_mem_erase hqS⟩
      rw [h.2.1] at hm
      exact Finset.mem_singleton.mp hm
    simp_all

end FiniteChains.Collapse

namespace FiniteChains
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Both geometric and chain certificates for the very same chosen cubical collapse. -/
theorem exists_geometric_chainCollapse {L} {l}
    {S} (hS : S ⊆ topCubes L)
    (h : Collapse.IsCollapse (spineInc L) l S) :
    ∃ lp, lp.map Prod.fst = l ∧
      Collapse.IsPairCollapse (spineInc L) lp S ∧
      CollapseChain.IsChainCollapse (cubeBdry (V := V)) lp := by
  obtain ⟨lp, hm, hp⟩ := Collapse.exists_pairCollapse h
  refine ⟨lp, hm, hp, hp.chainCollapse ?_ ?_ hS⟩
  · intro t ht f htf
    cases f with
    | inl g =>
      by_cases hg : (freeSet g).card = 2
      · rw [spineInc, if_pos hg] at htf
        rcases cubeBdry_inl_eq_unit htf with h | h <;> rw [h] <;> simp
      · simp_all [spineInc]
    | inr σ =>
      by_cases hσ : IsTri L σ
      · rw [spineInc, if_pos hσ, Finset.mem_singleton] at htf
        subst t
        rw [cubeBdry_inr_eq_neg_one hσ.2]
        simp
      · simp_all [spineInc]
  · intro t ht f htf
    cases f with
    | inl g =>
      apply cubeBdry_inl_eq_zero ht
      intro hg
      have hcard : (freeSet g).card = 2 := by
        obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hg
        have hfree : freeSet t = insert j (freeSet g) := by simp_all [freeSet_update_free]
        have htop := (mem_topCubes.mp ht).2
        rw [hfree, Finset.card_insert_of_notMem (by simpa [mem_freeSet] using hj)] at htop
        omega
      simp_all [spineInc]
    | inr σ =>
      apply cubeBdry_inr_eq_zero
      intro he
      have hσ : IsTri L σ := by simpa [he] using mem_topCubes.mp ht
      simp_all [spineInc]

end FiniteChains

section
/-!
# Lemma 2.1: injectivity detected by the quotient `Q → Q/H`

This file proves Lemma 2.1 of the paper in the form in which it is used, with no
appeal to Strebel's theorem:

> Let `Q` be a group and `H ◁ Q` a torsion-free abelian normal subgroup, and let
> `f : k[Q]^{(ι)} → k[Q]^{(κ)}` be a map of free left `k[Q]`-modules of arbitrary
> rank, `k` any integral domain (in the paper `k = ℤ` and `k = 𝔽ₚ`).  If the
> reduction of `f` along `k[Q] → k[Q/H]` is injective, then `f` is injective.

The proof is the elementary one outlined in the paper.  Restricting scalars to
`R = k[H]`, which is a commutative domain
(`FiniteChains.monoidAlgebra_isDomain`), the modules stay free, with basis the
coset representatives (`FiniteChains.cosetBasis`), and reduction along
`k[Q] → k[Q/H]` becomes coefficientwise reduction along the augmentation
`k[H] → k` (`FiniteChains.mapRange_augH_vecCoords`).  In that form the statement
is the commutative-algebra core proved in
`RequestProject/QuotientInjectivity.lean`.
-/



open scoped IsMulCommutative

namespace FiniteChains

open MonoidAlgebra

variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-- Coefficientwise reduction of a vector over `k[Q]` to a vector over `k[Q/H]`. -/
def reduceVecQ [H.Normal] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q) :
    ι →₀ MonoidAlgebra k (Q ⧸ H) :=
  Finsupp.mapRange (quotRingHom k H) (map_zero _) u

/-- The reduction along `k[Q] → k[Q/H]` of a map of free left `k[Q]`-modules: the map given
by the reduced matrix. -/
def reduceLinQ [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) →ₗ[MonoidAlgebra k (Q ⧸ H)]
      (κ →₀ MonoidAlgebra k (Q ⧸ H)) :=
  Finsupp.linearCombination _ fun i => reduceVecQ k H (f (Finsupp.single i 1))

variable {k H}

@[simp] theorem reduceVecQ_apply [H.Normal] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q) i :
    reduceVecQ k H u i = quotRingHom k H (u i) := rfl

theorem reduceVecQ_smul [H.Normal] {ι : Type*} x
    (u : ι →₀ MonoidAlgebra k Q) :
    reduceVecQ k H (x • u) = quotRingHom k H x • reduceVecQ k H u := by aesop

theorem reduceLinQ_single [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    i b :
    reduceLinQ k H f (Finsupp.single i b) = b • reduceVecQ k H (f (Finsupp.single i 1)) := by
  simp [reduceLinQ]

/-- The `k[H]`-scalar action on vectors over `k[Q]` is the action of the image in `k[Q]`. -/
theorem smul_vec_eq {ι : Type*} [IsMulCommutative H] r
    (u : ι →₀ MonoidAlgebra k Q) : r • u = groupRingIncl k H r • u := rfl

variable (H) in
/-- A map of free left `k[Q]`-modules, viewed as a map of `k[H]`-modules. -/
def restrictToH [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k H] (κ →₀ MonoidAlgebra k Q) where
  toFun := f
  map_add' := f.map_add
  map_smul' r u := by
    rw [smul_vec_eq (H := H) r u, f.map_smul, ← smul_vec_eq (H := H)]
    rfl

variable (H) in
@[simp] theorem restrictToH_apply [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (u : ι →₀ MonoidAlgebra k Q) : restrictToH H f u = f u := rfl

theorem cosetQuotEquiv_cosetRep [H.Normal] c :
    ((cosetRep H c : Q) : Q ⧸ H) = cosetQuotEquiv H c := by
  conv_rhs => rw [← Quotient.out_eq c]
  rfl

/-- The coordinates of a chosen coset representative: it is the corresponding basis vector. -/
theorem cosetBasis_repr_cosetRep [IsMulCommutative H] c :
    (cosetBasis (k := k) (H := H)).repr (single (cosetRep H c) (1 : k)) =
      Finsupp.single c (1 : MonoidAlgebra k H) := by
  rw [cosetBasis_repr_single (k := k) (H := H)]
  have hc : Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) = c := Quotient.out_eq c
  aesop

theorem vecCoords_symm_single [IsMulCommutative H] {ι : Type*} i c :
    (vecCoords k H ι).symm (Finsupp.single (i, c) 1) =
      Finsupp.single i (single (cosetRep H c) (1 : k)) := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [vecCoords_apply]
  by_cases hi : i' = i
  · grind [Prod.ext_iff, Finsupp.single_eq_same, cosetBasis_repr_cosetRep]
  · simp_all

theorem redCoords_symm_single [H.Normal] {ι : Type*} i c a :
    (redCoords k H ι).symm (Finsupp.single (i, c) a) =
      Finsupp.single i (single (cosetQuotEquiv H c) a) := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [redCoords_apply]
  by_cases hi : i' = i
  · subst hi
    rw [Finsupp.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : ((cosetQuotEquiv H) c = (cosetQuotEquiv H) c') ↔ ((i', c) = (i', c')) := by simp
    simp [hiff]
  · simp_all

section Main

variable [IsDomain k] [H.Normal] [IsMulCommutative H] [IsMulTorsionFree H]

/-- **Lemma 2.1.**  For a torsion-free abelian normal subgroup `H ◁ Q` and an integral
domain `k`, a map of free left `k[Q]`-modules of arbitrary rank is injective as soon as its
reduction along `k[Q] → k[Q/H]` is. -/
theorem injective_of_reduceLinQ_injective {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (hred : Function.Injective (reduceLinQ k H f)) : Function.Injective f := by
  haveI : IsDomain (MonoidAlgebra k H) := monoidAlgebra_isDomain k H
  -- `f` written in the `k[H]`-basis of coset representatives
  set F :=
    (vecCoords k H κ).toLinearMap ∘ₗ (restrictToH H f) ∘ₗ (vecCoords k H ι).symm.toLinearMap with hF
  -- the reduced map, in coordinates, is the reduction of `f` along `k[Q] → k[Q/H]`
  have hsquare : ∀ w, reduceMap (augH k H) F w =
      redCoords k H κ (reduceLinQ k H f ((redCoords k H ι).symm w)) := by
    intro w
    induction w using Finsupp.induction_linear with
    | single p a =>
        obtain ⟨i, c⟩ := p
        rw [reduceMap_single, hF]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, vecCoords_symm_single,
          restrictToH_apply]
        have hsingle : (Finsupp.single i (single (cosetRep H c) (1 : k)) :
            ι →₀ MonoidAlgebra k Q) =
            (single (cosetRep H c) (1 : k) : MonoidAlgebra k Q) • Finsupp.single i 1 := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [hsingle, f.map_smul]
        -- pass to the reduced side
        rw [show (reduceVec (augH k H)
              (vecCoords k H κ ((single (cosetRep H c) (1 : k) : MonoidAlgebra k Q) •
                f (Finsupp.single i 1)))) =
            redCoords k H κ (reduceVecQ k H
              ((single (cosetRep H c) (1 : k) : MonoidAlgebra k Q) • f (Finsupp.single i 1)))
          from mapRange_augH_vecCoords (k := k) (H := H) _]
        rw [reduceVecQ_smul, quotRingHom_single, cosetQuotEquiv_cosetRep,
          redCoords_symm_single, reduceLinQ_single, ← map_smul (redCoords k H κ)]
        congr 1
        rw [← smul_assoc]
        congr 1
        simp
    | _ => simp_all
  have hFinj : Function.Injective (reduceMap (augH k H) F) := by
    have hfun := funext hsquare
    rw [hfun]
    exact (redCoords k H κ).injective.comp (hred.comp (redCoords k H ι).symm.injective)
  have hFinj' := injective_of_reduceMap_injective (augH k H) F hFinj
  intro u v huv
  have h1 : F (vecCoords k H ι u) = F (vecCoords k H ι v) := by simp_all
  exact (vecCoords k H ι).injective (hFinj' h1)

end Main

end FiniteChains
end

section
/-! Actual group-valued sheet coordinates of a regular cellular covering.
Edge compatibility of its deck maps is recorded explicitly: the older
`IsRegular` predicate only records compatibility on vertices. A deck map
of a genuine topological covering has both properties. Unverified source. -/

open scoped Classical


namespace FiniteChains.Comb.RegularCoverLabels
variable {D K : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)

def sectionV (v : K.V) : D.V := Classical.choose (hp.surjV v)
theorem sectionV_spec v : p.onV (sectionV p hp v) = v := Classical.choose_spec (hp.surjV v)

def sheet (d : D.V) : Q := Classical.choose
  (hr.simply_transitive (sectionV p hp (p.onV d)) d (sectionV_spec p hp (p.onV d)))

theorem sheet_spec d : a.smulV (sheet p hp a hr d) (sectionV p hp (p.onV d)) = d :=
  (Classical.choose_spec (hr.simply_transitive (sectionV p hp (p.onV d)) d
    (sectionV_spec p hp (p.onV d)))).1


theorem sheet_deck q d :
    sheet p hp a hr (a.smulV q d) = q * sheet p hp a hr d := by
  symm
  apply (fun d q hq => (Classical.choose_spec (hr.simply_transitive (sectionV p hp (p.onV d)) d
          (sectionV_spec p hp (p.onV d)))).2 q hq)
  rw [hr.compat, a.mul_smulV, sheet_spec]

theorem sheet_fibre_injective {d e} (hf : p.onV d = p.onV e)
    (hs : sheet p hp a hr d = sheet p hp a hr e) : d = e := by grind [sheet_spec]

def liftGerm (e : K.E) : D.E × Bool := Classical.choose
  (exists_unique_liftGerm hp (sectionV p hp (K.src e))
    (eb := (e, true)) (sectionV_spec p hp (K.src e)).symm)

theorem liftGerm_spec e :
    germSrc D.src D.tgt (liftGerm p hp e) = sectionV p hp (K.src e) ∧
      (p.onE (liftGerm p hp e).1, (liftGerm p hp e).2) = (e, true) :=
  (Classical.choose_spec (exists_unique_liftGerm hp (sectionV p hp (K.src e))
    (eb := (e, true)) (sectionV_spec p hp (K.src e)).symm)).1

def liftEdge (e : K.E) : D.E := (liftGerm p hp e).1
theorem liftEdge_source e : D.src (liftEdge p hp e) = sectionV p hp (K.src e) := by
  have h := (liftGerm_spec p hp e).1
  have hb := congrArg Prod.snd (liftGerm_spec p hp e).2
  simp_all [liftEdge, germSrc]
theorem liftEdge_projection e : p.onE (liftEdge p hp e) = e :=
  congrArg Prod.fst (liftGerm_spec p hp e).2

def edge (e : K.E) : Q := sheet p hp a hr (D.tgt (liftEdge p hp e))

include he in
theorem lifted_edge_deck e :
    a.smulE (sheet p hp a hr (D.src e)) (liftEdge p hp (p.onE e)) = e := by
  have h := liftGerm_unique hp
    (x := (a.smulE (sheet p hp a hr (D.src e)) (liftEdge p hp (p.onE e)), true))
    (y := (e, true)) (by
      change D.src _ = D.src e
      rw [a.src_smul, liftEdge_source, p.src_onE, sheet_spec]) rfl (by
      rw [he, liftEdge_projection])
  simp_all

include he in
theorem edge_projection e :
    edge p hp a hr (p.onE e) = (sheet p hp a hr (D.src e))⁻¹ * sheet p hp a hr (D.tgt e) := by
  have h := congrArg (fun e => sheet p hp a hr (D.tgt e)) (lifted_edge_deck p hp a hr he e)
  rw [a.tgt_smul, sheet_deck] at h
  change sheet p hp a hr (D.src e) * edge p hp a hr (p.onE e) =
    sheet p hp a hr (D.tgt e) at h
  rw [← h]
  group

include he in
theorem read_projected_path {l} {d e}
    (hl : IsPath D.src D.tgt l d e) :
    EdgeLabels.read (edge p hp a hr) (mapPath p l) =
      (sheet p hp a hr d)⁻¹ * sheet p hp a hr e := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ (sheet p hp a hr) (edge_projection p hp a hr he) hl

include he in
theorem edge_rel f : EdgeLabels.read (edge p hp a hr) (K.att f) = 1 := by
  obtain ⟨g, ⟨hg, hb⟩, _⟩ := exists_unique_liftCell hp f
    (sectionV_spec p hp (K.base f)).symm
  have h := read_projected_path p hp a hr he (D.att_isLoop g)
  simp_all [mapPath_att]

end FiniteChains.Comb.RegularCoverLabels
end

section
/-! A finitely supported chain can be split by incidence labels.  The
boundary identity below requires homogeneity only at cells in its actual
support.  Thus it applies to a union of components inside a larger complex.
Unverified source. -/

open scoped Classical
namespace FiniteChains.Comb

theorem finsupp_filter_of_constant_label {I : Type u} {J : Type v}
    (label : I → J) j (c : I →₀ ℤ) k
    (hc : ∀ i, c i ≠ 0 → label i = j) :
    c.filter (fun i => label i = k) = if j = k then c else 0 := by
  ext i
  by_cases hjk : j = k
  · subst k
    rw [if_pos rfl]
    by_cases hi : c i = 0
    · simp [Finsupp.filter_apply, hi]
    · simp [hc i hi]
  · rw [if_neg hjk]
    by_cases hi : c i = 0
    · simp [Finsupp.filter_apply, hi]
    · simp_all

theorem supported_label_boundary {I : Type u} {J : Type v} {T : Type w}
    (d : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (labelI : I → T) (labelJ : J → T)
    (old : I → Prop)
    (hd : ∀ i, old i → ∀ j, d (Finsupp.single i 1) j ≠ 0 → labelJ j = labelI i)
    (c : I →₀ ℤ) (hc : ∀ i ∈ c.support, old i) k :
    d (c.filter (fun i => labelI i = k)) = (d c).filter (fun j => labelJ j = k) := by
  have hs (i : I) (hi : i ∈ c.support) :
      d ((Finsupp.single i (c i)).filter (fun i => labelI i = k)) =
        (d (Finsupp.single i (c i))).filter (fun j => labelJ j = k) := by
    have hm : ∀ j, d (Finsupp.single i (c i)) j ≠ 0 → labelJ j = labelI i := by
      intro j hj
      apply hd i (hc i hi) j
      intro hz
      apply hj
      have hsingle : Finsupp.single i (c i) = (c i) • Finsupp.single i (1 : ℤ) := by simp
      rw [hsingle, map_smul]
      simp [hz]
    rw [finsupp_filter_of_constant_label labelJ (labelI i) _ k hm]
    by_cases hik : labelI i = k
    · simp_all
    · simp_all
  calc
    d (c.filter (fun i => labelI i = k)) =
        d ((∑ i ∈ c.support, Finsupp.single i (c i)).filter (fun i => labelI i = k)) := by
          rw [show (∑ i ∈ c.support, Finsupp.single i (c i)) = c from c.sum_single]
    _ = ∑ i ∈ c.support,
        d ((Finsupp.single i (c i)).filter (fun i => labelI i = k)) := by
          rw [Finsupp.filter_sum, map_sum]
    _ = ∑ i ∈ c.support,
        (d (Finsupp.single i (c i))).filter (fun j => labelJ j = k) :=
          Finset.sum_congr rfl hs
    _ = (d c).filter (fun j => labelJ j = k) := by
          rw [← Finsupp.filter_sum, ← map_sum, show (∑ i ∈ c.support, Finsupp.single i (c i)) = c from c.sum_single]

theorem finsupp_sum_label_filters {I : Type u} {J : Type v}
    (label : I → J) (c : I →₀ ℤ) :
    ∑ j ∈ c.support.image label, c.filter (fun i => label i = j) = c := by
  ext i
  by_cases hi : c i = 0
  · simp [Finsupp.filter_apply, hi]
  · have hm : label i ∈ c.support.image label :=
      Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
    simp
    rw [Finset.sum_eq_single (label i)]
    · simp
    · simp_all [Ne.symm]
    · tauto

end FiniteChains.Comb
end

