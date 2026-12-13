module

public import RequestProject.Bundle02
public import RequestProject.Bundle00
public import RequestProject.Bundle04
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Topology.Homotopy.Lifting
public import RequestProject.Bundle03
public import RequestProject.Bundle01
public import Mathlib
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.ProperSpace
public import RequestProject.Statement
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace FiniteChains.Comb.OrdCocycle
section
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  (c : OrdCocycle P G)
@[simp] theorem readPath_revPath p :
    c.readPath (revPath p) = (c.readPath p)⁻¹ := by
  induction p with
  | nil => simp [revPath, readPath]
  | cons e p ih => simp_all

/-- On a combinatorially simply connected order complex, a cocycle reads one
on every closed edge path. -/
theorem readPath_eq_one_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) : c.readPath p = 1 :=
  c.readPath_htpy (h a p hp)

/-- Cocycle reading is independent of the edge path with prescribed endpoints. -/
theorem readPath_eq_of_simplyConnected (h : SimplyConnected (orderCx P))
    {a b} {p q}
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
  simpa using h
end

section
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  {Ω : Type w} [MulAction G Ω] (c : OrdCocycle P G)
def IsFlatSection (s : P → Ω) : Prop :=
  ∀ {a b}, a ≤ b → c.val a b • s b = s a
end

section
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
structure ComparisonPoint (G : Type v) where
  val : G

instance : MulAction (G × G) (ComparisonPoint G) where
  smul g x := ⟨g.1 * x.val * g.2⁻¹⟩
  one_smul x := by
    change (⟨(1 : G) * x.val * (1 : G)⁻¹⟩ : ComparisonPoint G) = x
    cases x
    simp only [one_mul, inv_one, mul_one]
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

theorem product_readGerm (c d : OrdCocycle P G) (e : (orderCx P).E × Bool) :
    (product c d).readGerm e = (c.readGerm e, d.readGerm e) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem product_readPath (c d : OrdCocycle P G) (p : List ((orderCx P).E × Bool)) :
    (product c d).readPath p = (c.readPath p, d.readPath p) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp_all [readPath_cons, product_readGerm]
end

section
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  (c : OrdCocycle P G) (a : P)
def readVertex : UV (orderCx P) a → G :=
  Quotient.lift (fun p => c.readPath p.val)
    (fun _ _ h => c.readPath_htpy h)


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
    rw [extendP_pos h, c.readPath_append]
    simp

/-- Faithful monodromy makes actual vertex reading injective on each actual endpoint fibre. -/
theorem readVertex_fibre_injective (hc : Function.Injective (c.monodromy a))
    p q (he : endV p = endV q)
    (hr : c.readVertex a p = c.readVertex a q) : p = q := by
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := orderCx P) (x₀ := a)).simply_transitive p q he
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
    (p : UV (orderCx P) a) (z : G) :
    ∃ q, endV q = endV p ∧ c.readVertex a q = z := by
  obtain ⟨g, hg⟩ := hc (z * (c.readVertex a p)⁻¹)
  refine ⟨deckV g p, endV_deckV g p, ?_⟩
  rw [c.readVertex_deck, hg]
  simp [mul_assoc]
end

section
variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)
structure Cover (c : OrdCocycle P G) where
  point : P
  sheet : G

instance coverPartialOrder : PartialOrder c.Cover where
  le a b := a.point ≤ b.point ∧ a.sheet * c.val a.point b.point = b.sheet
  le_refl a := ⟨le_rfl, by rw [c.val_refl, mul_one]⟩
  le_trans a b d hab hbd := ⟨hab.1.trans hbd.1, by
    rw [← c.comp hab.1 hbd.1, ← mul_assoc, hab.2, hbd.2]⟩
  le_antisymm a b hab hba := by
    have hp : a.point = b.point := le_antisymm hab.1 hba.1
    have hs : a.sheet = b.sheet := by
      simpa only [hp, c.val_refl, mul_one] using hab.2
    cases a with
    | mk ap ag =>
      cases b with
      | mk bp bg =>
        dsimp only at hp hs
        cases hp
        cases hs
        rfl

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
  left_inv x := by cases x; simp only [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv x := by cases x; simp only [← mul_assoc, mul_inv_cancel, one_mul]
  map_rel_iff' := by
    intro x y
    change (x.point ≤ y.point ∧ (g * x.sheet) * c.val x.point y.point = g * y.sheet) ↔
      (x.point ≤ y.point ∧ x.sheet * c.val x.point y.point = y.sheet)
    simp only [mul_assoc, mul_left_cancel_iff]

variable (a : P) (hc : IsConnected (orderCx P))
  (hm : Function.Bijective (c.monodromy a))

include hc hm in
theorem exists_point_reading p g :
    ∃ v, uOrderEnd v = p ∧ c.readVertex a v = g := by
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover hc).surj p
  obtain ⟨w, hw, hread⟩ := c.readVertex_fibre_surjective a hm.2 v g
  aesop

/-- Actual path class with the specified endpoint and full group reading. -/
def pointReading (p : P) (g : G) : UOrder P a :=
  Classical.choose (c.exists_point_reading a hc hm p g)

theorem pointReading_end p g :
    uOrderEnd (c.pointReading a hc hm p g) = p :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).1

theorem pointReading_read p g :
    c.readVertex a (c.pointReading a hc hm p g) = g :=
  (Classical.choose_spec (c.exists_point_reading a hc hm p g)).2

/-- Comparable endpoint/read pairs lift to actual comparable vertices. -/
theorem pointReading_le {p r} {g h} (hpr : p ≤ r)
    (hgh : g * c.val p r = h) :
    c.pointReading a hc hm p g ≤ c.pointReading a hc hm r h := by
  let v := c.pointReading a hc hm p g
  have hv := c.pointReading_end a hc hm p g
  have hvp : uOrderEnd v ≤ r := by rw [hv]; exact hpr
  let w := uOrderStep v r hvp
  have hw : uOrderEnd w = r := uOrderStep_end v r _
  have hr : c.readVertex a w = h := by
    change c.readVertex a (extend (ordPos hvp) v) = h
    rw [c.readVertex_extend a _ v rfl, c.pointReading_read,
      readGerm_ordPos, hv, hgh]
  have he :=
    c.readVertex_fibre_injective a hm.1 w _
      (hw.trans (c.pointReading_end a hc hm r h).symm)
      (hr.trans (c.pointReading_read a hc hm r h).symm)
  grind [uOrderStep_le]
end

section
variable {P : Type u} [PartialOrder P] {G : Type v} [Group G]
  (c : OrdCocycle P G) (a : P)
theorem readVertex_uOrderStep p q h :
    c.readVertex a (uOrderStep p q h) = c.readVertex a p * c.val (uOrderEnd p) q :=
  c.readVertex_extend a (ordPos h) p rfl

/-- Comparable actual universal-cover vertices satisfy the cocycle transport formula. -/
theorem readVertex_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a q = c.readVertex a p * c.val (uOrderEnd p) (uOrderEnd q) := by
  obtain ⟨hle, he⟩ := h
  rw [← he]
  simpa [uOrderStep_end] using c.readVertex_uOrderStep a p (uOrderEnd q) hle

/-- Reading down a genuine lifted comparability multiplies by the inverse cocycle value. -/
theorem readVertex_lower_of_le (p q : UOrder P a) (h : p ≤ q) :
    c.readVertex a p = c.readVertex a q * (c.val (uOrderEnd p) (uOrderEnd q))⁻¹ := by
  rw [c.readVertex_of_le a p q h]
  simp
end

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Comb
section
open CategoryTheory
variable {P : Type u} [Preorder P] {C : Type v} [Groupoid.{w} C]
def orderFunctorCocycle (F : P ⥤ C) a
    (d : ∀ p, F.obj a ⟶ F.obj p) : OrdCocycle P (End (F.obj a))ᵐᵒᵖ where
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
      ∀ {p q : P} (h : p ⟶ q), k p ≫ F.map h = k q := by
  obtain ⟨k, _, hk⟩ := (orderFunctorCocycle F a d).exists_potential_of_simplyConnected
    hconn hsc a
  refine ⟨fun p => (k p).unop ≫ d p, ?_⟩
  intro p q h
  have he : homOfLE (leOfHom h) = h := Subsingleton.elim _ _
  have h₁ := congrArg MulOpposite.unop (hk (leOfHom h))
  simp [orderFunctorCocycle, dif_pos (leOfHom h), MulOpposite.unop_mul,
    MulOpposite.unop_op, End.mul_def, he] at h₁
  grind
end

end FiniteChains.Comb

namespace FiniteChains.CoveringComparison
section
variable {Y E X : Type} [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace X]
  (r : C(Y, X)) (p : C(E, X)) (hr : IsCoveringMap r) (hp : IsCoveringMap p)
  (f : C(Y, E)) (hover : ∀ y, p (f y) = r y)
def fibreMap x : r ⁻¹' {x} → p ⁻¹' {x} :=
  fun y => ⟨f y.val, (hover y.val).trans y.property⟩

theorem fibreMap_monodromy {x x'} (γ : Path x x') y :
    fibreMap r p f hover x' (hr.monodromy (Path.Homotopic.Quotient.mk γ) y) =
      hp.monodromy (Path.Homotopic.Quotient.mk γ) (fibreMap r p f hover x y) := by
  let Γ := hr.liftPath γ y.val (γ.source.trans y.property.symm)
  have hΓ : f.comp Γ = hp.liftPath γ (f y.val)
      (γ.source.trans ((hover y.val).trans y.property).symm) := by
    apply (hp.eq_liftPath_iff' _).mpr
    constructor
    · funext t
      exact (hover (Γ t)).trans
        (congrFun (hr.liftPath_lifts γ y.val (γ.source.trans y.property.symm)) t)
    · change f (Γ 0) = f y.val
      rw [hr.liftPath_zero]
  ext
  exact congrArg (fun k => k 1) hΓ

include hr hp in
theorem fibreMap_bijective_of_joined {x x'} (hxx' : Joined x x')
    (hb : Function.Bijective (fibreMap r p f hover x')) :
    Function.Bijective (fibreMap r p f hover x) := by
  let γ := hxx'.somePath
  let a := hr.monodromy (Path.Homotopic.Quotient.mk γ)
  let b := hp.monodromy (Path.Homotopic.Quotient.mk γ)
  have ha : Function.Bijective a := hr.monodromy_bijective _
  have hb' : Function.Bijective b := hp.monodromy_bijective _
  have hs : ∀ y, fibreMap r p f hover x' (a y) = b (fibreMap r p f hover x y) :=
    fibreMap_monodromy r p hr hp f hover γ
  constructor
  · intro y z hyz
    apply ha.1
    apply hb.1
    rw [hs, hs, hyz]
  · intro e
    obtain ⟨y', hy'⟩ := hb.2 (b e)
    obtain ⟨y, rfl⟩ := ha.2 y'
    refine ⟨y, hb'.1 ?_⟩
    rw [← hs, hy']

theorem bijective_of_fibrewise
    (hfib : ∀ x, Function.Bijective (fibreMap r p f hover x)) : Function.Bijective f := by
  constructor
  · intro y z hyz
    have hz := (hover z).symm.trans
      ((congrArg p hyz).symm.trans (hover y))
    exact congrArg Subtype.val ((hfib (r y)).1
      (show fibreMap r p f hover (r y) ⟨y, rfl⟩ =
        fibreMap r p f hover (r y) ⟨z, hz⟩ from Subtype.ext hyz))
  · intro e
    obtain ⟨y, hy⟩ := (hfib (p e)).2 ⟨e, rfl⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩

include hr hp hover in
theorem isLocalHomeomorph : IsLocalHomeomorph f := by
  have h : (p ∘ f : Y → X) = r := funext hover
  have hc : IsLocalHomeomorph (p ∘ f) := by simpa [h] using hr.isLocalHomeomorph
  exact hc.of_comp hp.isLocalHomeomorph f.continuous

def homeomorphOfFibrewise
    (hfib : ∀ x, Function.Bijective (fibreMap r p f hover x)) : Y ≃ₜ E :=
  (isLocalHomeomorph r p hr hp f hover).toHomeomorphOfBijective
    (bijective_of_fibrewise r p f hover hfib)
end

end FiniteChains.CoveringComparison

namespace FiniteChains.Davis
section
open RACG
variable {V X : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  [PartialOrder X] {att : NeSpx A →o X}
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
end

end FiniteChains.Davis

namespace FiniteChains.Nerve
section
open FreeAbelianGroup
variable {P : Type u}
def lengthProjection (n : ℕ) : Ch P →+ Ch P := by
  classical
  exact lift (fun l => if l.length = n then of l else 0)

@[simp] theorem lengthProjection_of (n : ℕ) (l : List P) :
    lengthProjection n (of l) = if l.length = n then of l else 0 := by
  simp [lengthProjection]

theorem lengthProjection_consMap_succ (n : ℕ) (a : P) (c : Ch P) :
    lengthProjection (n + 1) (consMap a c) = consMap a (lengthProjection n c) := by
  apply ext_apply (F := (lengthProjection (n + 1)).comp (consMap a))
    (G := (consMap a).comp (lengthProjection n))
  intro l
  aesop

theorem lengthProjection_consMap_zero (a : P) (c : Ch P) :
    lengthProjection 0 (consMap a c) = 0 := by
  apply ext_apply (F := (lengthProjection 0).comp (consMap a)) (G := 0)
  intro l
  simp

/-- Every face in the boundary of a list has length one less than that list. -/
theorem lengthProjection_bdryOn (n : ℕ) (l : List P) :
    lengthProjection n (bdryOn l) = if l.length = n + 1 then bdryOn l else 0 := by
  induction l generalizing n with
  | nil => simp [bdryOn]
  | cons a l ih =>
    cases n with
    | zero =>
      simp [bdryOn_cons, map_sub, lengthProjection_of, lengthProjection_consMap_zero, sub_zero, List.length_cons]
      split_ifs with h
      · simp_all
      · rfl
    | succ n =>
      rw [bdryOn_cons, map_sub, lengthProjection_of, lengthProjection_consMap_succ, ih]
      simp
      split_ifs <;> simp

/-- Degree projection commutes with boundary, with the required degree shift. -/
theorem lengthProjection_bdry (n : ℕ) (c : Ch P) :
    lengthProjection n (bdry c) = bdry (lengthProjection (n + 1) c) := by
  apply ext_apply (F := (lengthProjection n).comp bdry)
    (G := bdry.comp (lengthProjection (n + 1)))
  intro l
  simp [AddMonoidHom.coe_comp, Function.comp_apply, bdry_of,
    lengthProjection_bdryOn, lengthProjection_of]
  split_ifs <;> simp

@[simp] theorem lengthProjection_idempotent (n : ℕ) (c : Ch P) :
    lengthProjection n (lengthProjection n c) = lengthProjection n c := by
  apply ext_apply (F := (lengthProjection n).comp (lengthProjection n))
    (G := lengthProjection n)
  intro l
  aesop

variable [Preorder P]

/-- Projecting a chain to one degree preserves its support in a subposet. -/
theorem lengthProjection_mem_incOn n {A : P → Prop} {c}
    (hc : c ∈ IncOn A) : lengthProjection n c ∈ IncOn A := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_incOn hl.1 hl.2
    · exact AddSubgroup.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

theorem lengthProjection_mem_inc n {c} (hc : c ∈ Inc P) :
    lengthProjection n c ∈ Inc P := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_inc hl
    · exact AddSubgroup.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all
end

section
variable {P : Type u} [Preorder P]
def FillsDegreeIn (U : P → Prop) (n : ℕ) : Prop :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ y ∈ IncOn U, bdry y = z

/-- Homogeneous cycles of list length `n` are generated by cycles on `Base`,
modulo genuine full-nerve boundaries supported on `U`. -/
def GeneratesDegreeIn (U Base : P → Prop) (n : ℕ) : Prop :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ c ∈ IncOn Base, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

theorem generatesDegreeIn_of_acyclicRelIn {U Base : P → Prop} {n}
    (h : AcyclicRelIn U Base) : GeneratesDegreeIn U Base n := by tauto

theorem generatesDegreeIn_of_fillsDegreeIn {U Base : P → Prop} {n}
    (h : FillsDegreeIn U n) : GeneratesDegreeIn U Base n := by
  intro z hz hd hc
  obtain ⟨y, hy, hdy⟩ := h z hz hd hc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by rw [hdy, zero_add]⟩

theorem generatesDegreeIn_union_of_unmixed {A B U Base : P → Prop} {n}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : GeneratesDegreeIn A Base (n + 1))
    (hB : GeneratesDegreeIn B Base (n + 1))
    (hJ : FillsDegreeIn (fun p => A p ∧ B p) n) :
    GeneratesDegreeIn U Base (n + 1) := by
  intro z hz hdeg hcyc
  obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hz
  let a := lengthProjection (n + 1) a₀
  let b := lengthProjection (n + 1) b₀
  have ha : a ∈ IncOn A := lengthProjection_mem_incOn _ ha₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hb₀
  have had : lengthProjection (n + 1) a = a := lengthProjection_idempotent _ _
  have hbd : lengthProjection (n + 1) b = b := lengthProjection_idempotent _ _
  have hab : z = a + b := by grind
  have hda := bdry_mem_incOn ha
  have hdb := bdry_mem_incOn hb
  have hsum : bdry a + bdry b = 0 := by rw [← map_add, ← hab]; exact hcyc
  have hdaB : bdry a ∈ IncOn B := by
    have h : bdry a = -bdry b := by linear_combination (norm := abel) hsum
    rw [h]
    exact AddSubgroup.neg_mem _ hdb
  have htJ : bdry a ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨hda, hdaB⟩
  have hdad : lengthProjection n (bdry a) = bdry a := by
    rw [lengthProjection_bdry, had]
  obtain ⟨u₀, hu₀, hdu₀⟩ := hJ (bdry a) htJ hdad (by simp [bdry_bdry])
  let t := lengthProjection (n + 1) u₀
  have ht : t ∈ IncOn (fun p => A p ∧ B p) := lengthProjection_mem_incOn _ hu₀
  have htd : lengthProjection (n + 1) t = t := lengthProjection_idempotent _ _
  have hdt : bdry t = bdry a := by
    rw [← lengthProjection_bdry, hdu₀, hdad]
  have htA := incOn_mono (fun _ h => h.1) ht
  have htB : t ∈ IncOn B := incOn_mono (fun _ h => h.2) ht
  obtain ⟨c₁, hc₁, y₁, hy₁, hdc₁, he₁⟩ := hA (a - t)
    (AddSubgroup.sub_mem _ ha htA) (by rw [map_sub, had, htd])
    (by rw [map_sub, hdt, sub_self])
  obtain ⟨c₂, hc₂, y₂, hy₂, hdc₂, he₂⟩ := hB (b + t)
    (AddSubgroup.add_mem _ hb htB) (by rw [map_add, hbd, htd]) (by
      rw [map_add, hdt]
      linear_combination (norm := abel) hsum)
  refine ⟨c₁ + c₂, AddSubgroup.add_mem _ hc₁ hc₂, y₁ + y₂,
    AddSubgroup.add_mem _ ?_ ?_, ?_, ?_⟩
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inl hr)) hy₁
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inr hr)) hy₂
  all_goals grind
end

section
variable {P Q : Type u}
theorem lengthProjection_cmap (f : P → Q) (n : ℕ) (c : Ch P) :
    lengthProjection n (cmap f c) = cmap f (lengthProjection n c) := by
  refine ext_apply
    (F := (lengthProjection n).comp (cmap f))
    (G := (cmap f).comp (lengthProjection n)) ?_ c
  intro l
  aesop

variable [Preorder P]

theorem fillsDegreeIn_of_subtype {A : P → Prop} {n} (hne : ∃ p, A p)
    (hfill : ∀ c ∈ Inc {p : P // A p}, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc {p : P // A p}, bdry y = c) : FillsDegreeIn A n := by
  intro c hc hd hcyc
  obtain ⟨c', hc', he⟩ := exists_preimage_of_mem_incOn A hc
  have hd' : lengthProjection n c' = c' := by
    apply cmap_val_injective A hne
    rw [← lengthProjection_cmap, he, hd]
  have hcyc' : bdry c' = 0 := by
    apply cmap_val_injective A hne
    rw [cmap_bdry, he, hcyc, map_zero]
  obtain ⟨y, hy, hdy⟩ := hfill c' hc' hd' hcyc'
  exact ⟨cmap Subtype.val y, cmap_val_mem_incOn A hy, by rw [← cmap_bdry, hdy, he]⟩

theorem fillsDegreeIn_congr {A B : P → Prop} {n}
    (he : ∀ p, A p ↔ B p) (h : FillsDegreeIn A n) : FillsDegreeIn B n := by
  rw [show B = A from funext fun p => propext (he p).symm]
  exact h

theorem generatesDegreeIn_congr {A B Base : P → Prop} {n}
    (he : ∀ p, A p ↔ B p) (h : GeneratesDegreeIn A Base n) :
    GeneratesDegreeIn B Base n := by
  rw [show B = A from funext fun p => propext (he p).symm]
  exact h
end

section
variable {P : Type u} [Preorder P]
def ReflectsBoundsIn (U B : P → Prop) (n : ℕ) : Prop :=
  ∀ c ∈ IncOn B, lengthProjection n c = c →
    (∃ y ∈ IncOn U, bdry y = c) → ∃ y ∈ IncOn B, bdry y = c

/-- The injectivity half of the chain gluing argument. Only intersection cycles
in the degree of the chain being filled need to bound. -/
theorem reflectsBoundsIn_union_of_unmixed {A B U : P → Prop} {n}
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hJ : FillsDegreeIn (fun p => A p ∧ B p) n) : ReflectsBoundsIn U A n := by
  intro c hc hd hbound
  obtain ⟨y, hy, hdy⟩ := hbound
  obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hy
  let a := lengthProjection (n + 1) a₀
  let b := lengthProjection (n + 1) b₀
  have ha : a ∈ IncOn A := lengthProjection_mem_incOn _ ha₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hb₀
  have hsum : bdry a + bdry b = c := by
    rw [← map_add, ← map_add, ← hsplit, ← lengthProjection_bdry, hdy, hd]
  have hdbA : bdry b ∈ IncOn A := by
    have he : bdry b = c - bdry a := by rw [← hsum]; abel
    rw [he]
    exact AddSubgroup.sub_mem _ hc (bdry_mem_incOn ha)
  have hdbJ : bdry b ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨hdbA, bdry_mem_incOn hb⟩
  have hdbd : lengthProjection n (bdry b) = bdry b := by
    rw [lengthProjection_bdry]
    exact congrArg bdry (lengthProjection_idempotent _ _)
  obtain ⟨z, hz, hdz⟩ := hJ (bdry b) hdbJ hdbd (by simp [bdry_bdry])
  refine ⟨a + z, AddSubgroup.add_mem _ ha (incOn_mono (fun _ h => h.1) hz), ?_⟩
  simp_all

theorem reflectsBoundsIn_trans {U B C : P → Prop} {n}
    (hCB : ∀ p, C p → B p) (hUB : ReflectsBoundsIn U B n)
    (hBC : ReflectsBoundsIn B C n) : ReflectsBoundsIn U C n := by
  intro c hc hd hbound
  exact hBC c hc hd (hUB c (incOn_mono hCB hc) hd hbound)
theorem generatesDegreeIn_trans {U B C : P → Prop} {n}
    (hBU : ∀ p, B p → U p) (hUB : GeneratesDegreeIn U B (n + 1))
    (hBC : GeneratesDegreeIn B C (n + 1)) : GeneratesDegreeIn U C (n + 1) := by
  intro z hz hd hcyc
  obtain ⟨c, hc, y, hy, hdc, he⟩ := hUB z hz hd hcyc
  let c' := lengthProjection (n + 1) c
  let y' := lengthProjection (n + 2) y
  have hc' : c' ∈ IncOn B := lengthProjection_mem_incOn _ hc
  have hdc' : bdry c' = 0 := by
    rw [← lengthProjection_bdry, hdc, map_zero]
  have he' : z = c' + bdry y' := by
    rw [← hd, he, map_add, lengthProjection_bdry]
  obtain ⟨d, hdC, w, hw, hdd, hec⟩ :=
    hBC c' hc' (lengthProjection_idempotent _ _) hdc'
  refine ⟨d, hdC, y' + w, AddSubgroup.add_mem _ (lengthProjection_mem_incOn _ hy)
    (incOn_mono hBU hw), hdd, ?_⟩
  grind

end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]
theorem filling_of_lower_composite (r : P → Q) (s : Q → P)
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, s (r p) ≤ p) n
    (hfill : ∀ c ∈ Inc Q, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc Q, bdry y = c)
    c (hc : c ∈ Inc P) (hd : lengthProjection n c = c)
    (hcyc : bdry c = 0) : ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨b, hb, hdb⟩ := hfill (cmap r c) (cmap_mem_inc_of_monotone hr hc)
    (by rw [lengthProjection_cmap, hd]) (by rw [← cmap_bdry, hcyc, map_zero])
  have hp := bdry_prism_add_prism_bdry (s ∘ r) id c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s b + prism (s ∘ r) id c,
    AddSubgroup.add_mem _ (cmap_mem_inc_of_monotone hs hb)
      (prism_mem_inc (hs.comp hr) monotone_id hle hc), ?_⟩
  rw [map_add, ← cmap_bdry, hdb, hp, cmap_comp]
  abel
end

section
variable {P : Type u} [PartialOrder P]
  {C T : P → Prop} (hTC : ∀ p, T p → C p)
  (hmax : ∀ p, T p → ∀ x, C x → p ≤ x → x = p)
  {n : ℕ}
  (hlink₁ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) n)
  (hlink₂ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) (n + 1))
include hTC hmax hlink₁ hlink₂ in
theorem maximalFamily_finite (S : Finset P) (hS : ∀ v ∈ S, T v) :
    GeneratesDegreeIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) ∧
    ReflectsBoundsIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun c hc _ hd => ⟨c, by simpa using hc, 0, AddSubgroup.zero_mem _, hd, by simp⟩,
        fun _ _ _ hb => by simpa using hb⟩
  | @insert v S hvS ih =>
      have hvT := hS v (Finset.mem_insert_self _ _)
      have hprev := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
      let Prev := fun p => (C p ∧ ¬ T p) ∨ p ∈ S
      let U := fun p => (C p ∧ ¬ T p) ∨ p ∈ insert v S
      let D := fun p => C p ∧ p ≤ v
      have hinter (p : P) : (Prev p ∧ D p) ↔ C p ∧ p < v :=
        ⟨fun ⟨hp, hpC, hpv⟩ => ⟨hpC, lt_of_le_of_ne hpv fun he => (he ▸ hp).elim (fun h => h.2 hvT) hvS⟩,
         fun ⟨hpC, hpv⟩ => ⟨Or.inl ⟨hpC, by grind⟩, hpC, hpv.le⟩⟩
      have hmix (p r : P) (hpr : p ≤ r) (hp : U p) (hr : U r) : (Prev p ∧ Prev r) ∨ (D p ∧ D r) := by grind
      have hcone := acyclicIn_of_subtype D ⟨v, hTC v hvT, le_refl _⟩ fun c hc hd =>
        exists_bdry_eq_of_cycle id ⟨v, hTC v hvT, le_refl _⟩ monotone_id (fun _ => le_refl _) (fun p => p.2.2) hc hd
      exact ⟨generatesDegreeIn_union_of_unmixed (fun _ => by grind) hmix hprev.1
          (generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_of_acyclicIn hcone))
          (fillsDegreeIn_congr (fun p => (hinter p).symm) (hlink₁ v hvT)),
        reflectsBoundsIn_trans (fun _ => Or.inl)
          (reflectsBoundsIn_union_of_unmixed hmix (fillsDegreeIn_congr (fun p => (hinter p).symm) (hlink₂ v hvT)))
          hprev.2⟩

theorem exists_finite_maximal_support (c : Ch P) (hc : c ∈ IncOn C) :
    ∃ S : Finset P, (∀ v ∈ S, T v) ∧ c ∈ IncOn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S) := by
  let S := (c.support.biUnion (fun l => l.toFinset)).filter T
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  rw [mem_incOn_iff]
  intro l hl
  obtain ⟨hchain, hsupp⟩ := (mem_incOn_iff c).mp hc l hl
  refine ⟨hchain, ?_⟩
  intro p hp
  by_cases hpT : T p
  · aesop
  · tauto

include hTC hmax hlink₁ hlink₂ in
/-- Both homology comparisons hold for the whole maximal family. The family,
ambient complex, and cover are not required to be finite. -/
theorem maximalFamily_homology :
    GeneratesDegreeIn C (fun p => C p ∧ ¬ T p) (n + 1) ∧
      ReflectsBoundsIn C (fun p => C p ∧ ¬ T p) (n + 1) := by
  constructor
  · intro c hc hd hcyc
    obtain ⟨S, hS, hcS⟩ := exists_finite_maximal_support (T := T) c hc
    obtain ⟨d, hdB, y, hy, hdd, he⟩ :=
      (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).1 c hcS hd hcyc
    refine ⟨d, hdB, y, incOn_mono ?_ hy, hdd, he⟩
    intro p hp
    exact hp.elim (fun h => h.1) (fun h => hTC p (hS p h))
  · intro c hc hd hbound
    obtain ⟨y, hy, hdy⟩ := hbound
    obtain ⟨S, hS, hyS⟩ := exists_finite_maximal_support (T := T) y hy
    exact (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).2 c hc hd ⟨y, hyS, hdy⟩
end

section
variable {P : Type u} [Preorder P]
theorem relative_filling_intersection_of_ambient {A B U : P → Prop} {n}
    (hAU : ∀ p, A p → U p) (hBU : ∀ p, B p → U p)
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hgen : GeneratesDegreeIn U B (n + 1)) (hfill : FillsDegreeIn B n)
    z (hz : z ∈ IncOn A) (hd : lengthProjection (n + 1) z = z)
    (hdz : bdry z ∈ IncOn B) :
    ∃ t ∈ IncOn (fun p => A p ∧ B p), lengthProjection (n + 1) t = t ∧
      bdry t = bdry z ∧ ∃ y ∈ IncOn A, lengthProjection (n + 2) y = y ∧
        z = t + bdry y := by
  have hdd : lengthProjection n (bdry z) = bdry z := by
    rw [lengthProjection_bdry, hd]
  obtain ⟨v₀, hv₀, hdv₀⟩ := hfill (bdry z) hdz hdd (bdry_bdry z)
  let v := lengthProjection (n + 1) v₀
  have hv : v ∈ IncOn B := lengthProjection_mem_incOn _ hv₀
  have hvd : lengthProjection (n + 1) v = v := lengthProjection_idempotent _ _
  have hdv : bdry v = bdry z := by
    rw [← lengthProjection_bdry, hdv₀, hdd]
  obtain ⟨c, hc, y, hy, _, he⟩ := hgen (z - v)
    (AddSubgroup.sub_mem _ (incOn_mono hAU hz) (incOn_mono hBU hv))
    (by rw [map_sub, hd, hvd]) (by rw [map_sub, hdv, sub_self])
  obtain ⟨a, ha, b, hb, hyab⟩ := exists_split_of_unmixed hmix hy
  let t₀ := z - bdry a
  have htA := AddSubgroup.sub_mem _ hz (bdry_mem_incOn ha)
  have htB : t₀ ∈ IncOn B := by
    have ht : t₀ = v + c + bdry b := by grind
    rw [ht]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hv hc) (bdry_mem_incOn hb)
  have htJ : t₀ ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨htA, htB⟩
  have hdt : bdry t₀ = bdry z := by simp [t₀, map_sub, bdry_bdry, sub_zero]
  have he₀ : z = t₀ + bdry a := by dsimp only [t₀]; abel
  refine ⟨lengthProjection (n + 1) t₀, lengthProjection_mem_incOn _ htJ,
    lengthProjection_idempotent _ _, ?_, lengthProjection (n + 2) a,
    lengthProjection_mem_incOn _ ha, lengthProjection_idempotent _ _, ?_⟩
  · rw [← lengthProjection_bdry, hdt, hdd]
  · have h := congrArg (lengthProjection (n + 1)) he₀
    rw [hd, map_add, lengthProjection_bdry] at h
    exact h
theorem exists_bdry_eq_of_cycle_threeLeg (r g : P → P) d
    (hr : Monotone r) (hg : Monotone g) (hri : ∀ p, r p ≤ p)
    (hrg : ∀ p, r p ≤ g p) (hdg : ∀ p, d ≤ g p)
    c (hc : c ∈ Inc P) (hcyc : bdry c = 0) :
    ∃ y ∈ Inc P, bdry y = c := by
  have h₁ := bdry_prism_add_prism_bdry r id c
  have h₂ := bdry_prism_add_prism_bdry r g c
  have h₃ := bdry_prism_add_prism_bdry (fun _ => d) g c
  rw [hcyc, map_zero, add_zero, cmap_id] at h₁
  rw [hcyc, map_zero, add_zero] at h₂ h₃
  have h₄ : bdry (consMap d (cmap (fun _ => d) c)) = cmap (fun _ => d) c := by
    have he : bdry (consMap d (cmap (fun _ => d) c)) +
        consMap d (cmap (fun _ => d) (bdry c)) = cmap (fun _ => d) c := by
      rw [bdry_consMap, cmap_bdry]
      abel
    simpa [hcyc, map_zero, add_zero] using he
  refine ⟨prism r id c - prism r g c + prism (fun _ => d) g c +
    consMap d (cmap (fun _ => d) c), ?_, ?_⟩
  · exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _
        (AddSubgroup.sub_mem _ (prism_mem_inc hr monotone_id hri hc)
          (prism_mem_inc hr hg hrg hc))
        (prism_mem_inc monotone_const hg hdg hc)) (cone_const_mem_inc d c)
  · simp_all

end

section
variable {P Q : Type u} [Preorder P]
theorem cmap_eq_of_eqOn_incOn {B : P → Prop} (f g : P → Q)
    (he : ∀ p, B p → f p = g p) c (hc : c ∈ IncOn B) : cmap f c = cmap g c := by
  refine AddSubgroup.closure_induction (p := fun z _ => cmap f z = cmap g z)
    ?_ ?_ ?_ ?_ hc
  · rintro z ⟨l, hl, rfl⟩
    rw [cmap_of, cmap_of]
    congr 1
    exact List.map_congr_left (fun p hp => he p (hl.2 p hp))
  all_goals simp_all

theorem reflectsBoundsIn_of_retraction {U B : P → Prop}
    (hBU : ∀ p, B p → U p) (ρ : {p : P // U p} → {p : P // U p})
    (hmono : Monotone ρ) (hbase : ∀ p, B (ρ p).1)
    (hfix : ∀ p, B p.1 → ρ p = p) n :
    ReflectsBoundsIn U B n := by
  let r := fun p => if h : U p then (ρ ⟨p, h⟩).1 else p
  have hr (p : {p : P // U p}) : r p.1 = (ρ p).1 := by simp [r, p.2]
  have hrfix (p : P) (hp : B p) : r p = p := by simp_all
  intro c hc _ hbound
  obtain ⟨y, hy, hdy⟩ := hbound
  have hryn : cmap r y ∈ IncOn B := by
    obtain ⟨y', hy', rfl⟩ := exists_preimage_of_mem_incOn U hy
    rw [cmap_comp]
    have he : (r ∘ (Subtype.val : {p : P // U p} → P)) =
        (Subtype.val : {p : P // U p} → P) ∘ ρ := funext hr
    rw [he]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h) hbase hy'
  refine ⟨cmap r y, hryn, ?_⟩
  rw [← cmap_bdry, hdy]
  simpa using cmap_eq_of_eqOn_incOn r id hrfix c hc

/-- Pushing a cycle up to the retract changes it by a finite prism boundary. -/
theorem acyclicRelIn_of_upper_retraction {U B : P → Prop} (hne : ∃ p, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ)
    (hle : ∀ p, p ≤ ρ p) (hbase : ∀ p, B (ρ p).1) : AcyclicRelIn U B := by
  intro c hc hcyc
  obtain ⟨c', hc', rfl⟩ := exists_preimage_of_mem_incOn U hc
  have hcyc' : bdry c' = 0 := by
    apply cmap_val_injective U hne
    rw [cmap_bdry, hcyc, map_zero]
  have hp := bdry_prism_add_prism_bdry id ρ c'
  rw [hcyc', map_zero, add_zero, cmap_id] at hp
  have hpi :=
    prism_mem_inc monotone_id hmono hle hc'
  refine ⟨cmap Subtype.val (cmap ρ c'), ?_, -cmap Subtype.val (prism id ρ c'),
    AddSubgroup.neg_mem _ (cmap_val_mem_incOn U hpi), ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h) hbase hc'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · rw [map_neg, ← cmap_bdry, hp, map_sub]
    abel
end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]
theorem boundary_reflection_of_upper_section r s
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, p ≤ s (r p))
    c (hc : c ∈ Inc P) (hcyc : bdry c = 0)
    (hbound : ∃ y ∈ Inc Q, bdry y = cmap r c) :
    ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨y, hy, hdy⟩ := hbound
  have hp := bdry_prism_add_prism_bdry id (s ∘ r) c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s y - prism id (s ∘ r) c,
    AddSubgroup.sub_mem _ (cmap_mem_inc_of_monotone hs hy)
      (prism_mem_inc monotone_id (hs.comp hr) hle hc), ?_⟩
  rw [map_sub, ← cmap_bdry, hdy, cmap_comp, hp]
  abel
end

end FiniteChains.Nerve

namespace FiniteChains.Comb
section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem exists_freeFace_upper_retraction {C : Q → Prop} {s t}
    (ht : C t) (hst : s ≤ t) (hne : t ≠ s)
    (hunique : ∀ x, C x → s ≤ x → x ≠ s → x = t) :
    ∃ r : {x : Q // C x} → {x : Q // C x}, Monotone r ∧
      (∀ x, x ≤ r x) ∧ (∀ x, (r x).1 ≠ s) ∧ (∀ x, x.1 ≠ s → r x = x) := by
  let r : {x : Q // C x} → {x : Q // C x} :=
    fun x => if x.1 = s then ⟨t, ht⟩ else x
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1 = s
    · by_cases hy : y.1 = s
      · grind
      · aesop
    · by_cases hy : y.1 = s
      · have hxs : x.1 ≤ s := hy ▸ hxy
        change (r x).1 ≤ (r y).1
        simpa [r, hx, hy] using hxs.trans hst
      · grind
  · aesop
  · grind
  · grind

/-- The retraction is lifted in each sheet, so the full free-face fiber can be
deleted simultaneously even for an infinite or disconnected covering. -/
theorem cover_freeFace_homology {f : P → Q} (hf : IsPosetCover f)
    {C : Q → Prop} {s t} (ht : C t) (hst : s ≤ t) (hne : t ≠ s)
    (hunique : ∀ x, C x → s ≤ x → x ≠ s → x = t) :
    Nerve.AcyclicRelIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) ∧
      ∀ n, Nerve.ReflectsBoundsIn (fun p => C (f p)) (fun p => C (f p) ∧ f p ≠ s) n := by
  obtain ⟨r, hr, hir, hav, hfix⟩ := exists_freeFace_upper_retraction ht hst hne hunique
  let hfc := IsPosetCover.restriction f {x | C x} hf
  let ρ := hfc.upTransform r hir
  have hρ := hfc.upTransform_monotone r hr hir
  have hρge := hfc.le_upTransform r hir
  have hbase : ∀ p, C (f (ρ p).1) ∧ f (ρ p).1 ≠ s := by
    intro p
    refine ⟨(ρ p).2, ?_⟩
    have hp := congrArg Subtype.val (hfc.upTransform_spec r hir p).2
    change f (ρ p).1 = (r ⟨f p.1, p.2⟩).1 at hp
    rw [hp]
    exact hav _
  have hρfix : ∀ p, (C (f p.1) ∧ f p.1 ≠ s) → ρ p = p := by
    intro p hp
    apply hfc.upTransform_fixed r hir p
    exact hfix _ hp.2
  have hnonempty : ∃ p, C (f p) := by
    obtain ⟨p, hp⟩ := hf.surj t
    exact ⟨p, hp.symm ▸ ht⟩
  exact ⟨Nerve.acyclicRelIn_of_upper_retraction hnonempty ρ hρ hρge hbase,
    fun n => Nerve.reflectsBoundsIn_of_retraction (fun _ h => h.1) ρ hρ hbase hρfix n⟩
end

end FiniteChains.Comb

namespace FiniteChains.PathSubdivision
section
def intervalPath (a b : unitInterval) : Path a b where
  toFun s := ⟨(1 - (s : ℝ)) * a + s * b,by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    constructor
    · exact add_nonneg (mul_nonneg hs a.property.1) (mul_nonneg s.property.1 b.property.1)
    · have h1 := mul_le_mul_of_nonneg_left a.property.2 hs
      have h2 := mul_le_mul_of_nonneg_left b.property.2 s.property.1
      nlinarith⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

theorem intervalPath_range {a b} (hab : a ≤ b) s :
    intervalPath a b s ∈ Set.Icc a b := by
  change (a : ℝ) ≤ (1 - (s : ℝ)) * a + s * b ∧
    (1 - (s : ℝ)) * a + s * b ≤ b
  have h1 := mul_nonneg s.property.1 (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
  have h2 := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
  grind

theorem interval_simplyConnected : SimplyConnectedSpace unitInterval := by
  letI : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0,by simp⟩
  infer_instance

variable {X : Type u} [TopologicalSpace X] {x y : X}

def cut (p : Path x y) (a b : unitInterval) : Path (p a) (p b) :=
  (intervalPath a b).map p.continuous

theorem cut_range (p : Path x y) {a b : unitInterval} (hab : a ≤ b) :
    Set.range (cut p a b) ⊆ p '' Set.Icc a b := by
  rintro z ⟨s,rfl⟩
  exact ⟨intervalPath a b s,intervalPath_range hab s,rfl⟩

theorem cut_trans_homotopic (p : Path x y) (a b c : unitInterval) :
    ((cut p a b).trans (cut p b c)).Homotopic (cut p a c) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic
    ((intervalPath a b).trans (intervalPath b c)) (intervalPath a c)).map p.toContinuousMap
  aesop

theorem cut_self_homotopic (p : Path x y) (a : unitInterval) :
    (Path.refl (p a)).Homotopic (cut p a a) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic (Path.refl a) (intervalPath a a)).map p.toContinuousMap
  tauto

theorem cut_zero_one_homotopic (p : Path x y) :
    (cut p 0 1).Homotopic (p.cast p.source p.target) := by
  letI := interval_simplyConnected
  have h := (SimplyConnectedSpace.paths_homotopic (intervalPath 0 1) Path.id).map p.toContinuousMap
  tauto

def concatenateCuts (p : Path x y) (t : ℕ → unitInterval) :
    (N : ℕ) → Path (p (t 0)) (p (t N))
  | 0 => Path.refl _
  | N+1 => (concatenateCuts p t N).trans (cut p (t N) (t (N+1)))

theorem concatenateCuts_homotopic (p : Path x y) (t : ℕ → unitInterval) (N : ℕ) :
    (concatenateCuts p t N).Homotopic (cut p (t 0) (t N)) := by
  induction N with
  | zero => exact cut_self_homotopic p _
  | succ N ih =>
    exact (ih.hcomp (Path.Homotopic.refl _)).trans (cut_trans_homotopic p _ _ _)

theorem exists_subdivision (p : Path x y) {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ s, ∃ i, p s ∈ U i) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      ∀ j < N, ∃ i, Set.range (cut p (t j) (t (j+1))) ⊆ U i := by
  obtain ⟨t,ht0,htm,⟨N,hN⟩,htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (hU i).preimage p.continuous)
      (fun s _ => Set.mem_iUnion.mpr (hp s))
  refine ⟨t,N,ht0,hN N le_rfl,htm,?_⟩
  intro j _
  obtain ⟨i,hi⟩ := htU j
  refine ⟨i,?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := cut_range p (htm (Nat.le_succ j)) hz
  exact hi hs
end

end FiniteChains.PathSubdivision

namespace FiniteChains.OpenCoverPaths
section
variable {X : Type u} [TopologicalSpace X]
theorem property_cast_iff (P : ∀ {a b : X}, Path a b → Prop)
    {a b a' b'} p (ha : a' = a) (hb : b' = b) :
    P (p.cast ha hb) ↔ P p := by
  subst a'; subst b'
  rfl

theorem path_induction {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {a b : X}, Path a b → Prop)
    (hrefl : ∀ a, P (Path.refl a))
    (htrans : ∀ {a b c} (p : Path a b) (q : Path b c), P p → P q → P (p.trans q))
    (hhomotopy : ∀ {a b} {p q : Path a b}, p.Homotopic q → P p → P q)
    (hlocal : ∀ {a b} (p : Path a b), (∃ i, Set.range p ⊆ U i) → P p)
    {a b : X} (p : Path a b) : P p := by
  obtain ⟨t,N,ht0,htN,_,ht⟩ := PathSubdivision.exists_subdivision p U hU
    (fun s => hcover (p s))
  have hall : ∀ k ≤ N, P (PathSubdivision.concatenateCuts p t k) := by
    intro k
    induction k with
    | zero => intro _; exact hrefl _
    | succ k ih =>
      intro hk
      exact htrans _ _ (ih (by omega)) (hlocal _ (ht k (by omega)))
  have hend := hhomotopy (PathSubdivision.concatenateCuts_homotopic p t N) (hall N le_rfl)
  rw [ht0,htN] at hend
  have hp := hhomotopy (PathSubdivision.cut_zero_one_homotopic p) hend
  exact (property_cast_iff P p p.source p.target).mp hp
end

end FiniteChains.OpenCoverPaths

namespace FiniteChains.PresModel
section
open Comb
variable {α J : Type u}
instance rose_partialOrder : PartialOrder (Rose α) :=
  { (inferInstance : Preorder (Rose α)) with
    le_antisymm := by
      intro x y hxy hyx
      change Rose.le x y at hxy
      change Rose.le y x at hyx
      cases x <;> cases y <;> simp_all [Rose.le] }

instance tCirc_partialOrder (w : J → List (α × Bool)) : PartialOrder (TCirc w) :=
  { (inferInstance : Preorder (TCirc w)) with
    le_antisymm := by
      intro x y hxy hyx
      rcases hxy with h | h
      · exact h
      rcases hyx with h' | h'
      · exact h'.symm
      have hl := TCirc.lt_left_tag w h
      have hr := TCirc.lt_right_tag w h'
      rcases hl with hl | hl <;> rcases hr with hr | hr <;> simp_all }

instance presPos_partialOrder (w : J → List (α × Bool)) : PartialOrder (PresPos w) :=
  inferInstanceAs (PartialOrder (ConeAdj (circSet w)))
end

section
open Comb
variable {α : Type u}
def roseBaseEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.base, Rose.edg i b), lt_of_le_of_ne (Rose.base_le_edg i b) (by intro h; cases h)⟩

def roseMidEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.mid i, Rose.edg i b), lt_of_le_of_ne (Rose.mid_le_edg i b) (by intro h; cases h)⟩

/-- The actual strict rose edges are exactly the two half-incidences for each generator end. -/
theorem rose_strict_edge_cases (e : StrictOrdEdge (Rose α)) :
    ∃ i b, e = roseBaseEdge i b ∨ e = roseMidEdge i b := by
  rcases e with ⟨⟨a, b⟩, h⟩
  have hl := h.le
  have hn := h.ne
  cases a with
  | base =>
    cases b with
    | base => tauto
    | mid i => exact hl.elim
    | edg i b => tauto
  | mid i =>
    cases b with
    | base => exact hl.elim
    | mid k =>
      subst k
      exact (hn rfl).elim
    | edg k b =>
      subst k
      exact ⟨i, b, Or.inr (Subtype.ext rfl)⟩
  | edg i s =>
    cases b with
    | base => exact hl.elim
    | mid k => exact hl.elim
    | edg k c =>
      rcases hl with ⟨rfl, rfl⟩
      exact (hn rfl).elim
end

section
open Comb
variable {α P : Type u} [PartialOrder P] (f : P → Rose α) (hf : IsPosetCover f)
theorem roseCover_incoming_edge_cases (q : P) (i : α) (b : Bool) (hq : f q = Rose.edg i b)
    (e : StrictOrdEdge P) (ht : e.1.2 = q) :
    e = hf.strictEdgeLiftTo (roseBaseEdge i b) q hq ∨
      e = hf.strictEdgeLiftTo (roseMidEdge i b) q hq := by
  obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hp :=
      (congrArg (fun r => r.1.2) he).symm.trans
        ((congrArg f ht).trans hq)
    obtain ⟨hk, hs⟩ := Rose.edg.inj hp
    subst k
    subst s
    exact Or.inl (hf.strictEdgeLiftTo_unique (roseBaseEdge i b) q hq e he ht)
  · have hp :=
      (congrArg (fun r => r.1.2) he).symm.trans
        ((congrArg f ht).trans hq)
    obtain ⟨hk, hs⟩ := Rose.edg.inj hp
    subst k
    subst s
    exact Or.inr (hf.strictEdgeLiftTo_unique (roseMidEdge i b) q hq e he ht)

/-- Exactly the two actual lifted midpoint incidences leave an actual midpoint vertex. -/
theorem roseCover_mid_outgoing_edge_cases (v : P) (i : α) (hv : f v = Rose.mid i)
    (e : StrictOrdEdge P) (hs : e.1.1 = v) :
    e = hf.strictEdgeLiftFrom (roseMidEdge i false) v hv ∨
      e = hf.strictEdgeLiftFrom (roseMidEdge i true) v hv := by
  obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hp :=
      (congrArg (fun r => r.1.1) he).symm.trans
        ((congrArg f hs).trans hv)
    cases hp
  · have hp :=
      (congrArg (fun r => r.1.1) he).symm.trans
        ((congrArg f hs).trans hv)
    have hk := Rose.mid.inj hp
    subst k
    have hl := hf.strictEdgeLiftFrom_unique (roseMidEdge i b) v hv e he hs
    cases b
    · exact Or.inl hl
    · exact Or.inr hl

include hf in
/-- No actual strict edge enters a lifted rose midpoint. -/
theorem roseCover_mid_no_incoming (v : P) (i : α) (hv : f v = Rose.mid i)
    (e : StrictOrdEdge P) : e.1.2 ≠ v := by
  intro ht
  obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he <;>
    have hp := (congrArg (fun r => r.1.2) he).symm.trans
      ((congrArg f ht).trans hv) <;> cases hp

include hf in
/-- No actual strict edge leaves a lifted rose edge-end. -/
theorem roseCover_end_no_outgoing (q : P) (i : α) (b : Bool)
    (hq : f q = Rose.edg i b) (e : StrictOrdEdge P) : e.1.1 ≠ q := by
  intro hs
  obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he <;>
    have hp := (congrArg (fun r => r.1.1) he).symm.trans
      ((congrArg f hs).trans hq) <;> cases hp
theorem roseCover_boundary_mid v i (hv : f v = Rose.mid i)
    (c : StrictOrdEdge P →₀ ℤ) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c v =
      -c (hf.strictEdgeLiftFrom (roseMidEdge i false) v hv) -
        c (hf.strictEdgeLiftFrom (roseMidEdge i true) v hv) := by
  let l := hf.strictEdgeLiftFrom (roseMidEdge i false) v hv
  let r := hf.strictEdgeLiftFrom (roseMidEdge i true) v hv
  have hl : l.1.1 = v := rfl
  have hr : r.1.1 = v := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) h
    rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
    have hb := congrArg (fun e => e.1.2) hp
    cases hb
  change FiniteChains.Comb.bdry1 (strictOrderCx P) c v = -c l - c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    rw [bdry1_single (X := strictOrderCx P)]
    have ht := roseCover_mid_no_incoming f hf v i hv e
    by_cases he : e = l
    · simp_all [strictOrderCx, hne.symm]
    · by_cases her : e = r
      · simp_all [strictOrderCx]
      · have hs : e.1.1 ≠ v := by
          intro h
          exact (roseCover_mid_outgoing_edge_cases f hf v i hv e h).elim he her
        simp [strictOrderCx, ht, hs, he, her]

/-- The edge-end boundary equation for the actual finite chain complex of a rose cover. -/
theorem roseCover_boundary_end q i b (hq : f q = Rose.edg i b)
    (c : StrictOrdEdge P →₀ ℤ) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c q =
      c (hf.strictEdgeLiftTo (roseBaseEdge i b) q hq) +
        c (hf.strictEdgeLiftTo (roseMidEdge i b) q hq) := by
  let l := hf.strictEdgeLiftTo (roseBaseEdge i b) q hq
  let r := hf.strictEdgeLiftTo (roseMidEdge i b) q hq
  have hl : l.1.2 = q := rfl
  have hr : r.1.2 = q := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) h
    rw [hf.strictEdgeLiftTo_projection, hf.strictEdgeLiftTo_projection] at hp
    have hb := congrArg (fun e => e.1.1) hp
    cases hb
  change FiniteChains.Comb.bdry1 (strictOrderCx P) c q = c l + c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    rw [bdry1_single (X := strictOrderCx P)]
    have hs := roseCover_end_no_outgoing f hf q i b hq e
    by_cases he : e = l
    · simp_all [strictOrderCx, hne.symm]
    · by_cases her : e = r
      · simp_all [strictOrderCx]
      · have ht : e.1.2 ≠ q := by
          intro h
          exact (roseCover_incoming_edge_cases f hf q i b hq e h).elim he her
        simp [strictOrderCx, ht, hs, he, her]

def roseCoverGeneratorEdges : Set (StrictOrdEdge P) :=
  {e | ∃ i, (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true}

/-- Restrict the actual finite chain to its selected generator incidences. -/
def roseCoverGeneratorCoordinates :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (roseCoverGeneratorEdges f hf →₀ ℤ) :=
  Finsupp.lsubtypeDomain (roseCoverGeneratorEdges f hf)

def roseCoverMidpoints := {p : P × α // f p.1 = Rose.mid p.2}

/-- The actual positive selected incidence leaving a lifted midpoint. -/
def roseCoverMidpointEdge (p : roseCoverMidpoints f) :
    roseCoverGeneratorEdges f hf :=
  ⟨hf.strictEdgeLiftFrom (roseMidEdge p.val.2 true) p.val.1 p.property,
    p.val.2, hf.strictEdgeLiftFrom_projection _ _ _⟩

theorem roseCoverMidpointEdge_injective : Function.Injective (roseCoverMidpointEdge f hf) := by
  intro p q h
  have he := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun e => e.val.1) he
  · have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) he
    change (strictOrderCxMap f hf.strictMono).onE
      (hf.strictEdgeLiftFrom (roseMidEdge p.val.2 true) p.val.1 p.property) =
      (strictOrderCxMap f hf.strictMono).onE
        (hf.strictEdgeLiftFrom (roseMidEdge q.val.2 true) q.val.1 q.property) at hp
    rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
    exact Rose.mid.inj (congrArg (fun e => e.val.1) hp)

theorem roseCoverMidpointEdge_surjective : Function.Surjective (roseCoverMidpointEdge f hf) := by
  rintro ⟨e, i, he⟩
  have hv :=
    congrArg (fun r => r.val.1) he
  refine ⟨⟨(e.val.1, i), hv⟩, ?_⟩
  ext
  exact (hf.strictEdgeLiftFrom_unique (roseMidEdge i true) e.val.1 hv e he rfl).symm

/-- A proved equivalence between actual midpoint vertices and selected actual incidence edges. -/
def roseCoverMidpointEdgeEquiv :
    roseCoverMidpoints f ≃ roseCoverGeneratorEdges f hf :=
  Equiv.ofBijective (roseCoverMidpointEdge f hf)
    ⟨roseCoverMidpointEdge_injective f hf, roseCoverMidpointEdge_surjective f hf⟩

def roseCoverMidpointEndEdge (p : roseCoverMidpoints f) (b : Bool) :
    StrictOrdEdge P := hf.strictEdgeLiftFrom (roseMidEdge p.val.2 b) p.val.1 p.property

/-- The actual incidence from a lifted base vertex to the same lifted end. -/
def roseCoverMidpointBaseEdge (p : roseCoverMidpoints f) (b : Bool) :
    StrictOrdEdge P := hf.strictEdgeLiftTo (roseBaseEdge p.val.2 b)
      (roseCoverMidpointEndEdge f hf p b).val.2
      (congrArg (fun e => e.val.2)
        (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 b) p.val.1 p.property))

/-- The genuine four-incidence lift of a rose generator. -/
def roseCoverGeneratorChain (p : roseCoverMidpoints f) : StrictOrdEdge P →₀ ℤ :=
  Finsupp.single (roseCoverMidpointBaseEdge f hf p false) 1 -
    Finsupp.single (roseCoverMidpointEndEdge f hf p false) 1 +
    Finsupp.single (roseCoverMidpointEndEdge f hf p true) 1 -
    Finsupp.single (roseCoverMidpointBaseEdge f hf p true) 1

/-- The lifted generator chain has precisely the difference of its actual base endpoints as boundary. -/
theorem roseCoverGeneratorChain_boundary p :
    FiniteChains.Comb.bdry1 (strictOrderCx P) (roseCoverGeneratorChain f hf p) =
      Finsupp.single (roseCoverMidpointBaseEdge f hf p true).val.1 1 -
        Finsupp.single (roseCoverMidpointBaseEdge f hf p false).val.1 1 := by
  unfold roseCoverGeneratorChain
  rw [map_sub, map_add, map_sub]
  rw [bdry1_single (X := strictOrderCx P), bdry1_single (X := strictOrderCx P),
    bdry1_single (X := strictOrderCx P), bdry1_single (X := strictOrderCx P)]
  simp [one_smul]
  change (Finsupp.single (roseCoverMidpointEndEdge f hf p false).val.2 1 -
      Finsupp.single (roseCoverMidpointBaseEdge f hf p false).val.1 1) -
    (Finsupp.single (roseCoverMidpointEndEdge f hf p false).val.2 1 -
      Finsupp.single p.val.1 1) +
    (Finsupp.single (roseCoverMidpointEndEdge f hf p true).val.2 1 -
      Finsupp.single p.val.1 1) -
    (Finsupp.single (roseCoverMidpointEndEdge f hf p true).val.2 1 -
      Finsupp.single (roseCoverMidpointBaseEdge f hf p true).val.1 1) = _
  abel

/-- The selected incidence coordinates of the genuine generator chain are a unit vector. -/
theorem roseCoverGeneratorChain_coordinates p :
    roseCoverGeneratorCoordinates f hf (roseCoverGeneratorChain f hf p) =
      Finsupp.single (roseCoverMidpointEdge f hf p) 1 := by
  ext e
  obtain ⟨i, hi⟩ := e.property
  have hn : ∀ b, roseCoverMidpointBaseEdge f hf p b ≠ e.val := by
    intro b he
    have hp := (hf.strictEdgeLiftTo_projection (roseBaseEdge p.val.2 b)
      (roseCoverMidpointEndEdge f hf p b).val.2 _).symm.trans
        ((congrArg ((strictOrderCxMap f hf.strictMono).onE) he).trans hi)
    have hs := congrArg (fun r => r.val.1) hp
    cases hs
  have hm : roseCoverMidpointEndEdge f hf p false ≠ e.val := by
    intro he
    have hp := (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 false)
      p.val.1 p.property).symm.trans
        ((congrArg ((strictOrderCxMap f hf.strictMono).onE) he).trans hi)
    have ht := congrArg (fun r => r.val.2) hp
    exact Bool.noConfusion (Rose.edg.inj ht).2
  change (roseCoverGeneratorChain f hf p) e.val =
    (Finsupp.single (roseCoverMidpointEdge f hf p) 1) e
  unfold roseCoverGeneratorChain
  simp
  rw [Finsupp.single_eq_of_ne (Ne.symm (hn false)), Finsupp.single_eq_of_ne (Ne.symm hm),
    Finsupp.single_eq_of_ne (Ne.symm (hn true))]
  simp
  have heq : (roseCoverMidpointEndEdge f hf p true = e.val) ↔
      (roseCoverMidpointEdge f hf p = e) := by
    constructor <;> aesop
  grind

theorem roseCover_chain_eq_zero_of_boundary_off_base (c : StrictOrdEdge P →₀ ℤ)
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0)
    (hz : ∀ (e : StrictOrdEdge P) (i : α),
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true → c e = 0) : c = 0 := by
  have hm : ∀ (e : StrictOrdEdge P) (i : α) (b : Bool),
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i b → c e = 0 := by
    intro e i b he
    cases b with
    | true => exact hz e i he
    | false =>
      have hv : f e.1.1 = Rose.mid i :=
        congrArg (fun r => r.1.1) he
      have hl := hf.strictEdgeLiftFrom_unique (roseMidEdge i false) e.1.1 hv e he rfl
      have hr := hz (hf.strictEdgeLiftFrom (roseMidEdge i true) e.1.1 hv) i
        (hf.strictEdgeLiftFrom_projection _ _ _)
      have hb := roseCover_boundary_mid f hf e.1.1 i hv c
      have hn : f e.1.1 ≠ Rose.base := by rw [hv]; intro h; cases h
      rw [hc e.1.1 hn, ← hl, hr] at hb
      omega
  ext e
  obtain ⟨i, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hq : f e.1.2 = Rose.edg i b :=
      congrArg (fun r => r.1.2) he
    have hl := hf.strictEdgeLiftTo_unique (roseBaseEdge i b) e.1.2 hq e he rfl
    have hr := hm (hf.strictEdgeLiftTo (roseMidEdge i b) e.1.2 hq) i b
      (hf.strictEdgeLiftTo_projection _ _ _)
    have hb := roseCover_boundary_end f hf e.1.2 i b hq c
    have hn : f e.1.2 ≠ Rose.base := by rw [hq]; intro h; cases h
    rw [hc e.1.2 hn, ← hl, hr] at hb
    simpa using hb.symm
  · exact hm e i b he

/-- Realize arbitrary finite selected coefficients by genuine generator chains. -/
def roseCoverRealizeGeneratorCoordinates :
    (roseCoverGeneratorEdges f hf →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e =>
    roseCoverGeneratorChain f hf ((roseCoverMidpointEdgeEquiv f hf).symm e))

/-- Realization recovers exactly the prescribed actual selected coefficients. -/
theorem roseCoverRealizeGeneratorCoordinates_coordinates
    c :
    roseCoverGeneratorCoordinates f hf (roseCoverRealizeGeneratorCoordinates f hf c) = c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_coordinates]
    change n • Finsupp.single ((roseCoverMidpointEdgeEquiv f hf)
      ((roseCoverMidpointEdgeEquiv f hf).symm e)) (1 : ℤ) = _
    rw [Equiv.apply_symm_apply, Finsupp.smul_single]
    simp

  | _ => simp_all
/-- Every realized finite generator chain has zero boundary outside the actual base fibre. -/
theorem roseCoverRealizeGeneratorCoordinates_boundary_off_base
    c v (hv : f v ≠ Rose.base) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) (roseCoverRealizeGeneratorCoordinates f hf c) v = 0 := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_boundary]
    let p := (roseCoverMidpointEdgeEquiv f hf).symm e
    have hn : ∀ b, v ≠ (roseCoverMidpointBaseEdge f hf p b).val.1 := by
      intro b he
      apply hv
      have hp := hf.strictEdgeLiftTo_projection (roseBaseEdge p.val.2 b)
        (roseCoverMidpointEndEdge f hf p b).val.2
        (congrArg (fun r => r.val.2)
          (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 b) p.val.1 p.property))
      exact (congrArg f he).trans (congrArg (fun r => r.val.1) hp)
    aesop

  | _ => simp_all
/-- Every finite chain with boundary supported on the base fibre is reconstructed from its actual coordinates. -/
theorem roseCover_chain_reconstruct c
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0) :
    roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c := by
  apply sub_eq_zero.mp
  apply roseCover_chain_eq_zero_of_boundary_off_base f hf
  · simp_all [map_sub, Finsupp.sub_apply, roseCoverRealizeGeneratorCoordinates_boundary_off_base]
  · intro e i he
    have h := congrArg (fun z => z ⟨e, i, he⟩)
      (roseCoverRealizeGeneratorCoordinates_coordinates f hf (roseCoverGeneratorCoordinates f hf c))
    rw [Finsupp.sub_apply]
    exact sub_eq_zero.mpr h

/-- Genuine finite one-cycles are reconstructed from their actual selected incidence coefficients. -/
theorem roseCover_cycle_reconstruct c
    (hc : FiniteChains.Comb.bdry1 (strictOrderCx P) c = 0) :
    roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c := by simp_all [Finsupp.zero_apply, roseCover_chain_reconstruct]

/-- For genuine cycles the actual selected coordinate equation is equivalent to chain vanishing. -/
theorem roseCover_cycle_eq_zero_iff_coordinates c
    (hc : FiniteChains.Comb.bdry1 (strictOrderCx P) c = 0) :
    c = 0 ↔ roseCoverGeneratorCoordinates f hf c = 0 := by
  constructor
  · simp_all
  · intro h
    have hr := roseCover_cycle_reconstruct f hf c hc
    rw [h, map_zero] at hr
    exact hr.symm

end

section
open Comb
variable {α : Type u}
def roseRootPath : Rose α → List ((orderCx (Rose α)).E × Bool)
  | .base => []
  | .mid i => [ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false)]
  | .edg i b => [ordPos (Rose.base_le_edg i b)]

theorem roseRootPath_isPath v :
    IsPath (orderCx (Rose α)).src (orderCx (Rose α)).tgt (roseRootPath v) Rose.base v := by
  cases v with
  | base => rfl
  | mid i => tauto
  | edg i b => exact ⟨rfl, rfl⟩

/-- The actual four-edge generator loop in the rose. -/
def roseGeneratorLoop (i : α) : Loop (orderCx (Rose α)) Rose.base :=
  ⟨[ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false),
    ordPos (Rose.mid_le_edg i true), ordNeg (Rose.base_le_edg i true)],
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Every rooted base incidence is a tree loop and has trivial actual class. -/
theorem roseRooted_base (i : α) (b : Bool) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.base_le_edg i b))) = 1 := by
  apply Quotient.sound
  exact htpy_append_revPath (isPath_ordPos (Rose.base_le_edg i b))

/-- The remaining tree incidence at the midpoint has trivial actual class. -/
theorem roseRooted_mid_false (i : α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.mid_le_edg i false))) = 1 := by
  apply Quotient.sound
  have h := (htpy_revPath_append (isPath_ordPos (Rose.mid_le_edg i false))).congr_append
    (isPath_ordPos (Rose.base_le_edg i false))
    (isPath_revPath (isPath_ordPos (Rose.base_le_edg i false)))
  have h' : Htpy (orderCx (Rose α)) Rose.base Rose.base
      [ordPos (Rose.base_le_edg i false), ordNeg (Rose.mid_le_edg i false),
        ordPos (Rose.mid_le_edg i false), ordNeg (Rose.base_le_edg i false)]
      [ordPos (Rose.base_le_edg i false), ordNeg (Rose.base_le_edg i false)] := by
    simpa only [revPath, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.map_nil, revGerm, Bool.not, ordPos, ordNeg,
      List.cons_append, List.nil_append] using h
  exact h'.trans (htpy_append_revPath (isPath_ordPos (Rose.base_le_edg i false)))

/-- The non-tree midpoint incidence closes to the concrete generator loop. -/
theorem roseRooted_mid_true (i : α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (Rose.mid_le_edg i true))) = Pi1.mk (roseGeneratorLoop i) := rfl

/-- Reflexive actual rose edges contribute no rooted loop class. -/
theorem roseRooted_self (v : Rose α) :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
      (ordPos (le_refl v))) = 1 := by
  apply Quotient.sound
  have h := (htpy_ordSelf_nil v).congr_append (roseRootPath_isPath v)
    (isPath_revPath (roseRootPath_isPath v))
  have h' : Htpy (orderCx (Rose α)) Rose.base Rose.base
      (roseRootPath v ++ [ordPos (le_refl v)] ++ revPath (roseRootPath v))
      (roseRootPath v ++ revPath (roseRootPath v)) := by
    simpa using h
  exact h'.trans (htpy_append_revPath (roseRootPath_isPath v))

/-- Every positive actual rose germ class is in the image of the concrete generator map. -/
theorem roseRooted_positive_mem_range e :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath (e, true)) ∈
      (loopHom (roseGeneratorLoop (α := α))).range := by
  rcases e with ⟨⟨a, b⟩, h⟩
  by_cases hab : a = b
  · subst b
    erw [roseRooted_self]
    exact Subgroup.one_mem _
  · let d : StrictOrdEdge (Rose α) := ⟨(a, b), lt_of_le_of_ne h hab⟩
    obtain ⟨i, c, hd | hd⟩ := rose_strict_edge_cases d
    · have he : (⟨(a, b), h⟩ : OrdEdge (Rose α)) =
          (ordPos (Rose.base_le_edg i c)).1 :=
        Subtype.ext (congrArg (fun z => z.val) hd)
      change Pi1.mk (rootedGermLoop (X := orderCx (Rose α)) roseRootPath roseRootPath_isPath
        ((⟨(a, b), h⟩ : OrdEdge (Rose α)), true)) ∈ _
      rw [he]
      change Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
        (ordPos (Rose.base_le_edg i c))) ∈ _
      rw [roseRooted_base]
      exact Subgroup.one_mem _
    · have he : (⟨(a, b), h⟩ : OrdEdge (Rose α)) =
          (ordPos (Rose.mid_le_edg i c)).1 :=
        Subtype.ext (congrArg (fun z => z.val) hd)
      change Pi1.mk (rootedGermLoop (X := orderCx (Rose α)) roseRootPath roseRootPath_isPath
        ((⟨(a, b), h⟩ : OrdEdge (Rose α)), true)) ∈ _
      rw [he]
      change Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath
        (ordPos (Rose.mid_le_edg i c))) ∈ _
      cases c
      · rw [roseRooted_mid_false]
        exact Subgroup.one_mem _
      · rw [roseRooted_mid_true]
        exact ⟨FreeGroup.of i, loopHom_of _ _⟩

/-- Every oriented actual rose germ class lies in the image of its generator map. -/
theorem roseRooted_mem_range e :
    Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath e) ∈
      (loopHom (roseGeneratorLoop (α := α))).range := by
  rcases e with ⟨e, b⟩
  cases b
  · have h := rootedGermLoop_rev roseRootPath roseRootPath_isPath (e, true)
    erw [h]
    exact Subgroup.inv_mem _ (roseRooted_positive_mem_range e)
  · exact roseRooted_positive_mem_range e

/-- The actual rose fundamental group is generated by its concrete generator loops. -/
theorem roseLoopHom_surjective :
    Function.Surjective (loopHom (roseGeneratorLoop (α := α))) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    have h := rootedPathLoop_eq_prod roseRootPath roseRootPath_isPath p.val
      Rose.base Rose.base p.property
    simp [rootedPathLoop, roseRootPath, revPath_nil (X := orderCx (Rose α)), List.nil_append,
      List.append_nil] at h
    have hm : (p.val.map (fun e =>
        Pi1.mk (rootedGermLoop roseRootPath roseRootPath_isPath e))).prod ∈
        (loopHom (roseGeneratorLoop (α := α))).range := by
      induction p.val with
      | nil => exact Subgroup.one_mem _
      | cons e l ih =>
        exact Subgroup.mul_mem _ (roseRooted_mem_range e) ih
    rw [← h] at hm
    exact hm
end

end FiniteChains.PresModel

namespace FiniteChains.RelativeAttachment
section
variable {A D P : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]
def attachmentBoundaryReparamForward (a : A → P) (i : A → D) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    C(Space a i, Space (a ∘ b.symm) Subtype.val) :=
  desc a i ⟨old (a ∘ b.symm) Subtype.val, old_continuous _ _⟩
    ⟨cell (a ∘ b.symm) Subtype.val, cell_continuous _ _⟩ (fun x => by
      change old (a ∘ b.symm) Subtype.val (a x) = cell (a ∘ b.symm) Subtype.val (i x)
      rw [← hb x, cell_boundary _ Subtype.val Subtype.val_injective]
      exact congrArg (old (a ∘ b.symm) Subtype.val)
        (congrArg a (b.symm_apply_apply x)).symm)

def attachmentBoundaryReparamBackward (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    C(Space (a ∘ b.symm) Subtype.val, Space a i) :=
  desc (a ∘ b.symm) Subtype.val ⟨old a i, old_continuous _ _⟩
    ⟨cell a i, cell_continuous _ _⟩ (fun x => by
      change old a i (a (b.symm x)) = cell a i x.val
      have hx : i (b.symm x) = x.val :=
        (hb (b.symm x)).symm.trans (congrArg Subtype.val (b.apply_symm_apply x))
      rw [← hx, cell_boundary a i hi])

def attachmentBoundaryReparam (a : A → P) (i : A → D)
    (hi : Function.Injective i) (S : Set D)
    (b : A ≃ₜ S) (hb : ∀ x, (b x).val = i x) :
    Space a i ≃ₜ Space (a ∘ b.symm) Subtype.val where
  toFun := attachmentBoundaryReparamForward a i S b hb
  invFun := attachmentBoundaryReparamBackward a i hi S b hb
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective a i z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell a i d)) = cell a i d
      simp only [desc_cell, ContinuousMap.coe_mk]
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective (a ∘ b.symm) Subtype.val z
    cases w with
    | inl p => rfl
    | inr d =>
      change desc _ _ _ _ _ (desc _ _ _ _ _ (cell (a ∘ b.symm) Subtype.val d)) = _
      simp only [desc_cell, ContinuousMap.coe_mk]
      rfl
  continuous_toFun := (attachmentBoundaryReparamForward a i S b hb).continuous
  continuous_invFun := (attachmentBoundaryReparamBackward a i hi S b hb).continuous


@[simp] theorem attachmentBoundaryReparam_cell (a : A → P) (i : A → D)
    hi S
    b (hb : ∀ x, (b x).val = i x) d :
    attachmentBoundaryReparam a i hi S b hb (cell a i d) =
      cell (a ∘ b.symm) Subtype.val d := by
  change attachmentBoundaryReparamForward a i S b hb (cell a i d) = _
  unfold attachmentBoundaryReparamForward
  rw [desc_cell]
  rfl


@[simp] theorem attachmentBoundaryReparam_symm_cell (a : A → P) (i : A → D)
    hi S
    b (hb : ∀ x, (b x).val = i x) d :
    (attachmentBoundaryReparam a i hi S b hb).symm (cell (a ∘ b.symm) Subtype.val d) =
      cell a i d := by
  change attachmentBoundaryReparamBackward a i hi S b hb
    (cell (a ∘ b.symm) Subtype.val d) = _
  unfold attachmentBoundaryReparamBackward
  rw [desc_cell]
  rfl
end

section
open Topology
variable {A B D Y : Type u} [TopologicalSpace B] [TopologicalSpace D]
  [TopologicalSpace Y] (r : A → B) (i : A → D)
  (f : C(B, Y)) (g : C(D, Y))
  (hbd : ∀ a, f (r a) = g (i a))
  (hf : Function.Injective f)
  (hsep : ∀ d, g d ∈ Set.range f ↔ d ∈ Set.range i)
  (hnew : ∀ d e, d ∉ Set.range i → e ∉ Set.range i → g d = g e → d = e)
  (hq : IsQuotientMap (Sum.elim f g))
def attachmentQuotientHomeomorph : Space r i ≃ₜ Y := by
  let F := desc r i f g hbd
  have hcomp : F ∘ quotientMap r i = Sum.elim f g := by
    funext z
    rcases z with b | d
    · exact desc_old r i f g hbd b
    · exact desc_cell r i f g hbd d
  have hFq : IsQuotientMap F := IsQuotientMap.of_comp
    (quotientMap_continuous r i) F.continuous (hcomp.symm ▸ hq)
  have hFi : Function.Injective F := by
    rintro (b | d) (c | e) he
    · exact congrArg Sum.inl (hf he)
    · have hd : g e.val ∈ Set.range f := ⟨b, he⟩
      exact (e.property ((hsep e.val).mp hd)).elim
    · have hd : g d.val ∈ Set.range f := ⟨c, he.symm⟩
      exact (d.property ((hsep d.val).mp hd)).elim
    · exact congrArg Sum.inr (Subtype.ext (hnew d.val e.val d.property e.property he))
  let E := Equiv.ofBijective F ⟨hFi, hFq.surjective⟩
  refine { E with continuous_toFun := F.continuous, continuous_invFun := ?_ }
  apply hFq.continuous_iff.mpr
  change Continuous (E.symm ∘ F)
  have he : E.symm ∘ F = id := funext E.symm_apply_apply
  rw [he]
  exact continuous_id

@[simp] theorem attachmentQuotientHomeomorph_old b :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (old r i b) = f b :=
  desc_old r i f g hbd b

@[simp] theorem attachmentQuotientHomeomorph_cell d :
    attachmentQuotientHomeomorph r i f g hbd hf hsep hnew hq (cell r i d) = g d :=
  desc_cell r i f g hbd d
end

section
open scoped unitInterval Topology
variable (E : Type u) [NormedAddCommGroup E]
abbrev ClosedUnitBall := {x : E // ‖x‖ ≤ 1}
abbrev UnitBoundary := {x : E // ‖x‖ = 1}

def unitBoundaryInclusion : C(UnitBoundary E, ClosedUnitBall E) :=
  ⟨fun x => ⟨x.val, x.property.le⟩, continuous_subtype_val.subtype_mk _⟩

abbrev BallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ ‖z.2.val‖ = 1}

variable {E}

def cylinderDenominator (z : I × ClosedUnitBall E) : ℝ :=
  max (2 - (z.1 : ℝ)) (2 * ‖z.2.val‖)

theorem cylinderDenominator_pos (z : I × ClosedUnitBall E) :
    0 < cylinderDenominator z := by
  have h := z.1.2.2
  have hle : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left _ _
  linarith

theorem cylinderDenominator_le_two (z : I × ClosedUnitBall E) :
    cylinderDenominator z ≤ 2 := by
  apply max_le
  · grind
  · grind

def cylinderScale (z : I × ClosedUnitBall E) : ℝ :=
  2 / cylinderDenominator z

theorem cylinderScale_nonneg (z : I × ClosedUnitBall E) :
    0 ≤ cylinderScale z :=
  div_nonneg (by norm_num) (cylinderDenominator_pos z).le

theorem cylinderScale_mul_denominator (z : I × ClosedUnitBall E) :
    cylinderScale z * cylinderDenominator z = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (cylinderDenominator_pos z))

theorem cylinderScale_one_le (z : I × ClosedUnitBall E) :
    1 ≤ cylinderScale z := by
  apply (le_div_iff₀ (cylinderDenominator_pos z)).mpr
  simpa [one_mul] using cylinderDenominator_le_two z

theorem cylinderScale_continuous :
    Continuous (cylinderScale : I × ClosedUnitBall E → ℝ) := by
  apply continuous_const.div
  · unfold cylinderDenominator
    fun_prop
  · simp [ne_of_gt, cylinderDenominator_pos]

def cylinderTime (z : I × ClosedUnitBall E) : I :=
  ⟨2 - cylinderScale z * (2 - (z.1 : ℝ)), by
    have hscale := cylinderScale_nonneg z
    have hmul := cylinderScale_mul_denominator z
    have hden : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left _ _
    have hbound := mul_le_mul_of_nonneg_left hden hscale
    constructor
    · linarith
    · have hone := cylinderScale_one_le z
      have ht : 1 ≤ 2 - (z.1 : ℝ) := by linarith [z.1.2.2]
      have hlower := mul_le_mul_of_nonneg_left ht hscale
      linarith⟩


variable [NormedSpace ℝ E]

def cylinderPoint (z : I × ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨cylinderScale z • z.2.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    have hden : 2 * ‖z.2.val‖ ≤ cylinderDenominator z := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hden (cylinderScale_nonneg z)
    have he := cylinderScale_mul_denominator z
    nlinarith⟩

theorem cylinderPoint_continuous :
    Continuous (cylinderPoint : I × ClosedUnitBall E → ClosedUnitBall E) :=
  (cylinderScale_continuous.smul continuous_snd.subtype_val).subtype_mk _

theorem cylinderTime_or_point_boundary (z : I × ClosedUnitBall E) :
    cylinderTime z = 0 ∨ ‖(cylinderPoint z).val‖ = 1 := by
  by_cases h : 2 * ‖z.2.val‖ ≤ 2 - (z.1 : ℝ)
  · left
    ext
    have he := cylinderScale_mul_denominator z
    rw [cylinderDenominator, max_eq_left h] at he
    change 2 - cylinderScale z * (2 - (z.1 : ℝ)) = 0
    linarith
  · right
    have he := cylinderScale_mul_denominator z
    rw [cylinderDenominator, max_eq_right (le_of_not_ge h)] at he
    erw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cylinderScale_nonneg z)]
    nlinarith

/-- The actual cylinder retraction, valid for every real normed vector space. -/
def ballCylinderRetraction : C(I × ClosedUnitBall E, BallCylinderBoundary E) :=
  ⟨fun z => ⟨(cylinderTime z, cylinderPoint z), cylinderTime_or_point_boundary z⟩,
    (((continuous_const.sub (cylinderScale_continuous.mul
          (continuous_const.sub continuous_fst.subtype_val))).subtype_mk _).prodMk cylinderPoint_continuous).subtype_mk _⟩

theorem cylinderScale_eq_one (z : I × ClosedUnitBall E)
    (hz : z.1 = 0 ∨ ‖z.2.val‖ = 1) : cylinderScale z = 1 := by
  have hden : cylinderDenominator z = 2 := by
    apply le_antisymm (cylinderDenominator_le_two z)
    rcases hz with ht | hx
    · have h : 2 - (z.1 : ℝ) ≤ cylinderDenominator z := le_max_left _ _
      rw [ht] at h
      simpa [sub_zero] using h
    · have h : 2 * ‖z.2.val‖ ≤ cylinderDenominator z := le_max_right _ _
      simpa [hx, mul_one] using h
  simp [cylinderScale, hden, div_self]

theorem ballCylinderRetraction_fixed (z : BallCylinderBoundary E) :
    ballCylinderRetraction z.val = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 - cylinderScale z.val * (2 - (z.val.1 : ℝ)) = (z.val.1 : ℝ)
    rw [cylinderScale_eq_one z.val z.property]
    ring
  · apply Subtype.ext
    change cylinderScale z.val • z.val.2.val = z.val.2.val
    rw [cylinderScale_eq_one z.val z.property, one_smul]

variable {Z : Type v} [TopologicalSpace Z]

def ballBoundaryPastingFun (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z)) (z : BallCylinderBoundary E) : Z :=
  if ht : z.val.1 = 0 then f z.val.2
  else H (z.val.1, ⟨z.val.2.val, z.property.resolve_left ht⟩)

theorem ballBoundaryPastingFun_bottom (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z)) (z : BallCylinderBoundary E) (hz : z.val.1 = 0) :
    ballBoundaryPastingFun f H z = f z.val.2 := by simp_all [ballBoundaryPastingFun]

theorem ballBoundaryPastingFun_side (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x))
    (z : BallCylinderBoundary E) (hz : ‖z.val.2.val‖ = 1) :
    ballBoundaryPastingFun f H z = H (z.val.1, ⟨z.val.2.val, hz⟩) := by
  by_cases ht : z.val.1 = 0
  · rw [ballBoundaryPastingFun_bottom f H z ht, ht, h₀]
    rfl
  · simp_all [ballBoundaryPastingFun]

/-- The supplied disk map and its boundary homotopy paste continuously on
the closed bottom and side of the cylinder. -/
def ballBoundaryPasting (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :
    C(BallCylinderBoundary E, Z) where
  toFun := ballBoundaryPastingFun f H
  continuous_toFun := by
    let B : Set (BallCylinderBoundary E) := {z | z.val.1 = 0}
    let S : Set (BallCylinderBoundary E) := {z | ‖z.val.2.val‖ = 1}
    have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
    have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    have hcover : B ∪ S = Set.univ := by
      apply Set.eq_univ_of_forall
      exact fun z => z.property
    have hf : ContinuousOn (ballBoundaryPastingFun f H) B := by
      apply ((f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      intro z hz
      exact ballBoundaryPastingFun_bottom f H z hz
    have hh : ContinuousOn (ballBoundaryPastingFun f H) S := by
      rw [continuousOn_iff_continuous_domRestrict]
      let k : C(S, I × UnitBoundary E) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2.val, z.property⟩)
        continuous_toFun := by fun_prop }
      have he : S.domRestrict (ballBoundaryPastingFun f H) = H ∘ k := by
        funext z
        exact ballBoundaryPastingFun_side f H h₀ z.val z.property
      rw [he]
      exact H.continuous.comp k.continuous
    rw [← continuousOn_univ, ← hcover]
    exact hf.union_of_isClosed hh hB hS

/-- Explicit homotopy extension across a closed disk. -/
def ballHomotopyExtension (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) :
    C(I × ClosedUnitBall E, Z) :=
  (ballBoundaryPasting f H h₀).comp ballCylinderRetraction

@[simp] theorem ballHomotopyExtension_zero (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x)) (x : ClosedUnitBall E) :
    ballHomotopyExtension f H h₀ (0, x) = f x := by
  change ballBoundaryPasting f H h₀ (ballCylinderRetraction (0, x)) = f x
  rw [ballCylinderRetraction_fixed (⟨(0, x), Or.inl rfl⟩ : BallCylinderBoundary E)]
  exact ballBoundaryPastingFun_bottom f H _ rfl

@[simp] theorem ballHomotopyExtension_boundary (f : C(ClosedUnitBall E, Z))
    (H : C(I × UnitBoundary E, Z))
    (h₀ : ∀ x, H (0, x) = f (unitBoundaryInclusion E x))
    (t : I) (x : UnitBoundary E) :
    ballHomotopyExtension f H h₀ (t, unitBoundaryInclusion E x) = H (t, x) := by
  change ballBoundaryPasting f H h₀
    (ballCylinderRetraction (t, unitBoundaryInclusion E x)) = H (t, x)
  rw [ballCylinderRetraction_fixed
    (⟨(t, unitBoundaryInclusion E x), Or.inr x.property⟩ : BallCylinderBoundary E)]
  exact ballBoundaryPastingFun_side f H h₀ _ x.property
end

section
open scoped Topology unitInterval
open Topology
abbrev SquareSide := Fin 2 × Bool
abbrev SquareBoundary := (Cube.boundary (Fin 2) : Set (Fin 2 → I))

def boolEndpoint (b : Bool) : I := if b then 1 else 0

theorem boolEndpoint_injective : Function.Injective boolEndpoint := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolEndpoint]

theorem boolEndpoint_zero_or_one b : boolEndpoint b = 0 ∨ boolEndpoint b = 1 := by simp [boolEndpoint]

def squareSideMap (s : SquareSide) : C(I, SquareBoundary) where
  toFun t := ⟨Whitehead.squareEdge s.1 (boolEndpoint s.2) t, s.1, by
    rcases boolEndpoint_zero_or_one s.2 with h | h
    · exact Or.inl (by simp [Whitehead.squareEdge, h])
    · exact Or.inr (by simp [Whitehead.squareEdge, h])⟩
  continuous_toFun := (Whitehead.squareEdge_continuous _ _).subtype_mk _

def squareSideQuotient : C((Σ _ : SquareSide, I), SquareBoundary) :=
  ⟨fun st => squareSideMap st.1 st.2, continuous_sigma (fun s => (squareSideMap s).continuous)⟩

theorem squareSideQuotient_surjective : Function.Surjective squareSideQuotient := by
  intro x
  obtain ⟨i, hi⟩ := x.property
  rcases hi with hi | hi
  · refine ⟨⟨(i, false), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]
  · refine ⟨⟨(i, true), x.val (if i = 0 then 1 else 0)⟩, ?_⟩
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all [squareSideQuotient, squareSideMap,
      Whitehead.squareEdge, boolEndpoint]

/-- Two different sides meet only at their prescribed endpoints. -/
theorem squareSideMap_fiber {s r} {t u}
    (h : squareSideMap s t = squareSideMap r u) :
    (s = r ∧ t = u) ∨ (t = boolEndpoint r.2 ∧ u = boolEndpoint s.2) := by
  have hv : Whitehead.squareEdge s.1 (boolEndpoint s.2) t =
      Whitehead.squareEdge r.1 (boolEndpoint r.2) u := congrArg Subtype.val h
  by_cases hi : s.1 = r.1
  · have hb : boolEndpoint s.2 = boolEndpoint r.2 := by
      have he := congrFun hv s.1
      simpa [Whitehead.squareEdge, hi] using he
    have hs := Prod.ext hi (boolEndpoint_injective hb)
    subst r
    have ht : t = u := by
      have he := congrFun hv (if s.1 = 0 then 1 else 0)
      rcases s with ⟨i, b⟩
      fin_cases i <;> simpa [Whitehead.squareEdge] using he
    exact Or.inl ⟨rfl, ht⟩
  · refine Or.inr ⟨?_, ?_⟩
    · have he := congrFun hv r.1
      simpa [Whitehead.squareEdge, hi, Ne.symm hi] using he
    · have he := congrFun hv s.1
      simpa [Whitehead.squareEdge, hi, Ne.symm hi] using he.symm


variable {X : Type} [TopologicalSpace X]

def squareBoundaryDesc (f : C((Σ _ : SquareSide, I), X))
    (hf : ∀ a b, squareSideQuotient a = squareSideQuotient b → f a = f b) :
    C(SquareBoundary, X) where
  toFun x := f (Function.surjInv squareSideQuotient_surjective x)
  continuous_toFun := by
    apply (squareSideQuotient.continuous.isClosedMap.isQuotientMap
          squareSideQuotient.continuous squareSideQuotient_surjective).continuous_iff.mpr
    have he : (fun x => f (Function.surjInv squareSideQuotient_surjective x)) ∘
        squareSideQuotient = f := by
      funext a
      exact hf _ a (Function.surjInv_eq squareSideQuotient_surjective _)
    rw [he]
    exact f.continuous

@[simp] theorem squareBoundaryDesc_side (f : C((Σ _ : SquareSide, I), X))
    (hf : ∀ a b, squareSideQuotient a = squareSideQuotient b → f a = f b)
    (s : SquareSide) (t : I) :
    squareBoundaryDesc f hf (squareSideMap s t) = f ⟨s, t⟩ :=
  hf _ _ (Function.surjInv_eq squareSideQuotient_surjective _)

def squareBoundaryPasting (f : SquareSide → C(I, X))
    (V : SquareBoundary → X)
    (hV : ∀ s t, t = 0 ∨ t = 1 → f s t = V (squareSideMap s t)) :
    C(SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), X) :=
    ⟨fun st => f st.1 st.2, continuous_sigma (fun s => (f s).continuous)⟩
  apply squareBoundaryDesc F
  rintro ⟨s, t⟩ ⟨r, u⟩ he
  change f s t = f r u
  rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
  · rfl
  · change t = boolEndpoint r.2 at ht
    change u = boolEndpoint s.2 at hu
    rw [hV s t (by rw [ht]; exact boolEndpoint_zero_or_one r.2),
      hV r u (by rw [hu]; exact boolEndpoint_zero_or_one s.2)]
    exact congrArg V he

@[simp] theorem squareBoundaryPasting_side (f : SquareSide → C(I, X))
    (V : SquareBoundary → X)
    (hV : ∀ s t, t = 0 ∨ t = 1 → f s t = V (squareSideMap s t))
    s t :
    squareBoundaryPasting f V hV (squareSideMap s t) = f s t := by
  unfold squareBoundaryPasting
  exact squareBoundaryDesc_side _ _ s t

/-- Jointly continuous side homotopies paste to a jointly continuous
boundary homotopy. Only corner values of `V` are used, so no continuity
of a chosen family of vertex paths over the whole boundary is required. -/
def squareBoundaryHomotopyPasting (H : SquareSide → C(I × I, X))
    (V : I → SquareBoundary → X)
    (hV : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = V τ (squareSideMap s t)) :
    C(I × SquareBoundary, X) := by
  let F : C((Σ _ : SquareSide, I), C(I, X)) :=
    ⟨fun st => ((H st.1).comp ⟨Prod.swap, continuous_swap⟩).curry st.2,
      continuous_sigma (fun s => ((H s).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous)⟩
  have hF : ∀ a b, squareSideQuotient a = squareSideQuotient b → F a = F b := by
    rintro ⟨s, t⟩ ⟨r, u⟩ he
    apply ContinuousMap.ext
    intro τ
    change H s (τ, t) = H r (τ, u)
    rcases squareSideMap_fiber he with ⟨rfl, rfl⟩ | ⟨ht, hu⟩
    · rfl
    · change t = boolEndpoint r.2 at ht
      change u = boolEndpoint s.2 at hu
      rw [hV s τ t (by rw [ht]; exact boolEndpoint_zero_or_one r.2),
        hV r τ u (by rw [hu]; exact boolEndpoint_zero_or_one s.2)]
      exact congrArg (V τ) he
  exact (squareBoundaryDesc F hF).uncurry.comp ⟨Prod.swap, continuous_swap⟩

@[simp] theorem squareBoundaryHomotopyPasting_side
    (H : SquareSide → C(I × I, X)) (V : I → SquareBoundary → X)
    (hV : ∀ s τ t, t = 0 ∨ t = 1 → H s (τ, t) = V τ (squareSideMap s t))
    (s : SquareSide) (τ t : I) :
    squareBoundaryHomotopyPasting H V hV (τ, squareSideMap s t) = H s (τ, t) := by
  dsimp only [squareBoundaryHomotopyPasting, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.uncurry_apply, Function.uncurry, Prod.swap]

  rw [squareBoundaryDesc_side]
  rfl
end

end FiniteChains.RelativeAttachment

section
/-! Characteristic maps for an arbitrary family of genuine disks attached
to a literal old space. The norm may be the sup norm used by classical CW
structures. No finiteness of the family is assumed. Pending Lean verification.
-/

open Topology

namespace FiniteChains.RelativeAttachment

variable (J E : Type u) [NormedAddCommGroup E]

abbrev DiskFamily := Σ _ : J, ClosedUnitBall E
abbrev BoundaryFamily := Σ _ : J, UnitBoundary E

def boundaryFamilyInclusion : BoundaryFamily J E → DiskFamily J E :=
  fun a => ⟨a.1, unitBoundaryInclusion E a.2⟩

theorem boundaryFamilyInclusion_range d :
    d ∈ Set.range (boundaryFamilyInclusion J E) ↔ ‖d.2.val‖ = 1 := by
  constructor
  · rintro ⟨⟨j, a⟩, rfl⟩
    exact a.property
  · aesop

theorem boundaryFamilyInclusion_isClosedEmbedding :
    IsClosedEmbedding (boundaryFamilyInclusion J E) := by
  constructor
  · change IsEmbedding (Sigma.map
      (β₁ := fun _ => UnitBoundary E) (β₂ := fun _ => ClosedUnitBall E) id
      (fun _ => (unitBoundaryInclusion E : UnitBoundary E → ClosedUnitBall E)))
    apply (isEmbedding_sigmaMap Function.injective_id).mpr
    intro j
    exact IsEmbedding.inclusion (fun _ h => h.le)
  · apply isClosed_sigma_iff.mpr
    intro j
    have he : (Sigma.mk j) ⁻¹' Set.range (boundaryFamilyInclusion J E) =
        {x : ClosedUnitBall E | ‖x.val‖ = 1} := by
      ext x
      exact boundaryFamilyInclusion_range J E ⟨j, x⟩
    rw [he]
    exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

variable {J E}
variable {X : Type u} [TopologicalSpace X]
  (r : BoundaryFamily J E → X) (x₀ : X)

abbrev DiskAttachment := Space r (boundaryFamilyInclusion J E)

/-- A total characteristic function; only its values on the closed ball
are used. Outside the disk it takes the chosen old value. -/
def diskCharacteristicFun (j : J) (x : E) : DiskAttachment r :=
  if hx : ‖x‖ ≤ 1 then cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩
  else old r (boundaryFamilyInclusion J E) x₀

theorem diskCharacteristicFun_closed j x hx :
    diskCharacteristicFun r x₀ j x =
      cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx⟩⟩ := by
  simp [diskCharacteristicFun, dif_pos hx]

def interiorDiskPoint (j : J) (x : {x : E // ‖x‖ < 1}) :
    {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
  ⟨⟨j, ⟨x.val, x.property.le⟩⟩, fun h =>
    (ne_of_lt x.property) ((boundaryFamilyInclusion_range J E _).mp h)⟩

theorem interiorDiskPoint_isEmbedding (j : J) : IsEmbedding (interiorDiskPoint (E := E) j) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact IsEmbedding.sigmaMk.comp (IsEmbedding.inclusion
    (fun (x : E) (h : ‖x‖ < 1) => le_of_lt h))

theorem interiorDiskPoint_isOpenEmbedding (j : J) :
    IsOpenEmbedding (interiorDiskPoint (E := E) j) := by
  apply IsOpenEmbedding.of_comp (interiorDiskPoint (E := E) j)
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.sigmaMk.comp (IsOpenEmbedding.inclusion
    (fun (x : E) (h : ‖x‖ < 1) => le_of_lt h)
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))

theorem diskCharacteristicFun_interior j (x : {x : E // ‖x‖ < 1}) :
    diskCharacteristicFun r x₀ j x.val =
      fresh r (boundaryFamilyInclusion J E) (interiorDiskPoint j x) := by
  rw [diskCharacteristicFun_closed r x₀ j x.val x.property.le]
  exact cell_of_not_mem r _ _ (interiorDiskPoint j x).property

theorem diskCharacteristicFun_restrict_isEmbedding j :
    IsEmbedding (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) := by
  have he : (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) =
      fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j := by
    funext x
    exact diskCharacteristicFun_interior r x₀ j x
  rw [he]
  exact (fresh_isOpenEmbedding r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isEmbedding.comp
      (interiorDiskPoint_isEmbedding j)

theorem diskCharacteristicFun_injOn j :
    Set.InjOn (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1} := by
  intro x hx y hy hxy
  exact congrArg Subtype.val
    ((diskCharacteristicFun_restrict_isEmbedding r x₀ j).injective
      (show diskCharacteristicFun r x₀ j (⟨x, hx⟩ : {x : E // ‖x‖ < 1}).val =
        diskCharacteristicFun r x₀ j (⟨y, hy⟩ : {x : E // ‖x‖ < 1}).val from hxy))

/-- The partial equivalence required by the classical CW definition. -/
def diskCharacteristic (j : J) : PartialEquiv E (DiskAttachment r) :=
  (diskCharacteristicFun_injOn r x₀ j).toPartialEquiv
    (diskCharacteristicFun r x₀ j) {x : E | ‖x‖ < 1}


theorem diskCharacteristic_continuousOn j :
    ContinuousOn (diskCharacteristic r x₀ j) (Metric.closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun x : Metric.closedBall (0 : E) 1 => diskCharacteristic r x₀ j x.val)
  have he : (fun x : Metric.closedBall (0 : E) 1 => diskCharacteristic r x₀ j x.val) =
      fun x : Metric.closedBall (0 : E) 1 =>
        cell r (boundaryFamilyInclusion J E)
          ⟨j, ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩⟩ := by
    funext x
    exact diskCharacteristicFun_closed r x₀ j x.val
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)
  rw [he]
  exact (cell_continuous r (boundaryFamilyInclusion J E)).comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

theorem diskCharacteristic_continuousOn_symm j :
    ContinuousOn (diskCharacteristic r x₀ j).symm (diskCharacteristic r x₀ j).target := by
  have ht : (diskCharacteristic r x₀ j).target =
      (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) '' Set.univ := by
    ext y
    constructor
    · aesop
    · rintro ⟨x, _, hxy⟩
      exact ⟨x.val, x.property, hxy⟩
  rw [ht]
  apply (diskCharacteristicFun_restrict_isEmbedding r x₀ j).isInducing.continuousOn_image_iff.mpr
  have he : (diskCharacteristic r x₀ j).symm ∘
      (fun x : {x : E // ‖x‖ < 1} => diskCharacteristicFun r x₀ j x.val) =
      (Subtype.val : {x : E // ‖x‖ < 1} → E) := by
    funext x
    exact (diskCharacteristic r x₀ j).left_inv x.property
  rw [he]
  exact continuous_subtype_val.continuousOn

theorem diskCharacteristic_boundary j x hx :
    diskCharacteristic r x₀ j x =
      old r (boundaryFamilyInclusion J E) (r ⟨j, ⟨x, hx⟩⟩) := by
  rw [show diskCharacteristic r x₀ j x =
      cell r (boundaryFamilyInclusion J E) ⟨j, ⟨x, hx.le⟩⟩ from
        diskCharacteristicFun_closed r x₀ j x hx.le]
  exact cell_boundary r (boundaryFamilyInclusion J E)
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective ⟨j, ⟨x, hx⟩⟩

theorem diskCharacteristic_openCell j :
    diskCharacteristic r x₀ j '' Metric.ball 0 1 =
      Set.range (fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ < 1 := by simp_all
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_interior r x₀ j ⟨x, hx'⟩).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_interior r x₀ j x⟩
    simpa using x.property

theorem diskCharacteristic_closedCell j :
    diskCharacteristic r x₀ j '' Metric.closedBall 0 1 =
      Set.range (fun x => cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simp_all
    exact ⟨⟨x, hx'⟩, (diskCharacteristicFun_closed r x₀ j x hx').symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x.val, ?_, diskCharacteristicFun_closed r x₀ j x.val x.property⟩
    simpa using x.property

theorem diskCharacteristic_disjoint_old j :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (Set.range (old r (boundaryFamilyInclusion J E))) := by grind [diskCharacteristic_openCell, old_fresh_disjoint]

theorem diskCharacteristic_disjoint {j k} (hjk : j ≠ k) :
    Disjoint (diskCharacteristic r x₀ j '' Metric.ball 0 1)
      (diskCharacteristic r x₀ k '' Metric.ball 0 1) := by
  rw [diskCharacteristic_openCell, diskCharacteristic_openCell]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hd := Sum.inr_injective hy
  exact hjk (congrArg (fun d => d.val.1) hd).symm

/-- The weak topology is exactly the topology of the old part and the
individual attached closed disks, including infinitely many disks. -/
theorem diskAttachment_isClosed S
    (hOld : IsClosed ((old r (boundaryFamilyInclusion J E)) ⁻¹' S))
    (hDisk : ∀ j, IsClosed ((fun x =>
      cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) ⁻¹' S)) : IsClosed S := by
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  refine ⟨hOld, ?_⟩
  exact isClosed_sigma_iff.mpr hDisk

end FiniteChains.RelativeAttachment
end

section
/-! The original cells identify consecutive classical CW skeleta with an
actual disk attachment. Cell families may be infinite, and the statement
also includes dimension zero. The topology is proved from the CW weak
topology and compactness of each individual characteristic disk. -/

open Set Topology


namespace FiniteChains.ClassicalSkeletonAttachment
open RelativeAttachment

variable {X : Type} [TopologicalSpace X] [T2Space X]
  (C : Set X) [CWComplex C]

abbrev SkeletonCarrier (n : ℕ) :=
  {x : X // x ∈ CWComplex.skeletonLT C (n : ℕ∞)}

/-- The literal inclusion of consecutive original skeleta. -/
def skeletonInclusion n : C(SkeletonCarrier C n, SkeletonCarrier C (n + 1)) where
  toFun x := ⟨x.val, CWComplex.skeletonLT_mono (C := C)
    (by exact_mod_cast Nat.le_succ n) x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The original characteristic map restricted to its genuine closed disk. -/
def characteristicDisk n (j : RelCWComplex.cell C n) :
    C(ClosedUnitBall (Fin n → ℝ), X) where
  toFun x := RelCWComplex.map n j x.val
  continuous_toFun := (RelCWComplex.continuousOn n j).comp_continuous
    continuous_subtype_val (fun x => by
      simpa using x.property)

def characteristicDiskFamily n :
    C(DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ), X) where
  toFun d := characteristicDisk C n d.1 d.2
  continuous_toFun := continuous_sigma (fun j => (characteristicDisk C n j).continuous)

/-- The attaching map is exactly the restriction of the original CW maps. -/
def skeletonAttachingMap n :
    C(BoundaryFamily (RelCWComplex.cell C n) (Fin n → ℝ), SkeletonCarrier C n) where
  toFun a := ⟨RelCWComplex.map n a.1 a.2.val,
    CWComplex.cellFrontier_subset_skeletonLT n a.1
      ⟨a.2.val, by simpa using a.2.property, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (characteristicDiskFamily C n).continuous.comp
      (boundaryFamilyInclusion_isClosedEmbedding (RelCWComplex.cell C n) (Fin n → ℝ)).continuous

/-- Evaluation of the literal attachment into the original ambient CW space. -/
def skeletonAttachmentOrigin n : C(DiskAttachment (skeletonAttachingMap C n), X) :=
  desc (skeletonAttachingMap C n)
    (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))
    ⟨Subtype.val, continuous_subtype_val⟩ (characteristicDiskFamily C n) (fun _ => rfl)


@[simp] theorem skeletonAttachmentOrigin_cell n
    j x :
    skeletonAttachmentOrigin C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) =
      RelCWComplex.map n j x.val := desc_cell ..

theorem disk_interior_norm n
    (d : DiskFamily (RelCWComplex.cell C n) (Fin n → ℝ))
    (hd : d ∉ range (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) :
    ‖d.2.val‖ < 1 :=
  lt_of_le_of_ne d.2.property (fun h => hd
    ((boundaryFamilyInclusion_range (RelCWComplex.cell C n) (Fin n → ℝ) d).mpr h))

theorem characteristic_mem_open (n : ℕ) (j : RelCWComplex.cell C n)
    (x : Fin n → ℝ) (hx : ‖x‖ < 1) :
    RelCWComplex.map n j x ∈ CWComplex.openCell n j :=
  ⟨x, by simpa using hx, rfl⟩

/-- No new interior point is identified with an old point, or with a
different original open cell. -/
theorem skeletonAttachmentOrigin_injective n :
    Function.Injective (skeletonAttachmentOrigin C n) := by
  rintro (x | ⟨⟨j, x⟩, hx⟩) (y | ⟨⟨k, y⟩, hy⟩) h
  · aesop
  · change x.val = RelCWComplex.map n k y.val at h
    have hyopen := characteristic_mem_open C n k y.val
      (disk_interior_norm C n ⟨k, y⟩ hy)
    have hopen : x.val ∈ CWComplex.openCell n k := by rw [h]; exact hyopen
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell (C := C) (j := k)
        (show (n : ℕ∞) ≤ n from le_rfl)) x.property hopen)
  · change RelCWComplex.map n j x.val = y.val at h
    have hxopen := characteristic_mem_open C n j x.val
      (disk_interior_norm C n ⟨j, x⟩ hx)
    have hopen : y.val ∈ CWComplex.openCell n j := by rw [← h]; exact hxopen
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell (C := C) (j := j)
        (show (n : ℕ∞) ≤ n from le_rfl)) y.property hopen)
  · change RelCWComplex.map n j x.val = RelCWComplex.map n k y.val at h
    have hxlt := disk_interior_norm C n ⟨j, x⟩ hx
    have hylt := disk_interior_norm C n ⟨k, y⟩ hy
    have hxopen := characteristic_mem_open C n j x.val hxlt
    have hyopen : RelCWComplex.map n j x.val ∈ CWComplex.openCell n k := by simp_all [characteristic_mem_open]
    have hlabels :=
      RelCWComplex.eq_of_not_disjoint_openCell (fun hd => Set.disjoint_left.mp hd hxopen hyopen)
    have hjk := eq_of_heq (Sigma.mk.inj_iff.mp hlabels).2
    subst k
    have hxy := (RelCWComplex.map n j).injOn
      (by rw [RelCWComplex.source_eq]; simpa using hxlt)
      (by rw [RelCWComplex.source_eq]; simpa using hylt) h
    apply congrArg Sum.inr
    apply Subtype.ext
    exact congrArg (Sigma.mk j) (Subtype.ext hxy)

theorem skeletonAttachmentOrigin_mem (n : ℕ)
    (z : DiskAttachment (skeletonAttachingMap C n)) :
    skeletonAttachmentOrigin C n z ∈ CWComplex.skeletonLT C (n + 1) := by
  obtain ⟨w, rfl⟩ := quotientMap_surjective (skeletonAttachingMap C n)
    (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) z
  cases w with
  | inl x =>
    exact CWComplex.skeletonLT_mono (C := C)
      (show (n : ℕ∞) ≤ n + 1 from le_self_add) x.property
  | inr d =>
    rw [show quotientMap (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) (Sum.inr d) =
      cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) d from rfl]
    rcases d with ⟨j, x⟩
    rw [skeletonAttachmentOrigin_cell]
    exact CWComplex.closedCell_subset_skeletonLT n j
      ⟨x.val, by simpa using x.property, rfl⟩

/-- The evaluation with codomain the next skeleton. -/
def skeletonAttachmentMap n :
    C(DiskAttachment (skeletonAttachingMap C n), SkeletonCarrier C (n + 1)) := by
  have hm : ∀ z, skeletonAttachmentOrigin C n z ∈
      CWComplex.skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
    intro z
    simpa using skeletonAttachmentOrigin_mem C n z
  exact ⟨fun z => ⟨skeletonAttachmentOrigin C n z, hm z⟩,
    (skeletonAttachmentOrigin C n).continuous.subtype_mk hm⟩

theorem skeletonAttachmentMap_surjective n :
    Function.Surjective (skeletonAttachmentMap C n) := by
  intro x
  have hx : x.val ∈ (CWComplex.skeletonLT C n : Set X) ∪
      ⋃ j : RelCWComplex.cell C n, CWComplex.closedCell n j := by
    rw [CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
    simp
  rcases hx with hx | hx
  · refine ⟨old (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨x.val, hx⟩, ?_⟩
    exact Subtype.ext rfl
  · obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hyx⟩ := hx
    let d : ClosedUnitBall (Fin n → ℝ) :=
      ⟨y, by simpa using hy⟩
    refine ⟨cell (skeletonAttachingMap C n)
      (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, d⟩, ?_⟩
    ext
    exact (skeletonAttachmentOrigin_cell C n j d).trans hyx

theorem origin_image_inter_lower_cell (n m : ℕ) (hmn : m < n)
    (j : RelCWComplex.cell C m) (A : Set (DiskAttachment (skeletonAttachingMap C n))) :
    skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell m j =
      (Subtype.val '' ((old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ))) ⁻¹' A)) ∩
        CWComplex.closedCell m j := by
  have hcell : CWComplex.closedCell m j ⊆ CWComplex.skeletonLT C (n : ℕ∞) :=
    (CWComplex.closedCell_subset_skeletonLT m j).trans
      (CWComplex.skeletonLT_mono (C := C) (by exact_mod_cast Nat.succ_le_of_lt hmn))
  ext x
  constructor
  · rintro ⟨⟨z, hz, hzx⟩, hx⟩
    let b : SkeletonCarrier C n := ⟨x, hcell hx⟩
    have hzb : z = old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) b :=
      skeletonAttachmentOrigin_injective C n hzx
    refine ⟨⟨b, ?_, rfl⟩, hx⟩
    change old _ _ b ∈ A
    rw [← hzb]
    exact hz
  · aesop

theorem origin_image_inter_top_cell n j
    A :
    skeletonAttachmentOrigin C n '' A ∩ CWComplex.closedCell n j =
      characteristicDisk C n j '' ((fun x =>
        cell (skeletonAttachingMap C n)
          (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, hzx⟩, ⟨y, hy, hyx⟩⟩
    let d : ClosedUnitBall (Fin n → ℝ) :=
      ⟨y, by simpa using hy⟩
    have hdz :=
      skeletonAttachmentOrigin_injective C n
        ((skeletonAttachmentOrigin_cell C n j d).trans (hyx.trans hzx.symm))
    refine ⟨d, ?_, hyx⟩
    change cell _ _ ⟨j, d⟩ ∈ A
    rw [hdz]
    exact hz
  · rintro ⟨d, hd, hdx⟩
    exact ⟨⟨cell _ _ ⟨j, d⟩, hd, (skeletonAttachmentOrigin_cell C n j d).trans hdx⟩,
      ⟨d.val, by simpa using d.property, hdx⟩⟩

/-- Weak topology is checked cell by cell; no compactness of the family
or finiteness of either skeleton is used. -/
theorem skeletonAttachmentOrigin_isClosedMap n :
    IsClosedMap (skeletonAttachmentOrigin C n) := by
  intro A hA
  have hupper : skeletonAttachmentOrigin C n '' A ⊆ CWComplex.skeletonLT C (n + 1) := by
    rintro _ ⟨z, _, rfl⟩
    exact skeletonAttachmentOrigin_mem C n z
  apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hupper.trans (CWComplex.skeletonLT C (n + 1)).subset_complex)
  intro m _hm j
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · right
    rw [origin_image_inter_lower_cell C n m hmn j A]
    apply IsClosed.inter _ CWComplex.isClosed_closedCell
    exact (CWComplex.skeletonLT C (n : ℕ∞)).closed.isClosedMap_subtype_val _
      (hA.preimage (old_continuous _ _))
  · right
    subst m
    rw [origin_image_inter_top_cell C n j A]
    letI : CompactSpace (ClosedUnitBall (Fin n → ℝ)) :=
      isCompact_iff_compactSpace.mp (by
        convert isCompact_closedBall (0 : Fin n → ℝ) 1 using 1
        ext x
        simp
        rfl)
    have hc : IsClosed ((fun x =>
        cell (skeletonAttachingMap C n)
          (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' A) :=
      hA.preimage ((cell_continuous _ _).comp continuous_sigmaMk)
    exact (hc.isCompact.image (characteristicDisk C n j).continuous).isClosed
  · left
    exact (CWComplex.disjoint_skeletonLT_openCell (C := C) (j := j)
      (show (n : ℕ∞) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt hnm)).mono_left hupper

theorem skeletonAttachmentMap_isClosedMap n :
    IsClosedMap (skeletonAttachmentMap C n) := by
  intro A hA
  have he : skeletonAttachmentMap C n '' A =
      Subtype.val ⁻¹' (skeletonAttachmentOrigin C n '' A) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · aesop
  rw [he]
  exact (skeletonAttachmentOrigin_isClosedMap C n A hA).preimage continuous_subtype_val

/-- The actual attachment is homeomorphic to the next original skeleton. -/
def skeletonAttachmentHomeomorph n :
    DiskAttachment (skeletonAttachingMap C n) ≃ₜ SkeletonCarrier C (n + 1) :=
  (Equiv.ofBijective (skeletonAttachmentMap C n)
    ⟨fun _ _ h => skeletonAttachmentOrigin_injective C n (congrArg Subtype.val h),
      skeletonAttachmentMap_surjective C n⟩).toHomeomorphOfContinuousClosed
    (skeletonAttachmentMap C n).continuous (skeletonAttachmentMap_isClosedMap C n)

/-- The same identification in the skeleton-to-attachment direction. -/
def skeletonAsDiskAttachment n :
    SkeletonCarrier C (n + 1) ≃ₜ DiskAttachment (skeletonAttachingMap C n) :=
  (skeletonAttachmentHomeomorph C n).symm

@[simp] theorem skeletonAttachmentHomeomorph_old_eq n x :
    skeletonAttachmentHomeomorph C n
      (old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x) =
      skeletonInclusion C n x := rfl

@[simp] theorem skeletonAsDiskAttachment_inclusion n x :
    skeletonAsDiskAttachment C n (skeletonInclusion C n x) =
      old (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) x := by
  rw [← skeletonAttachmentHomeomorph_old_eq C n x]
  exact (skeletonAttachmentHomeomorph C n).symm_apply_apply _


@[simp] theorem skeletonAttachmentHomeomorph_cell n
    j x :
    (skeletonAttachmentHomeomorph C n
      (cell (skeletonAttachingMap C n)
        (boundaryFamilyInclusion (RelCWComplex.cell C n) (Fin n → ℝ)) ⟨j, x⟩)).val =
      RelCWComplex.map n j x.val := skeletonAttachmentOrigin_cell C n j x

end FiniteChains.ClassicalSkeletonAttachment
end

section
/-! Explicit Hausdorff separation for arbitrary families of attached normed
disks. Old open sets extend through radial annuli; there is no local finiteness
assumption on the cell family. Pending Lean verification. -/


namespace FiniteChains.RelativeAttachment

variable {J E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

def annulusBoundary (c : ℝ) (hc : 0 ≤ c)
    (x : {x : ClosedUnitBall E // c < ‖x.val‖}) : UnitBoundary E :=
  ⟨‖x.val.val‖⁻¹ • x.val.val, by
    have hx : ‖x.val.val‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt hc x.property)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]⟩

theorem annulusBoundary_continuous c hc :
    Continuous (annulusBoundary (E := E) c hc) := by
  apply Continuous.subtype_mk
  apply Continuous.smul
  · exact (continuous_norm.comp
      (continuous_subtype_val.comp continuous_subtype_val)).inv₀
        (fun x => ne_of_gt (lt_of_le_of_lt hc x.property))
  · exact continuous_subtype_val.comp continuous_subtype_val

/-- An open set of the old space together with its radial collar of width
`1-c` in every attached disk. -/
def oldCollar (r : BoundaryFamily J E → X) (c : ℝ) (hc : 0 ≤ c) (U : Set X) :
    Set (DiskAttachment r) :=
  fun z => match z with
    | Sum.inl x => x ∈ U
    | Sum.inr d => ∃ h : c < ‖d.val.2.val‖,
        r ⟨d.val.1, annulusBoundary c hc ⟨d.val.2, h⟩⟩ ∈ U

@[simp] theorem old_mem_oldCollar (r : BoundaryFamily J E → X)
    c (hc : 0 ≤ c) U x :
    old r (boundaryFamilyInclusion J E) x ∈ oldCollar r c hc U ↔ x ∈ U := Iff.rfl

theorem cell_mem_oldCollar (r : BoundaryFamily J E → X)
    c (hc : 0 ≤ c) (hcone : c < 1) U
    j x :
    cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ ∈ oldCollar r c hc U ↔
      ∃ h : c < ‖x.val‖, r ⟨j, annulusBoundary c hc ⟨x, h⟩⟩ ∈ U := by
  by_cases hx : ‖x.val‖ = 1
  · let a : UnitBoundary E := ⟨x.val, hx⟩
    have hx' : c < ‖x.val‖ := by simpa only [hx] using hcone
    have hb : cell r (boundaryFamilyInclusion J E) ⟨j, x⟩ =
        old r (boundaryFamilyInclusion J E) (r ⟨j, a⟩) :=
      cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective ⟨j, a⟩
    rw [hb, old_mem_oldCollar]
    have he (h : c < ‖x.val‖) : annulusBoundary c hc ⟨x, h⟩ = a := by grind [annulusBoundary, inv_one, one_smul]
    constructor
    · simp_all
    · simp_all
  · have hx' : (⟨j, x⟩ : DiskFamily J E) ∉ Set.range (boundaryFamilyInclusion J E) :=
      fun h => hx ((boundaryFamilyInclusion_range J E _).mp h)
    rw [cell_of_not_mem r _ _ hx']
    rfl

theorem oldCollar_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r)
    c (hc : 0 ≤ c) (hcone : c < 1) U (hU : IsOpen U) :
    IsOpen (oldCollar r c hc U) := by
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  refine ⟨hU, ?_⟩
  apply isOpen_sigma_iff.mpr
  intro j
  let A : Set (ClosedUnitBall E) := {x | c < ‖x.val‖}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have he : (fun x => cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) ⁻¹'
      oldCollar r c hc U =
      Subtype.val '' ((fun x => r ⟨j, annulusBoundary c hc x⟩) ⁻¹' U) := by
    ext x
    rw [Set.mem_preimage, cell_mem_oldCollar r c hc hcone U j x]
    constructor
    · aesop
    · aesop
  erw [he]
  apply hA.isOpenEmbedding_subtypeVal.isOpenMap
  exact hU.preimage (hr.comp (continuous_sigmaMk.comp (annulusBoundary_continuous c hc)))

theorem oldCollar_disjoint (r : BoundaryFamily J E → X) c (hc : 0 ≤ c)
    {U V} (hUV : Disjoint U V) :
    Disjoint (oldCollar r c hc U) (oldCollar r c hc V) := by
  apply Set.disjoint_left.mpr
  rintro (x | d) hx hy
  · exact Set.disjoint_left.mp hUV hx hy
  · obtain ⟨h, hh⟩ := hx
    obtain ⟨h', hh'⟩ := hy
    exact Set.disjoint_left.mp hUV hh hh'

theorem separate_old_fresh (r : BoundaryFamily J E → X) (hr : Continuous r)
    x d :
    ∃ U V : Set (DiskAttachment r), IsOpen U ∧ IsOpen V ∧
      old r (boundaryFamilyInclusion J E) x ∈ U ∧
      fresh r (boundaryFamilyInclusion J E) d ∈ V ∧ Disjoint U V := by
  have hdlt :=
    lt_of_le_of_ne d.val.2.property
      (fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h))
  let c : ℝ := (‖d.val.2.val‖ + 1) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcone : c < 1 := by dsimp [c]; linarith
  have hdc : ‖d.val.2.val‖ < c := by dsimp [c]; linarith
  let V : Set {d : DiskFamily J E // d ∉ Set.range (boundaryFamilyInclusion J E)} :=
    {d | ‖d.val.2.val‖ < c}
  have hV : IsOpen V := by
    have hn : Continuous (fun d : DiskFamily J E => ‖d.2.val‖) := by
      apply continuous_sigma
      intro j
      exact continuous_norm.comp continuous_subtype_val
    exact isOpen_lt (hn.comp continuous_subtype_val) continuous_const
  refine ⟨oldCollar r c hc Set.univ,
    fresh r (boundaryFamilyInclusion J E) '' V,
    oldCollar_isOpen r hr c hc hcone Set.univ isOpen_univ,
    (fresh_isOpenEmbedding r _
      (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).isOpenMap _ hV,
    trivial, ⟨d, hdc, rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro _ hU ⟨d', hd', rfl⟩
  obtain ⟨h, _⟩ := hU
  grind

/-- Adjoining any family of genuine normed disks to a Hausdorff space along
continuous boundary maps preserves Hausdorffness. -/
theorem diskAttachment_t2Space [T2Space X]
    (r : BoundaryFamily J E → X) (hr : Continuous r) : T2Space (DiskAttachment r) where
  t2 := by
    rintro (x | d) (y | e) hne
    · have hxy := fun h => hne (congrArg Sum.inl h)
      obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
      exact ⟨oldCollar r 0 le_rfl U, oldCollar r 0 le_rfl V,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU,
        oldCollar_isOpen r hr 0 le_rfl zero_lt_one V hV,
        hx, hy, oldCollar_disjoint r 0 le_rfl hUV⟩
    · exact separate_old_fresh r hr x e
    · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := separate_old_fresh r hr y d
      exact ⟨V, U, hV, hU, hy, hx, hUV.symm⟩
    · have hde := fun h => hne (congrArg Sum.inr h)
      obtain ⟨U, V, hU, hV, hd, he, hUV⟩ := t2_separation hde
      have hf := fresh_isOpenEmbedding r (boundaryFamilyInclusion J E)
        (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range
      refine ⟨fresh r _ '' U, fresh r _ '' V, hf.isOpenMap _ hU, hf.isOpenMap _ hV,
        ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩, ?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨d', hd', rfl⟩ ⟨e', he', heq⟩
      have heq' := hf.injective heq
      subst e'
      exact Set.disjoint_left.mp hUV hd' he'

end FiniteChains.RelativeAttachment
end

section
/-! The classical CW structure on an actual disk attachment. The original
cells are retained with their original dimensions and images; all added cells
have the specified dimension. Boundary support is the usual finite lower-cell
condition on the attaching maps, rather than a pre-existing CW structure on the
result. Pending Lean verification. -/

open Set Topology Metric


namespace FiniteChains.RelativeAttachment

variable {X J : Type} [TopologicalSpace X] [Nonempty X]
  [CWComplex (Set.univ : Set X)]
variable (n : ℕ) (r : BoundaryFamily J (Fin n → ℝ) → X) (hr : Continuous r) (x₀ : X)

/-- The precise cellular condition on the attaching maps. -/
def FiniteLowerBoundary : Prop := ∀ j,
  ∃ I : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m),
    ∀ a,
      r ⟨j, a⟩ ∈ ⋃ (m < n) (k ∈ I m), RelCWComplex.closedCell m k

abbrev AttachmentCell (m : ℕ) :=
  RelCWComplex.cell (Set.univ : Set X) m ⊕ {_j : J // m = n}

def attachmentCharacteristic (m : ℕ) : AttachmentCell (X := X) (J := J) n m →
    PartialEquiv (Fin m → ℝ) (DiskAttachment r)
  | Sum.inl j => ClosedEmbeddingCW.imageCharacteristic
      (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
      (old_isClosedEmbedding r _ hr (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))) m j
  | Sum.inr ⟨j, h⟩ => by
      subst m
      exact diskCharacteristic r x₀ j


@[simp] theorem attachmentCharacteristic_new j :
    attachmentCharacteristic n r hr x₀ n (Sum.inr ⟨j, rfl⟩) =
      diskCharacteristic r x₀ j := rfl

theorem attachmentCharacteristic_old_image m
    j S :
    attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' S =
      old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' (RelCWComplex.map m j '' S) :=
  ClosedEmbeddingCW.imageCharacteristic_image _ _ m j S

theorem attachmentCharacteristic_source m
    (j : AttachmentCell (X := X) (J := J) n m) :
    (attachmentCharacteristic n r hr x₀ m j).source = ball 0 1 := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_source _ _ m j
  · aesop

theorem attachmentCharacteristic_continuousOn m
    (j : AttachmentCell (X := X) (J := J) n m) :
    ContinuousOn (attachmentCharacteristic n r hr x₀ m j) (closedBall 0 1) := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn _ _ m j
  · subst m
    exact diskCharacteristic_continuousOn r x₀ j

theorem attachmentCharacteristic_continuousOn_symm m
    (j : AttachmentCell (X := X) (J := J) n m) :
    ContinuousOn (attachmentCharacteristic n r hr x₀ m j).symm
      (attachmentCharacteristic n r hr x₀ m j).target := by
  rcases j with j | ⟨j, h⟩
  · exact ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm _ _ m j
  · subst m
    exact diskCharacteristic_continuousOn_symm r x₀ j

theorem attachmentCharacteristic_pairwiseDisjoint :
    (Set.univ : Set (Σ m, AttachmentCell (X := X) (J := J) n m)).PairwiseDisjoint
      (fun mj => attachmentCharacteristic n r hr x₀ mj.1 mj.2 '' ball 0 1) := by
  rintro ⟨m, i⟩ _ ⟨k, j⟩ _ hne
  change Disjoint (attachmentCharacteristic n r hr x₀ m i '' ball 0 1)
    (attachmentCharacteristic n r hr x₀ k j '' ball 0 1)
  rcases i with i | ⟨i, hi⟩ <;> rcases j with j | ⟨j, hj⟩
  · rw [attachmentCharacteristic_old_image, attachmentCharacteristic_old_image]
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have he' := old_injective r (boundaryFamilyInclusion J (Fin n → ℝ)) he
    subst b
    apply Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X)) ?_) ha hb
    intro h
    apply hne
    exact congrArg (fun z =>
      (⟨z.1, Sum.inl z.2⟩ : Σ m, AttachmentCell (X := X) (J := J) n m)) h
  · subst k
    rw [attachmentCharacteristic_new, attachmentCharacteristic_old_image]
    apply (diskCharacteristic_disjoint_old r x₀ j).symm.mono_left
    exact Set.image_subset_range _ _
  · subst m
    rw [attachmentCharacteristic_new, attachmentCharacteristic_old_image]
    apply (diskCharacteristic_disjoint_old r x₀ i).mono_right
    exact Set.image_subset_range _ _
  · subst m
    subst k
    rw [attachmentCharacteristic_new, attachmentCharacteristic_new]
    apply diskCharacteristic_disjoint r x₀
    intro h
    subst j
    exact hne rfl

theorem attachmentCharacteristic_mapsTo (hb : FiniteLowerBoundary n r)
    m (j : AttachmentCell (X := X) (J := J) n m) :
    ∃ I : ∀ k, Finset (AttachmentCell (X := X) (J := J) n k),
      MapsTo (attachmentCharacteristic n r hr x₀ m j) (sphere 0 1)
        (⋃ (k < m) (i ∈ I k), attachmentCharacteristic n r hr x₀ k i '' closedBall 0 1) := by
  rcases j with j | ⟨j, hm⟩
  · obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' (C := (Set.univ : Set X)) m j
    refine ⟨fun k => (I k).image Sum.inl, ?_⟩
    intro x hx
    obtain ⟨k, hk, i, hi, hx'⟩ := by
      simpa only [Set.mem_iUnion] using hI hx
    simp only [Set.mem_iUnion]
    refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [attachmentCharacteristic_old_image]
    exact ⟨RelCWComplex.map m j x, hx', rfl⟩
  · subst m
    obtain ⟨I, hI⟩ := hb j
    refine ⟨fun k => (I k).image Sum.inl, ?_⟩
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa using hx
    rw [attachmentCharacteristic_new, diskCharacteristic_boundary r x₀ j x hx']
    obtain ⟨k, hk, i, hi, ha⟩ := by
      simpa only [Set.mem_iUnion] using hI ⟨x, hx'⟩
    simp only [Set.mem_iUnion]
    refine ⟨k, hk, Sum.inl i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [attachmentCharacteristic_old_image]
    exact ⟨r ⟨j, ⟨x, hx'⟩⟩, ha, rfl⟩

variable [T2Space X]

/-- The inherited old cells and the genuinely attached disks form a
classical CW complex on the entire attachment space. -/
def attachmentCW (hb : FiniteLowerBoundary n r) : CWComplex (Set.univ : Set (DiskAttachment r)) where
  cell := AttachmentCell (X := X) (J := J) n
  map := attachmentCharacteristic n r hr x₀
  source_eq := attachmentCharacteristic_source n r hr x₀
  continuousOn := attachmentCharacteristic_continuousOn n r hr x₀
  continuousOn_symm := attachmentCharacteristic_continuousOn_symm n r hr x₀
  pairwiseDisjoint' := attachmentCharacteristic_pairwiseDisjoint n r hr x₀
  mapsTo' := attachmentCharacteristic_mapsTo n r hr x₀ hb
  closed' := by
    intro S _ hS
    apply diskAttachment_isClosed r S
    · apply (CWComplex.closed (Set.univ : Set X) _ (Set.subset_univ _)).mpr
      intro m j
      have hs := (hS m (Sum.inl j)).preimage (old_continuous r (boundaryFamilyInclusion J (Fin n → ℝ)))
      rw [attachmentCharacteristic_old_image] at hs
      simpa only [Set.preimage_inter, Set.preimage_image_eq _ (old_injective r _), RelCWComplex.closedCell] using hs
    · intro j
      have hs := (hS n (Sum.inr ⟨j, rfl⟩)).preimage
        (f := fun x =>
          cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩)
        ((cell_continuous r (boundaryFamilyInclusion J (Fin n → ℝ))).comp continuous_sigmaMk)
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell] at hs
      have he : (fun x =>
          cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩) ⁻¹'
          (S ∩ Set.range (fun x =>
            cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩)) =
          (fun x =>
            cell r (boundaryFamilyInclusion J (Fin n → ℝ)) ⟨j, x⟩) ⁻¹' S := by
        ext x
        exact and_iff_left ⟨x, rfl⟩
      rwa [he] at hs
  union' := by
    apply Set.eq_univ_of_forall
    rintro (x | d)
    · have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell (Set.univ : Set X) m,
          RelCWComplex.closedCell m j := by rw [CWComplex.union]; trivial
      obtain ⟨m, j, hx⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨Sum.inl j, ?_⟩⟩
      rw [attachmentCharacteristic_old_image]
      exact ⟨x, hx, rfl⟩
    · apply Set.mem_iUnion.mpr
      refine ⟨n, Set.mem_iUnion.mpr ⟨Sum.inr ⟨d.val.1, rfl⟩, ?_⟩⟩
      rw [attachmentCharacteristic_new, diskCharacteristic_closedCell]
      exact ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩

variable (hb : FiniteLowerBoundary n r)

/-- The original space is a literal closed subcomplex, with precisely the
original cell summand in every dimension. -/
def attachmentOldSubcomplex :
    letI := attachmentCW n r hr x₀ hb
    CWComplex.Subcomplex (Set.univ : Set (DiskAttachment r)) := by
  letI := attachmentCW n r hr x₀ hb
  refine {
    carrier := Set.range (old r (boundaryFamilyInclusion J (Fin n → ℝ)))
    I := fun m => Set.range Sum.inl
    closed' := (old_isClosedEmbedding r _ hr
      (boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))).isClosed_range
    union' := ?_ }
  rw [Set.empty_union]
  ext z
  constructor
  · intro hz
    obtain ⟨m, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j', hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := j'.property
    have hj' : (j'.1 : AttachmentCell (X := X) (J := J) n m) = Sum.inl j := hj.symm
    rw [hj'] at hz
    change z ∈ attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' ball 0 1 at hz
    rw [attachmentCharacteristic_old_image] at hz
    obtain ⟨y, _, rfl⟩ := hz
    exact ⟨y, rfl⟩
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell (Set.univ : Set X) m,
        RelCWComplex.openCell m j := by rw [CWComplex.iUnion_openCell_eq_complex]; trivial
    obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨⟨Sum.inl j, ⟨j, rfl⟩⟩, ?_⟩⟩
    change old r _ x ∈ attachmentCharacteristic n r hr x₀ m (Sum.inl j) '' ball 0 1
    rw [attachmentCharacteristic_old_image]
    exact ⟨x, hx, rfl⟩

def attachmentOldCellEquiv m :
    RelCWComplex.cell (Set.univ : Set X) m ≃
      {j : AttachmentCell (X := X) (J := J) n m // j ∈ Set.range Sum.inl} where
  toFun j := ⟨Sum.inl j, ⟨j, rfl⟩⟩
  invFun := by
    rintro ⟨j, hj⟩
    rcases j with j | j
    · exact j
    · exfalso
      obtain ⟨k, hk⟩ := hj
      cases hk
  left_inv _ := rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    obtain ⟨j, rfl⟩ := hj
    rfl

theorem attachment_old_openCell m (j : RelCWComplex.cell (Set.univ : Set X) m) :
    letI := attachmentCW n r hr x₀ hb
    old r (boundaryFamilyInclusion J (Fin n → ℝ)) '' CWComplex.openCell m j =
      CWComplex.openCell (C := (Set.univ : Set (DiskAttachment r))) m
        (attachmentOldCellEquiv (X := X) (J := J) n m j).val :=
  (attachmentCharacteristic_old_image n r hr x₀ m j (ball 0 1)).symm

end FiniteChains.RelativeAttachment
end

section
/-! Disk attachments as the actual two-complexes of the challenge. The
old space is a closed subcomplex retaining precisely its original cells.
Finiteness is asserted only when both the old cells and new labels are finite. -/

open scoped Topology
open Topology Metric


namespace FiniteChains.RelativeAttachment

theorem closedUnitBall_connectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ConnectedSpace (ClosedUnitBall E) := by
  apply isConnected_iff_connectedSpace.mp
  convert isConnected_closedBall (E := E) (x := (0 : E)) (r := (1 : ℝ)) zero_le_one using 1
  ext x
  simp
  rfl

/-- Every new disk meets the old connected space along its nonempty
boundary. This holds for arbitrary, possibly infinite families of disks. -/
theorem diskAttachment_connectedSpace {X J E : Type}
    [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : BoundaryFamily J E → X) (a : UnitBoundary E) :
    ConnectedSpace (DiskAttachment r) := by
  letI := closedUnitBall_connectedSpace (E := E)
  let x₀ : X := Classical.choice inferInstance
  let o := old r (boundaryFamilyInclusion J E)
  have ho : Set.range o ⊆ connectedComponent (o x₀) :=
    (isConnected_range (old_continuous r _)).subset_connectedComponent ⟨x₀, rfl⟩
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨o x₀, Set.eq_univ_of_forall ?_⟩
  rintro (x | d)
  · tauto
  · let f :=
      fun v => cell r (boundaryFamilyInclusion J E) ⟨d.val.1, v⟩
    have hf : Continuous f := (cell_continuous r _).comp continuous_sigmaMk
    have hb :=
      cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
        ⟨d.val.1, a⟩
    have hc :=
      (isConnected_range hf).subset_connectedComponent
        ⟨unitBoundaryInclusion E a, hb⟩
        ⟨d.val.2, cell_of_not_mem r _ d.val d.property⟩
    rw [connectedComponent_eq (ho ⟨r ⟨d.val.1, a⟩, rfl⟩)]
    exact hc

/-- A distinguished boundary point for every positive-dimensional disk,
using the same sup norm as the original classical CW characteristic maps. -/
def positiveDiskBoundaryPoint n (hn : 0 < n) : UnitBoundary (Fin n → ℝ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun _ => 1, by simp [pi_norm_const]⟩

variable {X J : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
  [CWComplex (Set.univ : Set X)]

/-- Count all old cells once and all new cells once. In particular there
is no finiteness assumption on the dimension index itself. -/
def attachmentTotalCellEquiv n :
    (Σ m, AttachmentCell (X := X) (J := J) n m) ≃
      (Σ m, RelCWComplex.cell (Set.univ : Set X) m) ⊕ J where
  toFun
    | ⟨m, Sum.inl j⟩ => Sum.inl ⟨m, j⟩
    | ⟨_, Sum.inr j⟩ => Sum.inr j.val
  invFun
    | Sum.inl ⟨m, j⟩ => ⟨m, Sum.inl j⟩
    | Sum.inr j => ⟨n, Sum.inr ⟨j, rfl⟩⟩
  left_inv := by
    rintro ⟨m, j | ⟨j, h⟩⟩
    · rfl
    · subst m
      rfl
  right_inv := by rintro (⟨m, j⟩ | j) <;> rfl

end FiniteChains.RelativeAttachment

namespace Whitehead
open FiniteChains.RelativeAttachment

variable (K : TwoComplex) {J : Type} (n : ℕ) (hn : 0 < n) (hn₂ : n ≤ 2)
  (r : C(BoundaryFamily J (Fin n → ℝ), K)) (x₀ : K)
  (hb : FiniteLowerBoundary n r)

/-- The extension is built directly on the original space, retaining its
old cells and adding only the specified one- or two-dimensional disks. -/
def diskAttachmentTwoComplex : TwoComplex where
  space := DiskAttachment r
  topology := inferInstance
  hausdorff := diskAttachment_t2Space r r.continuous
  cw := attachmentCW n r r.continuous x₀ hb
  connected := diskAttachment_connectedSpace r (positiveDiskBoundaryPoint n hn)
  dimension m hm := ⟨by
    intro j
    change AttachmentCell (X := K) (J := J) n m at j
    rcases j with j | ⟨j, h⟩
    · exact (K.dimension m hm).false j
    · omega⟩

def diskAttachmentOldSubcomplex :
    CWComplex.Subcomplex (Set.univ : Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) :=
  attachmentOldSubcomplex n r r.continuous x₀ hb

theorem diskAttachment_finiteCells (hK : FiniteCells K) [Finite J] :
    FiniteCells (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) := by
  letI : Finite (Σ m, RelCWComplex.cell (Set.univ : Set K) m) := hK
  change Finite (Σ m, AttachmentCell (X := K) (J := J) n m)
  exact Finite.of_injective (attachmentTotalCellEquiv (X := K) (J := J) n)
    (attachmentTotalCellEquiv (X := K) (J := J) n).injective

/-- A nonempty attached family makes the old subcomplex proper. The
witness is the center of any added disk. -/
theorem diskAttachment_old_ne_univ [Nonempty J] :
    (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
      Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) ≠ Set.univ := by
  let j : J := Classical.choice inferInstance
  let d := interiorDiskPoint (E := Fin n → ℝ) j ⟨0, by simp⟩
  intro h
  have hd : fresh r (boundaryFamilyInclusion J (Fin n → ℝ)) d ∈
      (diskAttachmentOldSubcomplex K n hn hn₂ r x₀ hb :
        Set (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb)) := by
    rw [h]
    trivial
  obtain ⟨x, hx⟩ := hd
  exact Sum.inl_ne_inr hx

end Whitehead
end

section
/-! Actual path cellularization away from the centers of arbitrary families
of attached disks of dimension at least two. All chart and intersection
hypotheses of the open-cover replacement lemma are proved here.
Pending Lean verification. -/

open scoped unitInterval
open Topology

namespace FiniteChains.RelativeAttachment

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

abbrev OpenNormBall (E : Type) [Norm E] := {x : E // ‖x‖ < 1}

def normBallHomeomorph : E ≃ₜ OpenNormBall E :=
  Homeomorph.unitBall.trans (Homeomorph.setCongr (by
    ext x
    change dist x 0 < 1 ↔ ‖x‖ < 1
    rw [dist_zero_right]))

theorem normBallHomeomorph_zero : (normBallHomeomorph (E := E) 0).val = 0 :=
  Homeomorph.coe_unitBall_apply_zero

theorem puncturedNormBall_pathConnected (hdim : 1 < Module.rank ℝ E) :
    IsPathConnected {x : OpenNormBall E | x.val ≠ 0} := by
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hdim (0 : E)).image
    (normBallHomeomorph (E := E)).continuous
  have he : normBallHomeomorph (E := E) '' ({0} : Set E)ᶜ =
      {x : OpenNormBall E | x.val ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ heq
      have hy0 := (normBallHomeomorph (E := E)).injective
        (Subtype.ext (heq.trans normBallHomeomorph_zero.symm))
      exact hy (Set.mem_singleton_iff.mpr hy0)
    · intro hx
      refine ⟨(normBallHomeomorph (E := E)).symm x, ?_,
        (normBallHomeomorph (E := E)).apply_symm_apply x⟩
      intro hzero
      have hz := hzero
      have h := congrArg (fun z => (normBallHomeomorph (E := E) z).val) hz
      erw [(normBallHomeomorph (E := E)).apply_symm_apply, normBallHomeomorph_zero] at h
      exact hx h
  rwa [he] at hp

def openDiskMap (r : BoundaryFamily J E → X) (j : J) : OpenNormBall E → DiskAttachment r :=
  fresh r (boundaryFamilyInclusion J E) ∘ interiorDiskPoint j

theorem openDiskMap_isOpenEmbedding (r : BoundaryFamily J E → X) j :
    IsOpenEmbedding (openDiskMap r j) :=
  (fresh_isOpenEmbedding r _ (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).comp
    (interiorDiskPoint_isOpenEmbedding j)

def openDisk (r : BoundaryFamily J E → X) (j : J) : Set (DiskAttachment r) :=
  Set.range (openDiskMap r j)

def puncturedAttachment (r : BoundaryFamily J E → X) : Set (DiskAttachment r) :=
  oldCollar r 0 le_rfl Set.univ

theorem openDisk_isOpen (r : BoundaryFamily J E → X) j : IsOpen (openDisk r j) :=
  (openDiskMap_isOpenEmbedding r j).isOpen_range

theorem openDisk_pairwiseDisjoint (r : BoundaryFamily J E → X) :
    Pairwise (fun i j => Disjoint (openDisk r i) (openDisk r j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have h := Sum.inr_injective he
  exact hij (congrArg (fun d => d.val.1) h).symm

theorem puncturedAttachment_union_openDisk (r : BoundaryFamily J E → X) :
    puncturedAttachment r ∪ ⋃ j, openDisk r j = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (x | d)
  · exact Or.inl trivial
  · apply Or.inr
    have hd := lt_of_le_of_ne d.val.2.property
      (fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h))
    exact Set.mem_iUnion.mpr ⟨d.val.1, ⟨⟨d.val.2.val, hd⟩, rfl⟩⟩

theorem puncturedAttachment_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r) :
    IsOpen (puncturedAttachment r) :=
  oldCollar_isOpen r hr 0 le_rfl zero_lt_one Set.univ isOpen_univ

theorem openDisk_simplyConnected (r : BoundaryFamily J E → X) j :
    IsSimplyConnected (openDisk r j) := by
  letI : ContractibleSpace (Metric.ball (0 : E) 1) := Metric.contractibleSpace_ball zero_lt_one
  let e : Metric.ball (0 : E) 1 ≃ₜ OpenNormBall E := Homeomorph.setCongr (by
    ext x
    change dist x 0 < 1 ↔ ‖x‖ < 1
    rw [dist_zero_right])
  letI : SimplyConnectedSpace (OpenNormBall E) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  exact (openDiskMap_isOpenEmbedding r j).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

theorem puncturedAttachment_inter_openDisk (r : BoundaryFamily J E → X) j :
    puncturedAttachment r ∩ openDisk r j =
      openDiskMap r j '' {x : OpenNormBall E | x.val ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz, ⟨x, rfl⟩⟩
    obtain ⟨hx, _⟩ := hz
    refine ⟨x, ?_, rfl⟩
    exact norm_pos_iff.mp hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨norm_pos_iff.mpr hx, trivial⟩, ⟨x, rfl⟩⟩

theorem puncturedAttachment_inter_pathConnected (r : BoundaryFamily J E → X)
    (hdim : 1 < Module.rank ℝ E) j :
    IsPathConnected (puncturedAttachment r ∩ openDisk r j) := by
  rw [puncturedAttachment_inter_openDisk]
  exact (puncturedNormBall_pathConnected hdim).image (openDiskMap_isOpenEmbedding r j).continuous

/-- The path and its homotopy are built in the actual attachment; neither
an abstract presentation nor a surjectivity premise is used. -/
theorem diskAttachment_path_avoid_centers (r : BoundaryFamily J E → X) (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) {x y}
    (hx : x ∈ puncturedAttachment r) (hy : y ∈ puncturedAttachment r) p :
    ∃ q : Path x y, Set.range q ⊆ puncturedAttachment r ∧ Path.Homotopic p q :=
  PathReplacement.path_into_core (puncturedAttachment r) (openDisk r)
    (puncturedAttachment_union_openDisk r) (openDisk_pairwiseDisjoint r)
    (puncturedAttachment_inter_pathConnected r hdim) (openDisk_simplyConnected r)
    (puncturedAttachment_isOpen r hr) (openDisk_isOpen r) hx hy p

end FiniteChains.RelativeAttachment
end

/-! A closed-disk quotient which preserves the interior bijectively may
replace the characteristic parametrization of an attached cell. Boundary
arcs may collapse: they were already attached to the old space. This
constructs an actual homeomorphism, also for infinite cell families.
 -/

namespace FiniteChains.RelativeAttachment
open Topology

variable {J K X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E]
  (r : BoundaryFamily K E → X) (e : J ≃ K)
  (q : ∀ _ : J, C(ClosedUnitBall E, ClosedUnitBall E))
  (b : ∀ _ : J, C(UnitBoundary E, UnitBoundary E))
  (hb : ∀ j z, q j (unitBoundaryInclusion E z) = unitBoundaryInclusion E (b j z))
  (hq : ∀ j, IsQuotientMap (q j))
  (hint : ∀ j x, ‖(q j x).val‖ < 1 ↔ ‖x.val‖ < 1)
  (hinj : ∀ j, Set.InjOn (q j) {x | ‖x.val‖ < 1})

def reparametrizedAttaching (a : BoundaryFamily J E) : X :=
  r ⟨e a.1, b a.1 a.2⟩

def reparametrizedDiskFamily : C(DiskFamily J E, DiskFamily K E) where
  toFun d := ⟨e d.1, q d.1 d.2⟩
  continuous_toFun := continuous_sigma (fun j =>
    (show Continuous (Sigma.mk (β := fun _ => ClosedUnitBall E) (e j)) from
      continuous_sigmaMk).comp (q j).continuous)

include hint in
theorem reparametrizedDiskFamily_boundary_iff d :
    reparametrizedDiskFamily e q d ∈ Set.range (boundaryFamilyInclusion K E) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [boundaryFamilyInclusion_range, boundaryFamilyInclusion_range]
  change ‖(q d.1 d.2).val‖ = 1 ↔ ‖d.2.val‖ = 1
  grind

include hinj in
theorem reparametrizedDiskFamily_injective_interior
    d d'
    (hd : d ∉ Set.range (boundaryFamilyInclusion J E))
    (hd' : d' ∉ Set.range (boundaryFamilyInclusion J E))
    (he : reparametrizedDiskFamily e q d = reparametrizedDiskFamily e q d') : d = d' := by
  rcases d with ⟨j, x⟩
  rcases d' with ⟨k, y⟩
  have hjk : j = k := e.injective (congrArg Sigma.fst he)
  subst k
  have hxy := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hx := lt_of_le_of_ne x.property
    (fun h => hd ((boundaryFamilyInclusion_range J E _).mpr h))
  have hy := lt_of_le_of_ne y.property
    (fun h => hd' ((boundaryFamilyInclusion_range J E _).mpr h))
  tauto

include hq in
theorem reparametrizedDiskFamily_isQuotientMap :
    IsQuotientMap (reparametrizedDiskFamily e q) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro ⟨k, y⟩
    obtain ⟨j, rfl⟩ := e.surjective k
    obtain ⟨x, rfl⟩ := (hq j).surjective y
    exact ⟨⟨j, x⟩, rfl⟩
  · intro S
    constructor
    · intro hS
      exact hS.preimage (reparametrizedDiskFamily e q).continuous
    · intro hS
      apply isClosed_sigma_iff.mpr
      intro k
      obtain ⟨j, rfl⟩ := e.surjective k
      apply (hq j).isClosed_preimage.mp
      exact (isClosed_sigma_iff.mp hS) j

def reparametrizedOldAndDisks : X ⊕ DiskFamily J E → X ⊕ DiskFamily K E :=
  Sum.map id (reparametrizedDiskFamily e q)

include hq in
theorem reparametrizedOldAndDisks_isQuotientMap :
    IsQuotientMap (reparametrizedOldAndDisks (X := X) e q) := by
  have hQ := reparametrizedDiskFamily_isQuotientMap e q hq
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · rintro (x | d)
    · tauto
    · obtain ⟨d', rfl⟩ := hQ.surjective d
      exact ⟨Sum.inr d', rfl⟩
  · intro S
    rw [isClosed_sum_iff, isClosed_sum_iff]
    exact and_congr Iff.rfl hQ.isClosed_preimage.symm

def reparametrizedDiskEvaluation : C(DiskFamily J E, DiskAttachment r) :=
  (⟨cell r (boundaryFamilyInclusion K E), cell_continuous r _⟩ :
    C(DiskFamily K E, DiskAttachment r)).comp
    (reparametrizedDiskFamily e q)

include hint in
theorem reparametrizedDiskEvaluation_separation d :
    reparametrizedDiskEvaluation r e q d ∈ Set.range (old r (boundaryFamilyInclusion K E)) ↔
      d ∈ Set.range (boundaryFamilyInclusion J E) := by
  rw [← reparametrizedDiskFamily_boundary_iff e q hint d]
  let d' := reparametrizedDiskFamily e q d
  change cell r (boundaryFamilyInclusion K E) d' ∈ Set.range (old r _) ↔
    d' ∈ Set.range (boundaryFamilyInclusion K E)
  constructor
  · rintro ⟨x, hx⟩
    by_contra hd
    rw [cell_of_not_mem r _ d' hd] at hx
    exact Sum.inl_ne_inr hx
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact ⟨r a, (cell_boundary r _
      (boundaryFamilyInclusion_isClosedEmbedding K E).injective a).symm⟩

def diskAttachmentQuotientReparametrization :
    DiskAttachment (reparametrizedAttaching r e b) ≃ₜ DiskAttachment r := by
  let f : C(X, DiskAttachment r) := ⟨old r (boundaryFamilyInclusion K E), old_continuous r _⟩
  let g := reparametrizedDiskEvaluation r e q
  have hbd : ∀ a, f (reparametrizedAttaching r e b a) =
      g (boundaryFamilyInclusion J E a) := by
    rintro ⟨j, z⟩
    change old r (boundaryFamilyInclusion K E) (r ⟨e j, b j z⟩) =
      cell r (boundaryFamilyInclusion K E) ⟨e j, q j (unitBoundaryInclusion E z)⟩
    rw [hb]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
      ⟨e j, b j z⟩).symm
  have hnew : ∀ d d', d ∉ Set.range (boundaryFamilyInclusion J E) →
      d' ∉ Set.range (boundaryFamilyInclusion J E) → g d = g d' → d = d' := by
    intro d d' hd hd' he
    have hdq : reparametrizedDiskFamily e q d ∉ Set.range (boundaryFamilyInclusion K E) :=
      fun h => hd ((reparametrizedDiskFamily_boundary_iff e q hint d).mp h)
    have hdq' : reparametrizedDiskFamily e q d' ∉ Set.range (boundaryFamilyInclusion K E) :=
      fun h => hd' ((reparametrizedDiskFamily_boundary_iff e q hint d').mp h)
    change cell r _ (reparametrizedDiskFamily e q d) =
      cell r _ (reparametrizedDiskFamily e q d') at he
    rw [cell_of_not_mem r _ _ hdq, cell_of_not_mem r _ _ hdq'] at he
    exact reparametrizedDiskFamily_injective_interior e q hinj d d' hd hd'
      (congrArg Subtype.val (Sum.inr.inj he))
  have hq₀ : IsQuotientMap (quotientMap r (boundaryFamilyInclusion K E)) :=
    ⟨⟨rfl⟩, quotientMap_surjective r _⟩
  have hcomp : quotientMap r (boundaryFamilyInclusion K E) ∘
      reparametrizedOldAndDisks (X := X) e q = Sum.elim f g := by
    funext x
    cases x <;> rfl
  have hq' : IsQuotientMap (Sum.elim f g) := by
    rw [← hcomp]
    exact hq₀.comp (reparametrizedOldAndDisks_isQuotientMap (X := X) e q hq)
  exact attachmentQuotientHomeomorph (reparametrizedAttaching r e b)
    (boundaryFamilyInclusion J E) f g hbd (old_injective r _)
    (reparametrizedDiskEvaluation_separation r e q hint) hnew hq'


@[simp] theorem diskAttachmentQuotientReparametrization_cell d :
    diskAttachmentQuotientReparametrization r e q b hb hq hint hinj
      (cell (reparametrizedAttaching r e b) (boundaryFamilyInclusion J E) d) =
        cell r (boundaryFamilyInclusion K E) (reparametrizedDiskFamily e q d) := by
  unfold diskAttachmentQuotientReparametrization
  exact attachmentQuotientHomeomorph_cell ..

end FiniteChains.RelativeAttachment

section
/-! Explicit radial deformation of the complement of the disk centers to
the literal old space. Continuity is proved with the actual attachment
quotient and compact-open currying; infinite families need no extra premise.
Pending Lean verification. -/

open scoped unitInterval
open Topology

namespace FiniteChains.RelativeAttachment

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

def radialDiskPoint (t : I) (x : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨((1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖) • x.val, by
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hr := x.property
    have hs : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖ :=
      add_nonneg (sub_nonneg.mpr ht1) (div_nonneg ht0 (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg hs, add_mul]
    by_cases hx : ‖x.val‖ = 0
    · simp only [hx, mul_zero, div_zero, add_zero]
      exact zero_le_one
    · rw [div_mul_cancel₀ _ hx]
      nlinarith⟩

theorem radialDiskPoint_zero (x : ClosedUnitBall E) : radialDiskPoint 0 x = x := by
  ext
  simp [radialDiskPoint]

theorem radialDiskPoint_boundary t x :
    radialDiskPoint t (unitBoundaryInclusion E x) = unitBoundaryInclusion E x := by simp [radialDiskPoint, unitBoundaryInclusion, x.property]

theorem radialDiskPoint_one x hx :
    radialDiskPoint 1 x =
      unitBoundaryInclusion E (annulusBoundary 0 le_rfl ⟨x, hx⟩) := by simp [radialDiskPoint, annulusBoundary, unitBoundaryInclusion]

theorem radialDiskPoint_continuous (x : ClosedUnitBall E) :
    Continuous (fun t => radialDiskPoint t x) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub continuous_subtype_val).add
    (continuous_subtype_val.div_const _)).smul continuous_const

theorem radialDiskPoint_continuous_positive :
    Continuous (fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} × I =>
      radialDiskPoint z.2 z.1.val) := by
  apply Continuous.subtype_mk
  have hn : Continuous (fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} × I => ‖z.1.val.val‖) := by
    fun_prop
  exact ((continuous_const.sub continuous_snd.subtype_val).add
    (continuous_snd.subtype_val.div hn (fun z => ne_of_gt z.1.property))).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))

def radialCoreBack (r : BoundaryFamily J E → X) (z : puncturedAttachment r) : X :=
  match z with
  | ⟨Sum.inl x, _⟩ => x
  | ⟨Sum.inr d, hd⟩ =>
      r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hd⟩⟩

theorem radialCoreBack_mem_iff (r : BoundaryFamily J E → X)
    z U :
    radialCoreBack r z ∈ U ↔ z.val ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hz⟩
  · rfl
  · change r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hz⟩⟩ ∈ U ↔
      ∃ h : 0 < ‖d.val.2.val‖, r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, h⟩⟩ ∈ U
    exact ⟨fun h => ⟨Classical.choose hz, h⟩, fun ⟨_, h⟩ => h⟩

theorem radialCoreBack_continuous (r : BoundaryFamily J E → X) (hr : Continuous r) :
    Continuous (radialCoreBack r) := by
  apply continuous_def.mpr
  intro U hU
  have he : radialCoreBack r ⁻¹' U =
      (Subtype.val : puncturedAttachment r → DiskAttachment r) ⁻¹' oldCollar r 0 le_rfl U := by
    ext z
    exact radialCoreBack_mem_iff r z U
  rw [he]
  exact (oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU).preimage continuous_subtype_val

def radialDiskPath (r : BoundaryFamily J E → X) (j : J) (x : ClosedUnitBall E) :
    C(I, DiskAttachment r) :=
  ⟨fun t => cell r (boundaryFamilyInclusion J E) ⟨j, radialDiskPoint t x⟩,
    (cell_continuous r _).comp (continuous_sigmaMk.comp (radialDiskPoint_continuous x))⟩

def radialFamily (r : BoundaryFamily J E → X) : DiskAttachment r → C(I, DiskAttachment r)
  | Sum.inl x => ContinuousMap.const I (old r (boundaryFamilyInclusion J E) x)
  | Sum.inr d => radialDiskPath r d.val.1 d.val.2

theorem radialFamily_cell (r : BoundaryFamily J E → X) d :
    radialFamily r (cell r (boundaryFamilyInclusion J E) d) = radialDiskPath r d.1 d.2 := by
  by_cases hd : d ∈ Set.range (boundaryFamilyInclusion J E)
  · obtain ⟨a, rfl⟩ := hd
    rw [cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective]
    apply ContinuousMap.ext
    intro t
    change old r (boundaryFamilyInclusion J E) (r a) =
      cell r (boundaryFamilyInclusion J E) ⟨a.1, radialDiskPoint t (unitBoundaryInclusion E a.2)⟩
    rw [radialDiskPoint_boundary]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective a).symm
  · aesop

theorem radialDiskPath_continuous_positive (r : BoundaryFamily J E → X) j :
    Continuous (fun x : {x : ClosedUnitBall E // 0 < ‖x.val‖} => radialDiskPath r j x.val) := by
  let F : C({x : ClosedUnitBall E // 0 < ‖x.val‖} × I, DiskAttachment r) :=
    ⟨fun z => cell r (boundaryFamilyInclusion J E) ⟨j, radialDiskPoint z.2 z.1.val⟩,
      (cell_continuous r _).comp (continuous_sigmaMk.comp radialDiskPoint_continuous_positive)⟩
  exact F.curry.continuous

theorem radialFamily_continuousOn (r : BoundaryFamily J E → X) (hr : Continuous r) :
    ContinuousOn (radialFamily r) (puncturedAttachment r) := by
  have hq : IsQuotientMap (quotientMap r (boundaryFamilyInclusion J E)) :=
    ⟨⟨rfl⟩, quotientMap_surjective r _⟩
  apply (hq.continuousOn_isOpen_iff (puncturedAttachment_isOpen r hr)).mpr
  apply continuousOn_of_forall_continuousAt
  rintro (x | d) hz
  · apply IsOpenEmbedding.inl.continuousAt_iff.mp
    let F : C(X × I, DiskAttachment r) :=
      ⟨fun z => old r (boundaryFamilyInclusion J E) z.1, (old_continuous r _).comp continuous_fst⟩
    exact F.curry.continuous.continuousAt
  · apply IsOpenEmbedding.inr.continuousAt_iff.mp
    have he : radialFamily r ∘ cell r (boundaryFamilyInclusion J E) =
        fun d => radialDiskPath r d.1 d.2 :=
      funext (radialFamily_cell r)
    change ContinuousAt (radialFamily r ∘ cell r (boundaryFamilyInclusion J E)) d
    rw [he]
    rcases d with ⟨j, x⟩
    apply IsOpenEmbedding.sigmaMk.continuousAt_iff.mp
    have hx :=
      ((cell_mem_oldCollar r 0 le_rfl zero_lt_one Set.univ j x).mp hz).choose
    have ho : IsOpen {x : ClosedUnitBall E | 0 < ‖x.val‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
    have hh : ContinuousAt
        (fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} => radialDiskPath r j z.val)
        ⟨x, hx⟩ := (radialDiskPath_continuous_positive r j).continuousAt
    exact (ho.isOpenEmbedding_subtypeVal.continuousAt_iff
      (g := fun x => radialDiskPath r j x) (x := ⟨x, hx⟩)).mp hh

/-- The radial homotopy lands in the actual attachment and fixes every
old point at every time. This is the part needed to cellularize paths. -/
def radialCoreHomotopy (r : BoundaryFamily J E → X) (hr : Continuous r) :
    ContinuousMap.Homotopy
      (⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedAttachment r, DiskAttachment r))
      (⟨fun z => old r (boundaryFamilyInclusion J E) (radialCoreBack r z),
        (old_continuous r _).comp (radialCoreBack_continuous r hr)⟩) := by
  let F : C(puncturedAttachment r, C(I, DiskAttachment r)) :=
    ⟨fun z => radialFamily r z.val, (radialFamily_continuousOn r hr).restrict⟩
  refine {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r (boundaryFamilyInclusion J E) ⟨d.val.1, radialDiskPoint 0 d.val.2⟩ = Sum.inr d
      rw [radialDiskPoint_zero]
      exact cell_of_not_mem r _ d.val d.property
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r (boundaryFamilyInclusion J E) ⟨d.val.1, radialDiskPoint 1 d.val.2⟩ = _
      rw [radialDiskPoint_one d.val.2 (Classical.choose hz)]
      exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
        ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hz⟩⟩


theorem radialDiskPoint_positive (t : I) (x : ClosedUnitBall E)
    (hx : 0 < ‖x.val‖) : 0 < ‖(radialDiskPoint t x).val‖ := by
  have hs : 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖ := by
    by_cases ht : (t : ℝ) < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht' := le_antisymm t.property.2 (le_of_not_gt ht)
      rw [ht']
      positivity
  erw [norm_smul, Real.norm_of_nonneg hs.le]
  exact mul_pos hs hx

theorem radialDiskPoint_normalize (t : I) (x : ClosedUnitBall E)
    (hx : 0 < ‖x.val‖) :
    annulusBoundary 0 le_rfl ⟨radialDiskPoint t x, radialDiskPoint_positive t x hx⟩ =
      annulusBoundary 0 le_rfl ⟨x, hx⟩ := by
  have hs : 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖ := by
    by_cases ht : (t : ℝ) < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht' := le_antisymm t.property.2 (le_of_not_gt ht)
      rw [ht']
      positivity
  ext
  change ‖((1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖) • x.val‖⁻¹ •
      (((1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖) • x.val) = ‖x.val‖⁻¹ • x.val
  rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), mul_one]

/-- Every radial ray remains over its same point of the old space. -/
theorem radialCoreHomotopy_mem_oldCollar (r : BoundaryFamily J E → X)
    hr t z U
    (hz : z.val ∈ oldCollar r 0 le_rfl U) :
    radialCoreHomotopy r hr (t, z) ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hzcore⟩
  · exact hz
  · obtain ⟨hx, hU⟩ := hz
    erw [cell_mem_oldCollar r 0 le_rfl zero_lt_one]
    exact ⟨radialDiskPoint_positive t d.val.2 hx,
      by simpa [radialDiskPoint_normalize t d.val.2 hx] using hU⟩

/-- A path between old points in a disk attachment of dimension at least
two is homotopic, fixing its endpoints, to an actual path in the old space. -/
theorem diskAttachment_path_into_old (r : BoundaryFamily J E → X) (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) x y
    p :
    ∃ q : Path x y, Path.Homotopic p (q.map (old_continuous r (boundaryFamilyInclusion J E))) := by
  obtain ⟨q, hq, hpq⟩ := diskAttachment_path_avoid_centers r hr hdim
    (x := old r (boundaryFamilyInclusion J E) x)
    (y := old r (boundaryFamilyInclusion J E) y) trivial trivial p
  let Q : Path (⟨old r (boundaryFamilyInclusion J E) x, trivial⟩ : puncturedAttachment r)
      ⟨old r (boundaryFamilyInclusion J E) y, trivial⟩ := {
    toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  let v := Q.map (radialCoreBack_continuous r hr)
  let H := radialCoreHomotopy r hr
  have hqv : Path.Homotopic q (v.map (old_continuous r (boundaryFamilyInclusion J E))) := by
    refine ⟨{
      toFun := fun ts => H (ts.1, Q ts.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (Q.continuous.comp continuous_snd))
      map_zero_left := fun s => H.map_zero_left (Q s)
      map_one_left := fun s => H.map_one_left (Q s)
      prop' := ?_ }⟩
    intro t s hs
    rcases hs with hs | hs
    · aesop
    · aesop
  exact ⟨v, hpq.trans hqv⟩

theorem twoCellAttachment_path_into_old
    (r : BoundaryFamily J (Fin 2 → ℝ) → X) (hr : Continuous r) x y
    (p : Path (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) x)
      (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) y)) :
    ∃ q : Path x y, Path.Homotopic p
      (q.map (old_continuous r (boundaryFamilyInclusion J (Fin 2 → ℝ)))) := by simp_all [diskAttachment_path_into_old]

end FiniteChains.RelativeAttachment
end

section
/-! Actual paths and loops in the given two-dimensional CW complex can be
moved, relative to endpoints already in its one-skeleton, into that original
one-skeleton. The conclusion retains the original space and cells.
Pending Lean verification. -/

open Set Topology

namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment RelativeAttachment

def OneSkeleton (K : Whitehead.TwoComplex) := SkeletonCarrier (Set.univ : Set K) 2

instance (K : Whitehead.TwoComplex) : TopologicalSpace (OneSkeleton K) :=
  inferInstanceAs (TopologicalSpace (SkeletonCarrier (Set.univ : Set K) 2))

theorem twoComplex_mem_skeleton_three (K : Whitehead.TwoComplex) (x : K) :
    x ∈ CWComplex.skeletonLT (Set.univ : Set K) (3 : ℕ∞) := by
  have hx : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell (Set.univ : Set K) n,
      CWComplex.closedCell n j := by rw [CWComplex.union]; trivial
  obtain ⟨n, j, hj⟩ := by simpa using hx
  have hn : n ≤ 2 := by
    by_contra h
    letI := K.dimension n (Nat.lt_of_not_ge h)
    exact isEmptyElim j
  exact CWComplex.skeletonLT_mono (C := (Set.univ : Set K))
    (show (n : ℕ∞) + 1 ≤ 3 by exact_mod_cast (by omega : n + 1 ≤ 3))
    (CWComplex.closedCell_subset_skeletonLT n j hj)

/-- Every path between original one-skeleton points is homotopic to a
path entirely in that original one-skeleton, fixing both endpoints. -/
theorem path_into_oneSkeleton (K : Whitehead.TwoComplex) (x y : OneSkeleton K)
    (p : Path x.val y.val) :
    ∃ q : Path x y, Path.Homotopic p (q.map continuous_subtype_val) := by
  let P : Path (skeletonInclusion (Set.univ : Set K) 2 x)
      (skeletonInclusion (Set.univ : Set K) 2 y) := {
    toFun := fun t => ⟨p t, twoComplex_mem_skeleton_three K (p t)⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let e := skeletonAsDiskAttachment (Set.univ : Set K) 2
  let r := skeletonAttachingMap (Set.univ : Set K) 2
  let P' := (P.map e.continuous).cast
    (skeletonAsDiskAttachment_inclusion (Set.univ : Set K) 2 x).symm
    (skeletonAsDiskAttachment_inclusion (Set.univ : Set K) 2 y).symm
  obtain ⟨q, hq⟩ := twoCellAttachment_path_into_old r r.continuous x y P'
  refine ⟨q, ?_⟩
  have h := hq.map (skeletonAttachmentOrigin (Set.univ : Set K) 2)
  have hleft : P'.map (skeletonAttachmentOrigin (Set.univ : Set K) 2).continuous = p := by
    apply Path.ext
    funext t
    change (skeletonAttachmentHomeomorph (Set.univ : Set K) 2
      ((skeletonAttachmentHomeomorph (Set.univ : Set K) 2).symm (P t))).val = p t
    rw [Homeomorph.apply_symm_apply]
    rfl
  aesop

end FiniteChains.ClassicalCW

/-! Each radial vertex star in an arbitrary disk attachment is genuinely
contractible. The contraction fixes the old vertex and works for infinitely
many incident cells. Pending Lean verification. -/


namespace FiniteChains.RelativeAttachment

variable {E V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace V]

def vertexStar (r : BoundaryFamily J E → V) (v : V) : Set (DiskAttachment r) :=
  oldCollar r 0 le_rfl {v}

theorem vertexStar_subset_core (r : BoundaryFamily J E → V) v :
    vertexStar r v ⊆ puncturedAttachment r := by
  rintro (x | d) hx
  · trivial
  · exact ⟨hx.choose, trivial⟩

def vertexStarPoint (r : BoundaryFamily J E → V) (v : V) : vertexStar r v :=
  ⟨old r (boundaryFamilyInclusion J E) v, rfl⟩

theorem vertexStar_isOpen [DiscreteTopology V] (r : BoundaryFamily J E → V)
    (hr : Continuous r) v : IsOpen (vertexStar r v) :=
  oldCollar_isOpen r hr 0 le_rfl zero_lt_one {v} (isOpen_discrete _)

/-- Restricting the actual radial homotopy gives an actual contraction,
rather than just a claim about the induced fundamental group. -/
def vertexStarContraction (r : BoundaryFamily J E → V) (hr : Continuous r) (v : V) :
    ContinuousMap.Homotopy (ContinuousMap.id (vertexStar r v))
      (ContinuousMap.const _ (vertexStarPoint r v)) := by
  let j : C(vertexStar r v, puncturedAttachment r) :=
    ⟨fun z => ⟨z.val, vertexStar_subset_core r v z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let H := radialCoreHomotopy r hr
  refine {
    toFun := fun tx => ⟨H (tx.1, j tx.2),
      radialCoreHomotopy_mem_oldCollar r hr tx.1 (j tx.2) {v} tx.2.property⟩
    continuous_toFun :=
      (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro z
    exact Subtype.ext (H.map_zero_left (j z))
  · intro z
    apply Subtype.ext
    refine (H.map_one_left (j z)).trans ?_
    have hz : radialCoreBack r (j z) ∈ ({v} : Set V) :=
      (radialCoreBack_mem_iff r (j z) {v}).mpr z.property
    exact congrArg (old r (boundaryFamilyInclusion J E)) hz


theorem vertexStar_simplyConnected (r : BoundaryFamily J E → V) (hr : Continuous r) v :
    IsSimplyConnected (vertexStar r v) := by
  haveI : ContractibleSpace (vertexStar r v) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨vertexStarPoint r v, ⟨vertexStarContraction r hr v⟩⟩
  change SimplyConnectedSpace (vertexStar r v)
  infer_instance

open scoped unitInterval in
def sigmaHomotopy {J : Type*} {A : J → Type*} [∀ j, TopologicalSpace (A j)]
    {Y : Type*} [TopologicalSpace Y] {f g : C(Σ j, A j, Y)}
    (H : ∀ j, (f.comp ⟨Sigma.mk j, continuous_sigmaMk⟩).Homotopy
              (g.comp ⟨Sigma.mk j, continuous_sigmaMk⟩)) : f.Homotopy g where
  toContinuousMap :=
    (⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩ :
      C(Σ j, A j, C(I, Y))).uncurry.comp ⟨Prod.swap, continuous_swap⟩
  map_zero_left a := (H a.1).apply_zero a.2
  map_one_left a := (H a.1).apply_one a.2

def sigmaHomotopyOf {J : Type*} {A : J → Type*} [∀ j, TopologicalSpace (A j)]
    {Y : Type*} [TopologicalSpace Y] {f g : C(Σ j, A j, Y)}
    (h : ∀ j, (f.comp ⟨Sigma.mk j, continuous_sigmaMk⟩).Homotopic
              (g.comp ⟨Sigma.mk j, continuous_sigmaMk⟩)) : f.Homotopy g :=
  sigmaHomotopy fun j => Classical.choice (h j)

end FiniteChains.RelativeAttachment
end

