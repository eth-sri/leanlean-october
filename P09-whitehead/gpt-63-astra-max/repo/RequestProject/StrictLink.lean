module

public import RequestProject.PosetCycles

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable {P : Type u} [PartialOrder P]

def strictTriangleEdge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.1, t.1.2.1), t.2.1⟩

def strictTriangleEdge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

def strictTriangleEdge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- The genuine cellular boundary of a strict triangle, with its actual orientations. -/
theorem strictTriangle_bdry2_single t n :
    bdry2 (strictOrderCx P) (Finsupp.single t n) =
      Finsupp.single (strictTriangleEdge01 t) n +
      Finsupp.single (strictTriangleEdge12 t) n -
      Finsupp.single (strictTriangleEdge02 t) n := by
  rw [bdry2_single]
  simp only [strictOrderCx, pathChain_cons, pathChain_nil, if_true, Bool.false_eq_true,
    if_false, add_zero]
  rw [smul_add, smul_add, smul_neg]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [sub_eq_add_neg, add_assoc]
  rfl

def StrictBelow v := {p : P // p < v}

instance (v : P) : PartialOrder (StrictBelow v) := Subtype.partialOrder _

def strictRayEdge (v : P) (e : StrictOrdEdge P) : StrictBelow v →₀ ℤ := if h : e.1.2 = v then Finsupp.single ⟨e.1.1, h ▸ e.2⟩ 1 else 0

def strictRayChain (v : P) :=
  Finsupp.linearCombination ℤ (strictRayEdge v)

def strictTopLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictBelow v) →₀ ℤ := if h : t.1.2.2 = v then Finsupp.single
    ⟨(⟨t.1.1, h ▸ t.2.1.trans t.2.2⟩, ⟨t.1.2.1, h ▸ t.2.2⟩), t.2.1⟩ 1 else 0

def strictTopLinkChain (v : P) :=
  Finsupp.linearCombination ℤ (strictTopLinkTriangle v)

/-- At a maximal vertex, extracting cone rays from the actual triangle boundary
is the actual boundary of the extracted link edge chain. -/
theorem strictTopLink_boundary v (hm : ∀ p, v ≤ p → p = v)
    c :
    strictRayChain v (bdry2 (strictOrderCx P) c) =
      bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.2.2 (he ▸ t.2.2.le)
      exact (ne_of_lt t.2.2) (he.trans ht.symm)
    rw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.2.2 = v
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht,
        bdry1, strictOrderCx, smul_sub]
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht]

/-- Genuine cover two-cycles give genuine one-cycles in the link of each maximal apex. -/
theorem strictTopLink_cycle v (hm : ∀ p, v ≤ p → p = v)
    c (hc : bdry2 (strictOrderCx P) c = 0) :
    bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) = 0 := by
  rw [← strictTopLink_boundary v hm, hc, map_zero]

end

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

def strictBelowCongr {a b : P} (h : a = b) : StrictBelow a ≃o StrictBelow b := by
  cases h <;> rfl

namespace IsPosetCover

variable (hf : IsPosetCover f)
include hf

/-- The order in a common lower interval is reflected by an actual covering projection. -/
theorem le_of_le_below {a b v : P} (ha : a ≤ v) (hb : b ≤ v) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hcb, hfc⟩, _⟩ := hf.down b (f a) h
  have hc := hf.down_inj (hcb.trans hb) ha hfc
  exact hc ▸ hcb

def lowerIntervalLift v (q : StrictBelow (f v)) : StrictBelow v := by
  let a := Classical.choose (hf.down v q.1 q.2.le)
  have hs := (Classical.choose_spec (hf.down v q.1 q.2.le)).1
  exact ⟨a, lt_of_le_of_ne hs.1 (by
    grind)⟩

theorem lowerIntervalLift_projection v q :
    f (hf.lowerIntervalLift v q).1 = q.1 :=
  (Classical.choose_spec (hf.down v q.1 q.2.le)).1.2

/-- Genuine lower intervals of a poset cover are isomorphic to their projected intervals. -/
def lowerIntervalOrderIso v : StrictBelow v ≃o StrictBelow (f v) where
  toFun p := ⟨f p.1, hf.strictMono p.2⟩
  invFun := hf.lowerIntervalLift v
  left_inv p := Subtype.ext (hf.down_inj (hf.lowerIntervalLift v _).2.le p.2.le
    (hf.lowerIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.lowerIntervalLift_projection v q)
  map_rel_iff' {a b} := ⟨fun h => hf.le_of_le_below a.2.le b.2.le h, fun h => hf.mono h⟩

end IsPosetCover

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

/-! A punctured lower link stays in the sheet of its specified lifted top cell. -/

def puncturedLowerOrderIso v a :
    {p : P // p < v ∧ f p ≠ a} ≃o {q : Q // q < f v ∧ q ≠ a} where
  toFun p := ⟨f p.1, hf.strictMono p.2.1, p.2.2⟩
  invFun q := ⟨(hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).1,
    (hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).2, by
      rw [hf.lowerIntervalLift_projection]
      exact q.2.2⟩
  left_inv p := Subtype.ext (hf.down_inj
    (hf.lowerIntervalLift v ⟨f p.1, hf.strictMono p.2.1⟩).2.le p.2.1.le
    (hf.lowerIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.lowerIntervalLift_projection v _)
  map_rel_iff' {a b} :=
    ⟨fun h => hf.le_of_le_below a.2.1.le b.2.1.le h, fun h => hf.mono h⟩

/-- Unlike the full inverse image, this interval cover is one fixed sheet. -/
theorem puncturedLower_isPosetCover v a :
    IsPosetCover fun p : {p : P // p < v ∧ f p ≠ a} =>
      (⟨f p.1, hf.strictMono p.2.1, p.2.2⟩ : {q : Q // q < f v ∧ q ≠ a}) := by
  let hi : IsPosetCover (id : {p : P // p < v ∧ f p ≠ a} → _) :=
    ⟨monotone_id, Function.surjective_id,
      fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩,
      fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩⟩
  exact hi.postcompose_orderIso (hf.puncturedLowerOrderIso v a)

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P]

/-- The actual triangle over an actual edge in the strict lower interval. -/
def strictConeTriangle (v : P) (e : StrictOrdEdge (StrictBelow v)) : StrictOrdTri P :=
  ⟨(e.1.1.val, e.1.2.val, v), e.2, e.1.2.property⟩

/-- Extracting a link preserves each genuine cone-triangle coefficient. -/
theorem strictTopLinkChain_apply (v : P) c
    e :
    strictTopLinkChain v c e = c (strictConeTriangle v e) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rcases t with ⟨⟨a, b, z⟩, hab, hbz⟩
    rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
    by_cases ht : z = v <;> simp_all [strictTopLinkChain, strictTopLinkTriangle, strictConeTriangle, Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictBelow, Subtype.mk.injEq, Prod.mk.injEq]

theorem strictOrderCxMap_onE_injective {Q : Type u} [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (strictOrderCxMap f hf).onE := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · apply hi
    exact congrArg (fun t : StrictOrdEdge Q => t.1.1) h
  · apply hi
    exact congrArg (fun t : StrictOrdEdge Q => t.1.2) h

/-- An actual injective strict cellular map preserves its edge coefficients. -/
theorem strictOrderCxMap_chain1_apply {Q : Type u} [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f)
    c e :
    chain1 (strictOrderCxMap f hf) c ((strictOrderCxMap f hf).onE e) = c e := Finsupp.mapDomain_apply_of_injective (strictOrderCxMap_onE_injective f hf hi) c e

/-- An actual order isomorphism induces an equivalence of actual strict edges. -/
def strictOrderEdgeEquiv {Q : Type u} [PartialOrder Q] (e : P ≃o Q) :
    StrictOrdEdge P ≃ StrictOrdEdge Q where
  toFun := (strictOrderCxMap e e.strictMono).onE
  invFun := (strictOrderCxMap e.symm e.symm.strictMono).onE
  left_inv x := by
    simp [strictOrderCxMap]
  right_inv x := by
    simp [strictOrderCxMap]

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

def RelatorCircle := {x : TCirc w // x.1 = j ∧ x.2.1 < (w j).length}

instance : PartialOrder (RelatorCircle w j) := Subtype.partialOrder _

def relatorCircleToBelow (x : RelatorCircle w j) : StrictBelow (apexOf w j) :=
  ⟨iCirc w x.1, (presPos_lt_apex_iff w j _).mpr
    ⟨x.1.2.1, x.1.2.2, x.2.2, by
      rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
      change j' = j at hj
      subst j'
      rfl⟩⟩

theorem relatorCircleToBelow_injective : Function.Injective (relatorCircleToBelow w j) := by
  intro a b h
  apply Subtype.ext
  exact Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h))

theorem relatorCircleToBelow_surjective : Function.Surjective (relatorCircleToBelow w j) := by
  intro p
  obtain ⟨k, t, hk, he⟩ := (presPos_lt_apex_iff w j p.1).mp p.2
  refine ⟨⟨TCirc.pt w j k t, rfl, hk⟩, ?_⟩
  exact Subtype.ext he.symm

/-- The actual lower interval of a relator apex is its valid attaching circle. -/
def relatorCircleOrderIso : RelatorCircle w j ≃o StrictBelow (apexOf w j) where
  toEquiv := Equiv.ofBijective (relatorCircleToBelow w j)
    ⟨relatorCircleToBelow_injective w j, relatorCircleToBelow_surjective w j⟩
  map_rel_iff' := by
    intro a b
    change iCirc w a.1 ≤ iCirc w b.1 ↔ a.1 ≤ b.1
    rfl

theorem tCirc_strict_of_lt_relation {x y : TCirc w} (h : TCirc.lt w x y) : x < y := by
  apply lt_of_le_of_ne (show x ≤ y from Or.inr h)
  intro he
  have hl := TCirc.lt_left_tag w h
  have hr := TCirc.lt_right_tag w h
  grind

def relatorCirclePoint (k : Fin (w j).length) (s : CPos) : RelatorCircle w j :=
  ⟨TCirc.pt w j k s, rfl, k.isLt⟩

def relatorCircleNext (k : Fin (w j).length) : Fin (w j).length :=
  ⟨TCirc.csucc w j k, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def relatorCircleEdge0 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cor, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

def relatorCircleEdge1 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩

def relatorCircleEdge2 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdge3 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor,
      relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdgeForget (e : StrictOrdEdge (RelatorCircle w j)) : StrictOrdEdge (TCirc w) :=
  ⟨(e.1.1.1, e.1.2.1), e.2⟩

theorem relatorCircleEdgeForget_injective : Function.Injective (relatorCircleEdgeForget w j) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e : StrictOrdEdge (TCirc w) => e.1.1) h
  · exact congrArg (fun e : StrictOrdEdge (TCirc w) => e.1.2) h

/-- The four explicit incidences exhaust the actual valid attaching-circle edges. -/
theorem relatorCircle_edge_cases e :
    ∃ k : Fin (w j).length, e = relatorCircleEdge0 w j k ∨
      e = relatorCircleEdge1 w j k ∨ e = relatorCircleEdge2 w j k ∨
      e = relatorCircleEdge3 w j k := by
  let e' := relatorCircleEdgeForget w j e
  obtain ⟨j', k, hk, he⟩ := tCirc_strict_edge_cases w e'
  have hj' : e'.1.2.1 = j' := by
    aesop
  have hj := hj'.symm.trans e.1.2.2.1
  rw [hj] at hk he
  refine ⟨⟨k, hk⟩, ?_⟩
  rcases he with he | he | he | he
  · left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; right
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P]

/-! The actual upper link of a minimal vertex, including relative boundaries.

This is the bottom-vertex counterpart of `StrictTopLinkChains`.  In particular,
the two-chain need not be a cycle: its boundary only has to vanish on edges
starting at the selected vertex. -/

def StrictAbove v := {p : P // v < p}

instance (v : P) : PartialOrder (StrictAbove v) := Subtype.partialOrder _

def strictSourceRayEdge (v : P) (e : StrictOrdEdge P) :
    StrictAbove v →₀ ℤ := if h : e.1.1 = v then Finsupp.single ⟨e.1.2, h ▸ e.2⟩ 1 else 0

def strictSourceRayChain (v : P) :=
  Finsupp.linearCombination ℤ (strictSourceRayEdge v)

def strictBottomLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictAbove v) →₀ ℤ := if h : t.1.1 = v then Finsupp.single
    ⟨(⟨t.1.2.1, h ▸ t.2.1⟩, ⟨t.1.2.2, h ▸ t.2.1.trans t.2.2⟩), t.2.2⟩ 1 else 0

def strictBottomLinkChain (v : P) :=
  Finsupp.linearCombination ℤ (strictBottomLinkTriangle v)

def strictBottomConeTriangle (v : P) (e : StrictOrdEdge (StrictAbove v)) :
    StrictOrdTri P :=
  ⟨(v, e.1.1.val, e.1.2.val), e.1.1.property, e.2⟩

theorem strictBottomLinkChain_apply (v : P) c
    e :
    strictBottomLinkChain v c e = c (strictBottomConeTriangle v e) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    rcases t with ⟨⟨z, a, b⟩, hza, hab⟩
    rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
    by_cases ht : z = v <;> simp_all [strictBottomLinkChain, strictBottomLinkTriangle, strictBottomConeTriangle, Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictAbove, Subtype.mk.injEq, Prod.mk.injEq]

theorem strictSourceRayChain_apply (v : P) c
    x :
    strictSourceRayChain v c x = c ⟨(v, x.val), x.property⟩ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    rcases x with ⟨x, hx⟩
    by_cases ha : a = v <;> simp_all [strictSourceRayChain, strictSourceRayEdge, Finsupp.single_apply, StrictOrdEdge, StrictAbove, Subtype.mk.injEq, Prod.mk.injEq]

/-- At a minimal vertex the extracted upper link has the negative source-ray
boundary.  This identity applies to every finite chain, including relative chains. -/
theorem strictBottomLink_boundary v (hm : ∀ p, p ≤ v → p = v)
    c :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) =
      -strictSourceRayChain v (bdry2 (strictOrderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, neg_add]
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.1 (he ▸ t.2.1.le)
      exact (ne_of_lt t.2.1) (ht.trans he.symm)
    erw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.1 = v
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht, bdry1, strictOrderCx, smul_sub,
        neg_sub]
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht]

/-- Only source-edge boundary vanishing is used; no absolute cycle premise is
introduced when extracting the link of a relative two-chain. -/
theorem strictBottomLink_relative_cycle v (hm : ∀ p, p ≤ v → p = v)
    c
    (hc : ∀ e : StrictOrdEdge P, e.1.1 = v → bdry2 (strictOrderCx P) c e = 0) :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) = 0 := by
  erw [strictBottomLink_boundary v hm]
  have hz : strictSourceRayChain v (bdry2 (strictOrderCx P) c) = 0 := by
    ext x
    erw [strictSourceRayChain_apply]
    exact hc _ rfl
  erw [hz, neg_zero]

namespace IsPosetCover

variable {Q : Type u} [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

include hf in
theorem upperInterval_le_reflect {a b v : P} (ha : v ≤ a) (hb : v ≤ b)
    (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a (f b) h
  have hc := hf.up_inj (ha.trans hac) hb hfc
  exact hc ▸ hac

def upperIntervalLift v (q : StrictAbove (f v)) :
    StrictAbove v := by
  let a := Classical.choose (hf.up v q.1 q.2.le)
  have hs := (Classical.choose_spec (hf.up v q.1 q.2.le)).1
  exact ⟨a, lt_of_le_of_ne hs.1 (by
    grind)⟩

theorem upperIntervalLift_projection v q :
    f (hf.upperIntervalLift v q).1 = q.1 :=
  (Classical.choose_spec (hf.up v q.1 q.2.le)).1.2

/-- An actual cover identifies each upper link with the actual upper link in
the base.  Distinct pole lifts are not identified by this construction. -/
def upperIntervalOrderIso v :
    StrictAbove v ≃o StrictAbove (f v) where
  toFun p := ⟨f p.1, hf.strictMono p.2⟩
  invFun := hf.upperIntervalLift v
  left_inv p := Subtype.ext (hf.up_inj (hf.upperIntervalLift v _).2.le p.2.le
    (hf.upperIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.upperIntervalLift_projection v q)
  map_rel_iff' {a b} := ⟨fun h => upperInterval_le_reflect hf a.2.le b.2.le h,
    fun h => hf.mono h⟩

end IsPosetCover

def strictAboveCongr {a b : P} (h : a = b) : StrictAbove a ≃o StrictAbove b := by
  cases h <;> rfl

theorem strictAboveCongr_val {a b : P} (h : a = b) x :
    (strictAboveCongr h x).val = x.val := by
  cases h
  rfl

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb

section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

theorem presPos_apex_maximal j p (hp : apexOf w j ≤ p) :
    p = apexOf w j := by
  cases p with
  | inl p => exact hp.elim
  | inr k => exact congrArg Sum.inr hp.symm

theorem presCover_apex_maximal f (hf : IsPosetCover f)
    (v : P) j (hv : f v = apexOf w j) : ∀ p, v ≤ p → p = v := by
  intro p hp
  have hfp := hf.mono hp
  rw [hv] at hfp
  have he := presPos_apex_maximal w j (f p) hfp
  exact hf.up_inj hp (le_refl v) (he.trans hv.symm)

/-- The actual coefficients around every lifted relator apex form a genuine link one-cycle. -/
theorem presCover_cone_link_cycle f (hf : IsPosetCover f)
    v j (hv : f v = apexOf w j)
    c (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) = 0 :=
  strictTopLink_cycle v (presCover_apex_maximal w f hf v j hv) c hc

end

section
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

theorem relatorCircle_boundary_left
    c k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgL) =
        c (relatorCircleEdge0 w j k) + c (relatorCircleEdge1 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_mid
    c k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cmid) =
        -c (relatorCircleEdge1 w j k) - c (relatorCircleEdge2 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_right
    c k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgR) =
        c (relatorCircleEdge2 w j k) + c (relatorCircleEdge3 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    all_goals
      grind

theorem relatorCircleNext_injective : Function.Injective (relatorCircleNext w j) := by
  intro k l he
  have he' := congrArg Fin.val he
  change (k.val + 1) % (w j).length = (l.val + 1) % (w j).length at he'
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  by_cases hks : k.val + 1 < (w j).length <;>
    by_cases hls : l.val + 1 < (w j).length
  · simp_all [Nat.mod_eq_of_lt]
  · have hs : l.val + 1 = (w j).length := by omega
    simp_all [Nat.mod_eq_of_lt, Nat.mod_self]
  · have hs : k.val + 1 = (w j).length := by omega
    simp_all [Nat.mod_self, Nat.mod_eq_of_lt]
  · omega

theorem relatorCircle_boundary_corner
    c k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) =
        -c (relatorCircleEdge0 w j (relatorCircleNext w j k)) -
          c (relatorCircleEdge3 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    by_cases h : l = k
    · subst l
      simp
    · have hn : (relatorCircleNext w j l).val ≠ (relatorCircleNext w j k).val := fun he => h (relatorCircleNext_injective w j (Fin.ext he))
      simp [hn]

theorem relatorCircle_cycle_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    k :
    c (relatorCircleEdge1 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge2 w j k) = c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge3 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge0 w j (relatorCircleNext w j k)) =
      c (relatorCircleEdge0 w j k) := by
  have hl := relatorCircle_boundary_left w j c k
  have hm := relatorCircle_boundary_mid w j c k
  have hr := relatorCircle_boundary_right w j c k
  have hk := relatorCircle_boundary_corner w j c k
  rw [hc, Finsupp.zero_apply] at hl hm hr hk
  omega

theorem relatorCircle_successor_invariant_constant
    (a : Fin (w j).length → ℤ)
    (ha : ∀ k, a (relatorCircleNext w j k) = a k)
    hpos k :
    a k = a ⟨0, hpos⟩ := by
  have hi : ∀ n hn, a ⟨n, hn⟩ = a ⟨0, hpos⟩ := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hp : n < (w j).length := by omega
      have hs : relatorCircleNext w j ⟨n, hp⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      grind
  exact hi k.val k.isLt

theorem relatorCircle_cycle_coefficient_constant
    c
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    hpos k :
    c (relatorCircleEdge0 w j k) = c (relatorCircleEdge0 w j ⟨0, hpos⟩) := by
  apply relatorCircle_successor_invariant_constant w j
    (fun l => c (relatorCircleEdge0 w j l)) _ hpos k
  intro l
  exact (relatorCircle_cycle_coefficients w j c hc l).2.2.2

theorem relatorCircle_cycle_all_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    hpos k :
    let a := c (relatorCircleEdge0 w j ⟨0, hpos⟩)
    c (relatorCircleEdge0 w j k) = a ∧
    c (relatorCircleEdge1 w j k) = -a ∧
    c (relatorCircleEdge2 w j k) = a ∧
    c (relatorCircleEdge3 w j k) = -a := by
  dsimp only
  have h := relatorCircle_cycle_coefficients w j c hc k
  have h0 := relatorCircle_cycle_coefficient_constant w j c hc hpos k
  omega

/-- Agreement at one genuine circle edge determines an entire one-cycle. -/
theorem relatorCircle_cycle_ext
    (c d : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) d = 0)
    hpos
    (he : c (relatorCircleEdge0 w j ⟨0, hpos⟩) =
      d (relatorCircleEdge0 w j ⟨0, hpos⟩)) : c = d := by
  ext e
  obtain ⟨k, hk⟩ := relatorCircle_edge_cases w j e
  have hck := relatorCircle_cycle_all_coefficients w j c hc hpos k
  have hdk := relatorCircle_cycle_all_coefficients w j d hd hpos k
  grind

end

section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (f : P → PresPos w)
  (hf : IsPosetCover f) (v : P) (j : J) (hv : f v = apexOf w j)

/-- The actual attaching circle is the lower interval of each lifted relator apex. -/
def presCoverConeCircleOrderIso :=
  (hf.lowerIntervalOrderIso v).trans
    ((strictBelowCongr hv).trans (relatorCircleOrderIso w j).symm)

def presCoverConeCircleHom :=
  strictOrderCxMap (presCoverConeCircleOrderIso w f hf v j hv)
    (presCoverConeCircleOrderIso w f hf v j hv).strictMono

def presCoverConeCircleChain c :=
  chain1 (presCoverConeCircleHom w f hf v j hv) (strictTopLinkChain v c)

/-- Actual presentation-cover two-cycles yield actual finite attaching-circle one-cycles. -/
theorem presCoverConeCircleChain_cycle c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j))
      (presCoverConeCircleChain w f hf v j hv c) = 0 := by
  erw [bdry1_chain1, presCover_cone_link_cycle w f hf v j hv c hc, map_zero]

/-- The transported circle coefficient is the coefficient of the genuine lifted triangle. -/
theorem presCoverConeCircleChain_apply c
    e :
    presCoverConeCircleChain w f hf v j hv c
      ((presCoverConeCircleHom w f hf v j hv).onE e) =
        c (strictConeTriangle v e) := (strictOrderCxMap_chain1_apply
    (presCoverConeCircleOrderIso w f hf v j hv)
    (presCoverConeCircleOrderIso w f hf v j hv).strictMono
    (presCoverConeCircleOrderIso w f hf v j hv).injective
    (strictTopLinkChain v c) e).trans (strictTopLinkChain_apply v c e)

/-- One actual coefficient determines all triangles at a lifted relator apex in a two-cycle. -/
theorem presCoverConeTriangles_eq_of_first_coefficient
    (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    hpos
    (he : presCoverConeCircleChain w f hf v j hv c
      (relatorCircleEdge0 w j ⟨0, hpos⟩) =
        presCoverConeCircleChain w f hf v j hv d
          (relatorCircleEdge0 w j ⟨0, hpos⟩))
    e :
    c (strictConeTriangle v e) = d (strictConeTriangle v e) := by
  have hcd := relatorCircle_cycle_ext w j
    (presCoverConeCircleChain w f hf v j hv c)
    (presCoverConeCircleChain w f hf v j hv d)
    (presCoverConeCircleChain_cycle w f hf v j hv c hc)
    (presCoverConeCircleChain_cycle w f hf v j hv d hd) hpos he
  have heq := congrArg
    (fun z => z ((presCoverConeCircleHom w f hf v j hv).onE e)) hcd
  erw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at heq
  exact heq

end

variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

/-- The four signed actual incidence edges for one letter of the attaching circle. -/
def relatorCircleLetterChain (k : Fin (w j).length) :
    StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  Finsupp.single (relatorCircleEdge0 w j k) 1 -
    Finsupp.single (relatorCircleEdge1 w j k) 1 +
    Finsupp.single (relatorCircleEdge2 w j k) 1 -
    Finsupp.single (relatorCircleEdge3 w j k) 1

theorem relatorCircleLetterChain_boundary k :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleLetterChain w j k) =
      Finsupp.single (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) 1 -
      Finsupp.single (relatorCirclePoint w j k CPos.cor) 1 := by
  simp only [relatorCircleLetterChain, map_add, map_sub, Comb.bdry1_single (X := strictOrderCx (RelatorCircle w j)), one_smul]
  simp [strictOrderCx,
    relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3]

/-- The genuine finite attaching-circle fundamental chain. -/
def relatorCircleFundamentalChain :=
  ∑ k : Fin (w j).length, relatorCircleLetterChain w j k

theorem relatorCircleLetterChain_edge0 l k :
    relatorCircleLetterChain w j l (relatorCircleEdge0 w j k) = if l = k then 1 else 0 := by
  by_cases h : l = k
  · simp_all [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt, RelatorCircle, StrictOrdEdge, TCirc]
  · have hv := fun he => h (Fin.ext he)
    simp_all [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircleFundamentalChain_cycle :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleFundamentalChain w j) = 0 := by
  rw [relatorCircleFundamentalChain, map_sum]
  simp_rw [relatorCircleLetterChain_boundary]
  rw [Finset.sum_sub_distrib]
  let e := Equiv.ofBijective
    (relatorCircleNext w j) ⟨relatorCircleNext_injective w j,
      Finite.surjective_of_injective (relatorCircleNext_injective w j)⟩
  have he := e.sum_comp fun k =>
    Finsupp.single (relatorCirclePoint w j k CPos.cor) (1 : ℤ)
  rw [show (∑ k, Finsupp.single
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) 1) =
      ∑ k, Finsupp.single (relatorCirclePoint w j k CPos.cor) (1 : ℤ) from he, sub_self]

theorem relatorCircleFundamentalChain_edge0 k :
    relatorCircleFundamentalChain w j (relatorCircleEdge0 w j k) = 1 := by
  simp [relatorCircleFundamentalChain, relatorCircleLetterChain_edge0]

/-- Every actual attaching-circle cycle is the corresponding integer multiple of
its genuine fundamental chain. -/
theorem relatorCircle_cycle_eq_smul_fundamental
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    hpos :
    c = c (relatorCircleEdge0 w j ⟨0, hpos⟩) • relatorCircleFundamentalChain w j := by
  refine relatorCircle_cycle_ext w j c _ hc ?_ hpos ?_
  · simp [relatorCircleFundamentalChain_cycle]
  · simp [relatorCircleFundamentalChain_edge0]

end FiniteChains.PresModel

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

section
variable (f : P → Q) (hf : StrictMono f) (c : Q) (hc : ∀ x, f x < c)

/-! Upper cones in the genuine strict simplicial cell model. -/

def strictTopConeEdgeTriangle (e : (strictOrderCx P).E) : (strictOrderCx Q).F :=
  ⟨(f e.1.1, f e.1.2, c), hf e.2, hc _⟩

def strictTopConeEdgeChain : ((strictOrderCx P).E →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1

def strictTopConeRadialEdge (x : P) : (strictOrderCx Q).E := ⟨(f x, c), hc x⟩

def strictTopConeRadialChain : (P →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => Finsupp.single (strictTopConeRadialEdge f c hc x) 1

theorem strictTopConeEdgeTriangle_boundary e :
    bdry2 (strictOrderCx Q) (Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1) =
      Finsupp.single ((strictOrderCxMap f hf).onE e) 1 +
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.2) 1 -
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.1) 1 := by
  simp [bdry2, strictTopConeEdgeTriangle, strictTopConeRadialEdge,
    strictOrderCx, strictOrderCxMap, pathChain]
  abel

theorem strictTopConeEdgeChain_boundary z :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z +
        strictTopConeRadialChain f c hc (bdry1 (strictOrderCx P) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add, map_add]; abel
  | single e n =>
      rw [strictTopConeEdgeChain, Finsupp.linearCombination_single, map_smul,
        strictTopConeEdgeTriangle_boundary]
      change _ = Finsupp.mapDomain (strictOrderCxMap f hf).onE (Finsupp.single e n) + _
      rw [Finsupp.mapDomain_single]
      simp [strictTopConeRadialChain, bdry1, smul_add, smul_sub]
      abel

/-- Every mapped strict edge cycle has an explicit nondegenerate upper-cone filling. -/
theorem strictTopConeEdgeChain_cycle_boundary z
    (hz : bdry1 (strictOrderCx P) z = 0) :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z := by
  simp_all [strictTopConeEdgeChain_boundary]

/-- Every triangle of the upper fan ends at its actual cone vertex. -/
theorem strictTopConeEdgeChain_eq_zero_off_top z
    t (ht : t.1.2.2 ≠ c) :
    strictTopConeEdgeChain f hf c hc z t = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all
  | single e n =>
      have hne : strictTopConeEdgeTriangle f hf c hc e ≠ t := fun h => ht (congrArg (fun a : (strictOrderCx Q).F => a.1.2.2) h).symm
      simp_all [strictTopConeEdgeChain]

/-! Genuine strict tetrahedron fans, with their alternating boundary. -/

def strictTopConeTriangleTetrahedron (t : (strictOrderCx P).F) : StrictOrdTet Q :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2, c), hf t.2.1, hf t.2.2, hc _⟩

def strictTopConeTriangleChain :=
  Finsupp.lmapDomain ℤ ℤ (strictTopConeTriangleTetrahedron f hf c hc)

/-- The sign of the upper cone is fixed by the actual alternating tetrahedron boundary. -/
theorem strictTopConeTriangleTetrahedron_boundary t :
    strictOrdTetBoundary (strictTopConeTriangleTetrahedron f hf c hc t) =
      strictTopConeEdgeChain f hf c hc (bdry2 (strictOrderCx P) (Finsupp.single t 1)) -
        Finsupp.single ((strictOrderCxMap f hf).onF t) 1 := by
  rw [bdry2_single]
  simp only [one_smul]
  simp only [pathChain, strictOrderCx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp [map_add, map_neg, Finsupp.linearCombination_single, strictOrdTetBoundary, strictTopConeTriangleTetrahedron, strictTopConeEdgeChain, strictTopConeEdgeTriangle,
    bdry2, strictOrderCx, strictOrderCxMap, pathChain]
  erw [map_add, map_add, map_neg]
  erw [Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  abel

theorem strictTopConeTriangleChain_boundary z :
    strictOrdBoundary3 (strictTopConeTriangleChain f hf c hc z) =
      strictTopConeEdgeChain f hf c hc (bdry2 (strictOrderCx P) z) - chain2 (strictOrderCxMap f hf) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add, map_add]; abel
  | single t n =>
      change strictOrdBoundary3 (Finsupp.mapDomain (strictTopConeTriangleTetrahedron f hf c hc)
        (Finsupp.single t n)) = _
      rw [Finsupp.mapDomain_single, strictOrdBoundary3, Finsupp.linearCombination_single,
        strictTopConeTriangleTetrahedron_boundary, smul_sub]
      change _ = _ - Finsupp.mapDomain (strictOrderCxMap f hf).onF (Finsupp.single t n)
      rw [Finsupp.mapDomain_single]
      simp [bdry2]

variable (hfi : Function.Injective f)

/-! The genuine strict cone maps preserve all finite-chain coefficients. -/

include hfi in
theorem strictTopConeEdgeTriangle_injective :
    Function.Injective (strictTopConeEdgeTriangle f hf c hc) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · exact hfi (congrArg (fun t : (strictOrderCx Q).F => t.1.1) h)
  · exact hfi (congrArg (fun t : (strictOrderCx Q).F => t.1.2.1) h)

theorem strictTopConeEdgeChain_eq_mapDomain z :
    strictTopConeEdgeChain f hf c hc z =
      Finsupp.mapDomain (strictTopConeEdgeTriangle f hf c hc) z := by
  induction z using Finsupp.induction_linear <;> simp_all [map_add, Finsupp.mapDomain_add, strictTopConeEdgeChain]

include hfi

theorem strictTopConeEdgeChain_injective :
    Function.Injective (strictTopConeEdgeChain f hf c hc) := by
  intro z w h
  rw [strictTopConeEdgeChain_eq_mapDomain, strictTopConeEdgeChain_eq_mapDomain] at h
  exact Finsupp.mapDomain_injective (strictTopConeEdgeTriangle_injective f hf c hc hfi) h

theorem strictTopConeTriangleTetrahedron_injective :
    Function.Injective (strictTopConeTriangleTetrahedron f hf c hc) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact hfi (congrArg (fun a : StrictOrdTet Q => a.1.1) h)
  · apply Prod.ext
    · exact hfi (congrArg (fun a : StrictOrdTet Q => a.1.2.1) h)
    · exact hfi (congrArg (fun a : StrictOrdTet Q => a.1.2.2.1) h)

end

/-! Vanishing of an actual top-cone internal boundary reflects lower-interval two-cycles. -/

theorem strictTopConeEdgeChain_filter_top (f : P → Q) hf
    c hc z :
    (strictTopConeEdgeChain f hf c hc z).filter
      fun t : (strictOrderCx Q).F => t.1.2.2 = c = strictTopConeEdgeChain f hf c hc z := by
  apply (Finsupp.filter_eq_self_iff ..).mpr
  intro t ht
  by_contra htop
  exact ht (strictTopConeEdgeChain_eq_zero_off_top f hf c hc z t htop)

theorem strictLowerChain_filter_top c z :
    (chain2 (strictLowerIncl c) z).filter
      fun t : (strictOrderCx P).F => t.1.2.2 = c = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add z w hz hw => simp_all
  | single t n =>
      change (Finsupp.mapDomain (strictLowerIncl c).onF (Finsupp.single t n)).filter _ = 0
      erw [Finsupp.mapDomain_single]
      apply Finsupp.filter_single_of_neg <;> exact t.1.2.2.2.ne

/-- An actual tetrahedral fan has zero internal top boundary only if its base is a two-cycle. -/
theorem strictLowerCone_internal_boundary_reflects_cycle c
    z
    (hz : (strictOrdBoundary3
      (strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z)).filter
          fun t : (strictOrderCx P).F => t.1.2.2 = c = 0) :
    bdry2 (strictOrderCx (Set.Iio c)) z = 0 := by
  have hzero := strictLowerChain_filter_top c z
  simp only [strictLowerIncl] at hzero
  erw [strictTopConeTriangleChain_boundary, Finsupp.filter_sub,
    strictTopConeEdgeChain_filter_top, hzero, sub_zero] at hz
  apply strictTopConeEdgeChain_injective Subtype.val (fun _ _ h => h) c
    (fun x : Set.Iio c => x.2) Subtype.val_injective
  rwa [map_zero]

/-- Every genuine tetrahedron chain with this top vertex is the cone of an actual interval chain. -/
theorem exists_strictLowerConeChain (c : P) y
    (hy : ∀ t ∈ y.support, t.1.2.2.2 = c) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y := by
  let f := strictTopConeTriangleTetrahedron Subtype.val (fun _ _ h => h) c
    fun x : Set.Iio c => x.2
  have hf : Function.Injective f := strictTopConeTriangleTetrahedron_injective _ _ _ _
    Subtype.val_injective
  refine ⟨y.comapDomain f hf.injOn, ?_⟩
  change Finsupp.mapDomain f (y.comapDomain f hf.injOn) = y
  apply Finsupp.mapDomain_comapDomain _ hf
  intro t ht
  have he := hy t ht
  obtain ⟨⟨a, b, d, e⟩, hab, hbd, hde⟩ := t
  change e = c at he
  subst e
  refine ⟨⟨(⟨a, hab.trans (hbd.trans hde)⟩, ⟨b, hbd.trans hde⟩, ⟨d, hde⟩), hab, hbd⟩, ?_⟩
  rfl

/-- A top-supported tetrahedron chain without internal boundary has an actual lower two-cycle. -/
theorem exists_strictLowerConeCycle c y
    (hy : ∀ t ∈ y.support, t.1.2.2.2 = c)
    (hint : (strictOrdBoundary3 y).filter
      fun t : (strictOrderCx P).F => t.1.2.2 = c = 0) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      bdry2 (strictOrderCx (Set.Iio c)) z = 0 ∧
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y := by
  obtain ⟨z, hz⟩ := exists_strictLowerConeChain c y hy
  refine ⟨z, strictLowerCone_internal_boundary_reflects_cycle c z ?_, hz⟩
  rwa [hz]

end FiniteChains.Comb

namespace FiniteChains.PresModel

open Comb

section
variable {α : Type u}

def roseBaseEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.base, Rose.edg i b), lt_of_le_of_ne (Rose.base_le_edg i b) (by simp_all)⟩

def roseMidEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.mid i, Rose.edg i b), lt_of_le_of_ne (Rose.mid_le_edg i b) (by simp_all)⟩

/-- The actual strict rose edges are exactly the two half-incidences for each generator end. -/
theorem rose_strict_edge_cases (e : StrictOrdEdge (Rose α)) :
    ∃ i b, e = roseBaseEdge i b ∨ e = roseMidEdge i b := by
  rcases e with ⟨⟨a, b⟩, h⟩
  have hl := h.le
  have hn := h.ne
  change Rose.le a b at hl
  cases a with
  | base =>
    cases b with
    | base => exact (hn rfl).elim
    | mid i => exact hl.elim
    | edg i b => exact ⟨i, b, Or.inl (Subtype.ext rfl)⟩
  | mid i =>
    cases b with
    | base => exact hl.elim
    | mid k =>
      change i = k at hl
      subst k
      exact (hn rfl).elim
    | edg k b =>
      change i = k at hl
      subst k
      exact ⟨i, b, Or.inr (Subtype.ext rfl)⟩
  | edg i s =>
    cases b with
    | base => exact hl.elim
    | mid k => exact hl.elim
    | edg k c =>
      change i = k ∧ s = c at hl
      rcases hl with ⟨rfl, rfl⟩
      exact (hn rfl).elim

end

section
variable {α P : Type u} [PartialOrder P] (f : P → Rose α) (hf : IsPosetCover f)

/-- Actual incidence edges over the positive selected half of each rose generator. -/
def roseCoverGeneratorEdges :=
  {e | ∃ i, (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true}

/-- Restrict the actual finite chain to its selected generator incidences. -/
def roseCoverGeneratorCoordinates :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (roseCoverGeneratorEdges f hf →₀ ℤ) :=
  Finsupp.lsubtypeDomain (roseCoverGeneratorEdges f hf)

/-- Actual lifted midpoint vertices, with their actual generator label. -/
def roseCoverMidpoints := {p : P × α // f p.1 = Rose.mid p.2}

/-- The actual positive selected incidence leaving a lifted midpoint. -/
def roseCoverMidpointEdge (p : roseCoverMidpoints f) :
    roseCoverGeneratorEdges f hf :=
  ⟨hf.strictEdgeLiftFrom (roseMidEdge p.val.2 true) p.val.1 p.property,
    p.val.2, hf.strictEdgeLiftFrom_projection ..⟩

theorem roseCoverMidpointEdge_injective : Function.Injective (roseCoverMidpointEdge f hf) := by
  intro p q h
  have he := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun e : StrictOrdEdge P => e.val.1) he
  · have hp := congrArg (strictOrderCxMap f hf.strictMono).onE he
    change (strictOrderCxMap f hf.strictMono).onE
      (hf.strictEdgeLiftFrom (roseMidEdge p.val.2 true) p.val.1 p.property) =
      (strictOrderCxMap f hf.strictMono).onE
        (hf.strictEdgeLiftFrom (roseMidEdge q.val.2 true) q.val.1 q.property) at hp
    rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
    exact Rose.mid.inj (congrArg (fun e : StrictOrdEdge (Rose α) => e.val.1) hp)

theorem roseCoverMidpointEdge_surjective : Function.Surjective (roseCoverMidpointEdge f hf) := by
  rintro ⟨e, i, he⟩
  have hv :=
    congrArg (fun r : StrictOrdEdge (Rose α) => r.val.1) he
  refine ⟨⟨(e.val.1, i), hv⟩, ?_⟩
  apply Subtype.ext
  exact (hf.strictEdgeLiftFrom_unique (roseMidEdge i true) e.val.1 hv e he rfl).symm

/-- A proved equivalence between actual midpoint vertices and selected actual incidence edges. -/
def roseCoverMidpointEdgeEquiv :=
  Equiv.ofBijective (roseCoverMidpointEdge f hf)
    ⟨roseCoverMidpointEdge_injective f hf, roseCoverMidpointEdge_surjective f hf⟩

/-- The actual incidence from a lifted midpoint to its chosen end. -/
def roseCoverMidpointEndEdge (p : roseCoverMidpoints f) b := hf.strictEdgeLiftFrom (roseMidEdge p.val.2 b) p.val.1 p.property

/-- The actual incidence from a lifted base vertex to the same lifted end. -/
def roseCoverMidpointBaseEdge (p : roseCoverMidpoints f) b := hf.strictEdgeLiftTo (roseBaseEdge p.val.2 b)
      (roseCoverMidpointEndEdge f hf p b).val.2
      (congrArg (fun e : StrictOrdEdge (Rose α) => e.val.2)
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
  rw [bdry1_single, bdry1_single,
    bdry1_single, bdry1_single]
  simp only [one_smul]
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
        ((congrArg (strictOrderCxMap f hf.strictMono).onE he).trans hi)
    have hs := congrArg (fun r : StrictOrdEdge (Rose α) => r.val.1) hp
    cases hs
  have hm : roseCoverMidpointEndEdge f hf p false ≠ e.val := by
    intro he
    have hp := (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 false)
      p.val.1 p.property).symm.trans
        ((congrArg (strictOrderCxMap f hf.strictMono).onE he).trans hi)
    have ht := congrArg (fun r : StrictOrdEdge (Rose α) => r.val.2) hp
    exact Bool.noConfusion (Rose.edg.inj ht).2
  change (roseCoverGeneratorChain f hf p) e.val =
    (Finsupp.single (roseCoverMidpointEdge f hf p) 1) e
  unfold roseCoverGeneratorChain
  simp only [Finsupp.sub_apply, Finsupp.add_apply]
  rw [Finsupp.single_eq_of_ne (Ne.symm (hn false)), Finsupp.single_eq_of_ne (Ne.symm hm),
    Finsupp.single_eq_of_ne (Ne.symm (hn true))]
  simp only [sub_zero, zero_add]
  have heq : (roseCoverMidpointEndEdge f hf p true = e.val) ↔
      (roseCoverMidpointEdge f hf p = e) := by
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  simp only [Finsupp.single_apply, heq]

end

variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J) (f : P → Rose α)
  (hf : IsPosetCover f) (m : RelatorCircle w j → P) (hm : StrictMono m)
  (hp : ∀ x, f (m x) = aFun w x.val)

/-- The actual lifted midpoint belonging to a specified actual attaching letter. -/
def roseCoverLetterMidpoint (k : Fin (w j).length) a
    (ha : (w j)[k.val]? = some a) : roseCoverMidpoints f :=
  ⟨(m (relatorCirclePoint w j k CPos.cmid), a.1),
    (hp _).trans (aFun_pt_cmid_of_get w ha)⟩

/-- Each actual lifted letter chain is the appropriately signed genuine generator chain. -/
theorem roseCoverLetterChain_map k a
    ha :
    chain1 (strictOrderCxMap m hm) (relatorCircleLetterChain w j k) =
      (if a.2 then 1 else -1) •
        roseCoverGeneratorChain f hf (roseCoverLetterMidpoint w j f m hp k a ha) := by
  let p := roseCoverLetterMidpoint w j f m hp k a ha
  let M := strictOrderCxMap m hm
  have h1 : M.onE (relatorCircleEdge1 w j k) = roseCoverMidpointEndEdge f hf p (!a.2) := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w ha))
        ((hp _).trans (aFun_pt_cedgL_of_get w ha))
    · rfl
  have h2 : M.onE (relatorCircleEdge2 w j k) = roseCoverMidpointEndEdge f hf p a.2 := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w ha))
        ((hp _).trans (aFun_pt_cedgR_of_get w ha))
    · rfl
  have h0 : M.onE (relatorCircleEdge0 w j k) = roseCoverMidpointBaseEdge f hf p (!a.2) := by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j k.val))
        ((hp _).trans (aFun_pt_cedgL_of_get w ha))
    · simpa only [M, strictOrderCxMap, relatorCircleEdge0, relatorCircleEdge1] using
        congrArg (fun e : StrictOrdEdge P => e.val.2) h1
  have h3 : M.onE (relatorCircleEdge3 w j k) = roseCoverMidpointBaseEdge f hf p a.2 := by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j (relatorCircleNext w j k).val))
        ((hp _).trans (aFun_pt_cedgR_of_get w ha))
    · simpa only [M, strictOrderCxMap, relatorCircleEdge2, relatorCircleEdge3] using
        congrArg (fun e : StrictOrdEdge P => e.val.2) h2
  change chain1 M (relatorCircleLetterChain w j k) = _
  unfold relatorCircleLetterChain
  erw [map_sub, map_add, map_sub]
  change Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) +
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) = _
  erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, h0, h1, h2, h3]
  change _ = (if a.2 then 1 else -1) • roseCoverGeneratorChain f hf p
  cases hb : a.2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, one_smul, neg_smul, roseCoverGeneratorChain]; abel

/-- The genuine lifted attaching-circle chain is the signed sum of its actual generator chains. -/
theorem roseCoverFundamentalChain_map :
    chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then 1 else -1) •
          roseCoverGeneratorChain f hf
            (roseCoverLetterMidpoint w j f m hp k ((w j)[k.val])
              (List.getElem?_eq_getElem k.isLt)) := by
  erw [relatorCircleFundamentalChain, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact roseCoverLetterChain_map w j f hf m hm hp k _ (List.getElem?_eq_getElem k.isLt)

/-- The actual generator coefficients of the attaching circle are the signed sum of its lifted letters. -/
theorem roseCoverFundamentalChain_coordinates :
    roseCoverGeneratorCoordinates f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then 1 else -1) •
          Finsupp.single (roseCoverMidpointEdge f hf
            (roseCoverLetterMidpoint w j f m hp k ((w j)[k.val])
              (List.getElem?_eq_getElem k.isLt))) 1 := by
  erw [roseCoverFundamentalChain_map w j f hf m hm hp, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_smul, roseCoverGeneratorChain_coordinates]

end FiniteChains.PresModel
