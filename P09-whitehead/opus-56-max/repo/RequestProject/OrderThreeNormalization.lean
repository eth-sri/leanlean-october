module

public import RequestProject.StrictOrderComplex
public import RequestProject.FreshLoopTreeStrictness

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
open CategoryTheory Simplicial

/-- The actual Mathlib nerve of a bounded ranked poset has the asserted dimension. -/
theorem orderNerve_hasDimensionLE {P : Type u} [PartialOrder P]
    (rank : P → ℕ) (hrank : StrictMono rank) (d : ℕ) (hbound : ∀ p, rank p ≤ d) :
    (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  have h := (by
    let g : _ → Fin _ := fun i => ⟨rank (s.obj i), Nat.lt_succ_of_le (hbound _)⟩
    have hcard := Fintype.card_le_of_injective g (by
      intro i j hij
      apply (hrank.comp ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs)).injective
      grind)
    simp_all : n ≤ d)
  omega

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Degree-three normalization of the full weak order nerve. -/
variable {P : Type u} [PartialOrder P]

def StrictOrdTet (P : Type u) [PartialOrder P] :=
  {t : P × P × P × P // t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2}

def strictOrdTetBoundary (t : StrictOrdTet P) : StrictOrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def strictOrdBoundary3 : (StrictOrdTet P →₀ ℤ) →ₗ[ℤ]
    StrictOrdTri P →₀ ℤ := Finsupp.linearCombination ℤ strictOrdTetBoundary

def normalizeOrdTetrahedron (t : OrdTet P) : StrictOrdTet P →₀ ℤ := by
  classical
  exact if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2.1 ∧ t.1.2.2.1 < t.1.2.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    StrictOrdTet P →₀ ℤ := Finsupp.linearCombination ℤ normalizeOrdTetrahedron

/-- Repeated-vertex tetrahedra normalize compatibly with every boundary face. -/
theorem normalizeOrdTetBoundary (t : OrdTet P) :
    normalizeOrdChain2 (ordTetBoundary t) =
      strictOrdBoundary3 (normalizeOrdTetrahedron t) := by
  classical
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases he1 : a = b
  · subst b
    simp [ordTetBoundary, normalizeOrdTriangle,
      normalizeOrdTetrahedron]
  · by_cases he2 : b = c
    · subst c
      simp [ordTetBoundary, normalizeOrdTriangle,
        normalizeOrdTetrahedron]
    · by_cases he3 : c = d
      · subst d
        simp [ordTetBoundary, normalizeOrdTriangle,
          normalizeOrdTetrahedron]
      · have hbc'  := lt_of_le_of_ne hbc he2
        have hcd'  := lt_of_le_of_ne hcd he3
        simp [ordTetBoundary, normalizeOrdTriangle,
          normalizeOrdTetrahedron, strictOrdBoundary3, strictOrdTetBoundary,
          lt_of_le_of_ne hab he1, hbc', hcd', (lt_of_le_of_ne hab he1).trans hbc', hbc'.trans hcd']

/-- Normalization commutes with the full three-boundary on arbitrary finite chains. -/
theorem normalizeOrdChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 c) = strictOrdBoundary3 (normalizeOrdChain3 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        normalizeOrdTetBoundary, normalizeOrdChain3, Finsupp.linearCombination_single,
        map_smul]

/-! Actual finite three-chains for downward order homotopies on two-cycles. -/
def downwardOrdTriangleMap (g : P → P) (hg : Monotone g) : OrdTri P → OrdTri P :=
  fun t => ⟨(g t.1.1, g t.1.2.1, g t.1.2.2), hg t.2.1, hg t.2.2⟩

theorem ordCycle_downward_boundary g hg
    (hgle : ∀ x, g x ≤ x) (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c -
      Finsupp.mapDomain (downwardOrdTriangleMap g hg) c := by
  let p := Nerve.prism g id (ordNerveChain2 c)
  let b := Nerve.lengthProjection 4 p
  refine ⟨decodeOrdNerve3 b, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode (Nerve.lengthProjection_mem_inc _ (Nerve.prism_mem_inc hg monotone_id hgle (ordNerveChain2_mem_inc c))), Nerve.lengthProjection_idempotent _ _, map_sub, (by
    rw [← Nerve.lengthProjection_bdry, (by
    simpa [(ordNerveChain2_cycle_iff c).mpr hc] using Nerve.bdry_prism_add_prism_bdry g id (ordNerveChain2 c) : Nerve.bdry p = _), map_sub, ordNerveChain2_lengthProjection] : Nerve.bdry b = _), ← ordNerveChain2_chain2 g hg, ordNerveChain2_lengthProjection]
  rfl

/-! Normalization preserves the actual vertex tuples in the support of finite chains. -/

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Normalized strict two-chain maps of actual monotone maps. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

def normalizedStrictChain2 (f : P → Q) (hf : Monotone f) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] StrictOrdTri Q →₀ ℤ :=
  normalizeOrdChain2.comp ((chain2 (orderCxMap f hf)).comp (chain2 (strictOrderIncl P)))

/-- Mapping a weak two-chain and then normalizing agrees with first normalizing its
source and applying the actual normalized strict chain map. -/
theorem normalizeOrdChain2_map (f : P → Q) hf (z : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap f hf) z) =
      normalizedStrictChain2 f hf (normalizeOrdChain2 z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single t n =>
      obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := t
      by_cases he1 : a = b
      · simp_all [orderCxMap, normalizeOrdChain2, normalizeOrdTriangle]
      · by_cases he2 : b = c
        · simp_all [orderCxMap, normalizeOrdChain2, normalizeOrdTriangle]
        · have hab' : a < b := lt_of_le_of_ne hab he1
          have hbc' : b < c := lt_of_le_of_ne hbc he2
          have hs : normalizeOrdChain2
              (Finsupp.single ⟨(a, b, c), hab, hbc⟩ n) =
              Finsupp.single ⟨(a, b, c), hab', hbc'⟩ n := by
            simp_all [normalizeOrdTriangle]
          change _ =
            normalizeOrdChain2 (chain2 (orderCxMap f hf) (chain2 _
              _))
          aesop

theorem normalizedStrictChain2_single (f : P → Q) hf
    t n :
    normalizedStrictChain2 f hf (Finsupp.single t n) =
      n • normalizeOrdTriangle ((orderCxMap f hf).onF ((strictOrderIncl P).onF t)) := by
  change normalizeOrdChain2 (Finsupp.mapDomain _
    (Finsupp.mapDomain _ _)) = _
  simp

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Actual strict cycle fillings from a componentwise downward collapse. -/
variable {P : Type u} [PartialOrder P]

theorem normalizedStrictChain2_zero_of_comparable_equal (g : P → P) hg
    (he : ∀ {a b}, a ≤ b → g a = g b) c :
    normalizedStrictChain2 g hg c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => grind
  | single t n =>
    rw [normalizedStrictChain2_single]
    have ht  := he t.2.1.le
    simp_all [normalizeOrdTriangle, orderCxMap, strictOrderIncl]

/-- A downward monotone map that identifies comparable vertices gives genuine finite
strict three-fillings of all strict two-cycles, even when the poset is disconnected. -/
theorem strict_cycle_boundary_of_downward_collapse g (hg : Monotone g)
    (hle : ∀ x, g x ≤ x) (he : ∀ {a b : P}, a ≤ b → g a = g b)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c := by
  let w := chain2 (strictOrderIncl P) c
  obtain ⟨y, hy⟩ := ordCycle_downward_boundary g hg hle w (by
    rw [bdry2_chain2, hc, map_zero])
  have hn : normalizeOrdChain2 w = c := normalizeOrdChain2_inclusion c
  have h := congrArg normalizeOrdChain2 hy
  rw [normalizeOrdChain2_ordBoundary3, map_sub, (by
    change normalizedStrictChain2 g hg c = 0
    grind [normalizedStrictChain2_zero_of_comparable_equal] : normalizeOrdChain2 (Finsupp.mapDomain (downwardOrdTriangleMap g hg) w) = 0)] at h
  grind

/-! Finite strict three-chains witnessing a pointwise order homotopy. -/
theorem strict_cycle_comparable_boundary g h
    hg hh (hgh : ∀ x, g x ≤ h x)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ,
      strictOrdBoundary3 y = normalizedStrictChain2 h hh c -
        normalizedStrictChain2 g hg c := by
  let w := chain2 (strictOrderIncl P) c
  let p := Nerve.prism g h (ordNerveChain2 w)
  let b := Nerve.lengthProjection 4 p
  refine ⟨normalizeOrdChain3 (decodeOrdNerve3 b), ?_⟩
  have hn := congrArg normalizeOrdChain2 (by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode (Nerve.lengthProjection_mem_inc _ (Nerve.prism_mem_inc hg hh hgh (ordNerveChain2_mem_inc w))), Nerve.lengthProjection_idempotent _ _, map_sub, ← Nerve.lengthProjection_bdry, (by
    simpa [(ordNerveChain2_cycle_iff w).mpr (by
    rw [bdry2_chain2, hc, map_zero])] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain2 w) : Nerve.bdry p = _), map_sub,
      ← ordNerveChain2_chain2 h hh, ← ordNerveChain2_chain2 g hg,
      ordNerveChain2_lengthProjection, ordNerveChain2_lengthProjection] : _ =
      _ - chain2 (orderCxMap g hg) w)
  rw [normalizeOrdChain2_ordBoundary3, map_sub] at hn
  exact hn

theorem normalizedStrictChain2_id (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 id monotone_id c = c := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => grind
  | single t n =>
    rw [normalizedStrictChain2_single]
    simp [normalizeOrdTriangle, orderCxMap, strictOrderIncl, t.2.1, t.2.2]

end FiniteChains.Comb
namespace FiniteChains.Comb
variable (P : Type u) [PartialOrder P]

/-- The actual order-nerve three-boundary with codomain its genuine two-cycle module. -/
def ordBoundary3Cycles : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    LinearMap.ker (bdry2 (orderCx P)) :=
  ordBoundary3 (P := P).codRestrict (LinearMap.ker (bdry2 (orderCx P)))
    fun y => bdry2_ordBoundary3 y

/-- Second integral homology of the genuine order nerve, defined by its actual boundaries. -/
abbrev OrderNerveH2 :=
  LinearMap.ker _ ⧸ LinearMap.range (ordBoundary3Cycles P)

/-- The actual homology class of an actual finite order-nerve two-cycle. -/
def orderNerveH2Class (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) : OrderNerveH2 P :=
  Submodule.Quotient.mk ⟨c, hc⟩

/-- An actual order-nerve cycle class vanishes exactly when the cycle has an actual finite three-filling. -/
theorem orderNerveH2Class_eq_zero_iff (c : OrdTri P →₀ ℤ)
    hc :
    orderNerveH2Class P c hc = 0 ↔ ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c := by
  rw [orderNerveH2Class, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  aesop

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Genuine strict cycle fillings in arbitrary covers of a lower cone. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}

theorem strict_twoCycle_cover_lower_cone (hf : IsPosetCover f) (b : Q)
    (hb : ∀ q, b ≤ q) (c : StrictOrdTri P →₀ ℤ)
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c := by
  let g := hf.downTransform _ hb
  exact strict_cycle_boundary_of_downward_collapse g (hf.downTransform_monotone _ (fun _ _ _ => le_refl _) hb) (hf.downTransform_le _ hb) (by
    intro v w hvw
    have hv := hf.downTransform_spec _ hb v
    have hw := hf.downTransform_spec _ hb w
    exact hf.down_inj (hv.1.trans hvw) hw.1 (hv.2.trans hw.2.symm)) c hc

end FiniteChains.Comb
namespace FiniteChains.PresModel
open Comb
/-!
# The poset model of a presentation complex

Given the attaching words `w : J → List (α × Bool)` of a presentation this file builds a
**poset** whose order complex is a model of the presentation complex, in the precise form needed
by the chamber comparison: the base of the chamber construction is a poset, so the comparison of
the article's base with the model has to be made for an honest poset and not for an abstract
two-complex.

The model is assembled from three pieces.

* `FiniteChains.PresModel.Rose α` — the subdivided rose: a vertex `base`, a midpoint `mid i` for
  every generator and the two halves `edg i false`, `edg i true` of its loop, so that the
  generator `i` is carried by the four-edge circuit
  `base — edg i false — mid i — edg i true — base` of the order complex.
* `FiniteChains.PresModel.TCirc w` — for every relator a subdivided circle with four elements
  per letter, mapped onto the rose by `FiniteChains.PresModel.aFun`, which reads the letter with
  its sign: this is the attaching map of the two-cell.  The mapping cylinder of that map is the
  already available `FiniteChains.Comb.CylP`.
* a cone point over each circle (`FiniteChains.Comb.ConeAdj`): the two-cell itself.

`FiniteChains.PresModel.PresPos w` is the resulting poset, `genLoop` the loop of a generator,
`circPath` the loop of an attaching circle and `wordLoop` the loop read off a word; the identity
`mapPath_circPath` says that the attaching circle is carried onto the loop of its word.  The
comparison homomorphisms themselves are built in `RequestProject/PresPosetAlpha.lean` and
`RequestProject/PresPosetReading.lean`.
-/

variable {α J : Type u}

/-! ### Two elementary congruences for edges of an order complex -/

theorem ordPos_congr  [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordPos h = ordPos h' := by
  grind

theorem ordNeg_congr  [Preorder P] {a b a' b' : P} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') : ordNeg h = ordNeg h' := by
  grind

/-! ### The subdivided rose -/

/-- The cells of the subdivided rose: the base vertex, the midpoint of the loop of a generator,
and the two halves of that loop. -/
inductive Rose α : Type u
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
    cases x <;> simp [Rose.le]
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

@[simp] theorem pt_fst j k t : (pt w j k t).1 = j := rfl

@[simp] theorem pt_snd_snd j k t : (pt w j k t).2.2 = t := rfl

@[simp] theorem pt_eq j k t : pt w j k t = (j, k, t) := rfl

/-- The cyclic successor of a position of the word of the relator `j`. -/
def csucc (j : J) (k : ℕ) : ℕ := (k + 1) % (w j).length

/-- The strict relations of the circles: the corner and the midpoint of a letter lie under its
two halves, and the corner in front of the next letter lies under the right half. -/
protected def lt : TCirc w → TCirc w → Prop
  | (j, k, t), (j', k', t') =>
      j = j' ∧ k' < (w j).length ∧
        (t = CPos.cor ∧ t' = CPos.cedgL ∧ k = k' ∨
         t = CPos.cmid ∧ t' = CPos.cedgL ∧ k = k' ∨
         t = CPos.cmid ∧ t' = CPos.cedgR ∧ k = k' ∨
         t = CPos.cor ∧ t' = CPos.cedgR ∧ k = csucc w j k')

/-- The face order of the circles. -/
protected def le (x y : TCirc w) : Prop := x = y ∨ TCirc.lt w x y

theorem lt_left_tag  (h : TCirc.lt w x y) :
    x.2.2 = CPos.cor ∨ x.2.2 = CPos.cmid := by
  obtain ⟨-, -, h⟩ := h <;> grind

theorem lt_right_tag  (h : TCirc.lt w x y) :
    y.2.2 = CPos.cedgL ∨ y.2.2 = CPos.cedgR := by
  obtain ⟨-, -, h⟩ := h <;> grind

instance : Preorder (TCirc w) where
  le := TCirc.le w
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    rcases hbc with rfl | h2
    · exact Or.inr h1
    exact absurd ((lt_left_tag w h2).elim (fun h => (lt_right_tag w h1).elim
      fun h' => by grind
      fun h' => by grind)
      fun h => (lt_right_tag w h1).elim
      fun h' => by grind
      fun h' => by grind) not_false

/-- The corner of a letter lies under its left half. -/
theorem cor_le_cedgL  {k} (hk : k < (w j).length) :
    pt w j k CPos.cor ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The midpoint of a letter lies under its left half. -/
theorem cmid_le_cedgL  {k} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgL :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- The midpoint of a letter lies under its right half. -/
theorem cmid_le_cedgR  {k} (hk : k < (w j).length) :
    pt w j k CPos.cmid ≤ pt w j k CPos.cedgR :=
  Or.inr ⟨rfl, hk, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

/-- The corner in front of the next letter lies under the right half of a letter. -/
theorem cor_csucc_le_cedgR  {k} (hk : k < (w j).length) :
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
      | some p => Rose.edg p.1 !p.2
      | none => Rose.base
  | (j, k, CPos.cedgR) =>
      match (w j)[k]? with
      | some p => Rose.edg p.1 p.2
      | none => Rose.base

@[simp] theorem aFun_cor j k : aFun w (j, k, CPos.cor) = Rose.base := rfl

theorem aFun_cmid_of_get    (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cmid) = Rose.mid p.1 := by
  simp_all [aFun]

theorem aFun_cedgL_of_get    (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgL) = Rose.edg p.1 !p.2 := by
  simp_all [aFun]

theorem aFun_cedgR_of_get    (h : (w j)[k]? = some p) :
    aFun w (j, k, CPos.cedgR) = Rose.edg p.1 p.2 := by
  simp_all [aFun]

theorem aFun_pt_cmid_of_get    (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cmid) = Rose.mid p.1 := aFun_cmid_of_get w h

theorem aFun_pt_cedgL_of_get    (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgL) = Rose.edg p.1 !p.2 := aFun_cedgL_of_get w h

theorem aFun_pt_cedgR_of_get    (h : (w j)[k]? = some p) :
    aFun w (TCirc.pt w j k CPos.cedgR) = Rose.edg p.1 p.2 := aFun_cedgR_of_get w h

theorem aFun_pt_cor j k : aFun w (TCirc.pt w j k CPos.cor) = Rose.base := rfl

/-- The letter at a valid position, as an element of the word. -/
theorem exists_get_of_lt  {k} (hk : k < (w j).length) :
    ∃ p : α × Bool, (w j)[k]? = some p :=
  by aesop

theorem aFun_monotone : Monotone (aFun w) := by
  rintro x y (rfl | h)
  · rfl
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', hcase⟩ := h <;> grind [Rose.base_le_edg, Rose.mid_le_edg, aFun]

/-- The attaching map as a monotone map. -/
def aHom : TCirc w →o Rose α := ⟨aFun w, aFun_monotone w⟩

/-! ### The model -/

/-- The mapping cylinder of the attaching map: the rose with the attaching circles sitting under
their images. -/
abbrev CylBase : Type u := CylP (aHom w)

/-- The circle of the relator `j`, as a subset of the cylinder. -/
def circSet (j : J) (x : CylBase w) : Prop :=
  ∃ k t, k < (w j).length ∧ x = cylOuter _ (TCirc.pt w j k t)

/-- **The poset model of the presentation complex**: the mapping cylinder of the attaching
circles with a cone point added over each circle. -/
def PresPos : Type u := ConeAdj (circSet w)

instance : Preorder (PresPos w) := inferInstanceAs (Preorder (ConeAdj _))

/-- The rose inside the model. -/
def iRose (x : Rose α) : PresPos w := ConeAdj.inc (cylIn _ x)

/-- The attaching circles inside the model. -/
def iCirc (x : TCirc w) : PresPos w := ConeAdj.inc (cylOuter _ x)

/-- The two-cell of the relator `j`. -/
def apexOf (j : J) : PresPos w := ConeAdj.apex j

theorem iRose_monotone : Monotone (iRose w) := fun _ _ h => h

theorem iCirc_monotone : Monotone (iCirc w) := fun _ _ h => h

theorem iRose_aFun_monotone : Monotone fun x => iRose w (aFun w x) :=
  (iRose_monotone w).comp (aFun_monotone w)

/-- The defining relation of the cylinder: a point of a circle lies under its image. -/
theorem iCirc_le_iRose_aFun x : iCirc w x ≤ iRose w (aFun w x) :=
  le_refl (aFun w x)

/-- A point of the circle of `j` lies under the two-cell of `j`. -/
theorem iCirc_le_apexOf  {k} t (hk : k < (w j).length) :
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
    IsPath (orderCx _).src (orderCx _).tgt (genLoop w i)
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

@[simp] theorem wordLoop_nil : wordLoop w [] = [] := rfl

@[simp] theorem wordLoop_append l l' :
    wordLoop w (l ++ l') = wordLoop w l ++ wordLoop w l' := by
  simp [wordLoop]

theorem isPath_wordLoop (l : List (α × Bool)) :
    IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt (wordLoop w l)
      (ptBase w) (ptBase w) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      exact isPath_append_iff.mpr ⟨ptBase w, by
        obtain ⟨i, b⟩ := p
        cases b with
        | true => exact isPath_genLoop w i
        | false => exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ih⟩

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

end FiniteChains.PresModel
