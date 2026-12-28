module

public import RequestProject.OrderUniversalDeck
public import RequestProject.ChamberZConnected
public import RequestProject.PosetCoverStrictEdgeLift
public import RequestProject.OrderThreeNormalization

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.PresModel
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
      grind }

instance presPos_partialOrder (w : J → List (α × Bool)) : PartialOrder (PresPos w) :=
  inferInstanceAs (PartialOrder (ConeAdj (circSet w)))

def roseDimension : Rose α → ℕ
  | Rose.base => 1
  | Rose.mid _ => 1
  | Rose.edg _ _ => 2

theorem roseDimension_monotone : Monotone (roseDimension (α := α)) := by
  intro x y h
  change Rose.le x y at h
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

theorem roseDimension_strictMono : StrictMono (roseDimension (α := α)) := by
  intro x y h
  have hl := le_of_lt h
  change Rose.le x y at hl
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

def circleDimension (w : J → List (α × Bool)) (x : TCirc w) : ℕ := by
  classical
  exact if x.2.1 < (w x.1).length ∧
    (x.2.2 = CPos.cedgL ∨ x.2.2 = CPos.cedgR) then 1 else 0

theorem circleDimension_le_one (w : J → List (α × Bool)) (x : TCirc w) :
    circleDimension w x ≤ 1 := by
  grind [circleDimension]

theorem circleDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (circleDimension w) := by
  classical
  intro x y h
  have hl := le_of_lt h
  rcases hl with he | hl
  · grind
  obtain ⟨hj, hk, htags⟩ := hl <;> grind [circleDimension]

def cylinderDimension (w : J → List (α × Bool)) : CylBase w → ℕ :=
  Sum.elim roseDimension (circleDimension w)

theorem cylinderDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (cylinderDimension w) := by
  intro p q h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact roseDimension_strictMono (lt_of_le_of_ne hl (by
        grind))
    | inr q => exact hl.elim
  | inr p =>
    cases q with
    | inl q =>
      exact (by
        classical
        obtain ⟨j, k, t⟩ := p
        by_cases hk : k < (w j).length
        · obtain ⟨p, hp⟩ := exists_get_of_lt w hk
          cases t <;> simp_all [circleDimension, aFun, roseDimension]
        · cases t <;> simp_all [circleDimension, aFun, roseDimension] : circleDimension w p < roseDimension (aFun w p)).trans_le (roseDimension_monotone hl)
    | inr q =>
      exact circleDimension_strictMono w (lt_of_le_of_ne hl (by
        grind))

def presPosDimension (w : J → List (α × Bool)) : PresPos w → ℕ :=
  Sum.elim (cylinderDimension w) (fun _ => 2)

theorem presPosDimension_le_two (w : J → List (α × Bool)) (p : PresPos w) :
    presPosDimension w p ≤ 2 := by
  cases p with
  | inl p =>
    cases p with
    | inl r => cases r <;> simp [presPosDimension, cylinderDimension, roseDimension]
    | inr c => exact (circleDimension_le_one w c).trans (by decide)
  | inr j => rfl

theorem presPosDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (presPosDimension w) := by
  intro p q h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact cylinderDimension_strictMono w (lt_of_le_of_ne hl (by
        grind))
    | inr j =>
      obtain ⟨r, hr, hpr⟩ := hl
      obtain ⟨k, t, _, he⟩ := hr
      subst r
      have hm := (cylinderDimension_strictMono w).monotone hpr
      have hb := circleDimension_le_one w (TCirc.pt w j k t)
      change cylinderDimension w p < 2
      change cylinderDimension w p ≤ circleDimension w _ at hm
      omega
  | inr j =>
    cases q with
    | inl q => exact hl.elim
    | inr k => exact ((ne_of_lt h) (congrArg Sum.inr hl)).elim

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool))

/-- Valid attaching-circle positions are downward closed in the actual circle order. -/
theorem tCirc_valid_down {x y : TCirc w} (hxy : x ≤ y)
    (hy : y.2.1 < (w y.1).length) :
    x.1 = y.1 ∧ x.2.1 < (w y.1).length := by
  rcases hxy with rfl | hxy
  · grind
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', htags⟩ := hxy
  subst j'
  refine ⟨rfl, ?_⟩
  rcases htags with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
  · grind
  · grind
  · grind
  · rw [hk]
    exact Nat.mod_lt _ (by omega)

/-- The strict old interval below a relator apex consists exactly of its genuine
valid attaching-circle cells; no rose cell lies in that interval. -/
theorem presPos_le_apex_iff (j : J) (p : PresPos w) :
    p ≤ apexOf w j ↔ p = apexOf w j ∨
      ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    cases p with
    | inr j' => exact Or.inl (congrArg Sum.inr h)
    | inl p =>
      obtain ⟨r, ⟨k, t, hk, rfl⟩, hpr⟩ := h
      cases p with
      | inl r => exact hpr.elim
      | inr c =>
        have hc := tCirc_valid_down w hpr hk
        aesop
  · rintro (rfl | ⟨k, t, hk, rfl⟩)
    · rfl
    · exact iCirc_le_apexOf w t hk

theorem presPos_lt_apex_iff (j : J) (p : PresPos w) :
    p < apexOf w j ↔ ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    rcases (presPos_le_apex_iff w j p).mp h.le with he | he
    all_goals grind
  · rintro ⟨k, t, hk, rfl⟩
    exact lt_of_le_of_ne (iCirc_le_apexOf w t hk) Sum.inl_ne_inr

/-- The only strict circle edges are the four incidences for a valid letter position. -/
theorem tCirc_strict_edge_cases (e : StrictOrdEdge (TCirc w)) :
    ∃ j k, k < (w j).length ∧
      (e.1 = (TCirc.pt w j k CPos.cor, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgR) ∨
       e.1 = (TCirc.pt w j (TCirc.csucc w j k) CPos.cor, TCirc.pt w j k CPos.cedgR)) := by
  rcases e with ⟨⟨⟨j, k, s⟩, ⟨j', k', s'⟩⟩, h⟩
  have hl := h.le
  rcases hl with he | hl
  · grind
  obtain ⟨hj, hk', htags⟩ := hl <;> grind [TCirc.pt]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  {f : P → CylBase w} (hf : IsPosetCover f)
include hf

def cylinderCoverCollapse : P → P :=
  hf.upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))

theorem cylinderCoverCollapse_monotone : Monotone (cylinderCoverCollapse w hf) :=
  hf.upTransform_monotone _ (cylCollapse_monotone _) _

theorem cylinderCoverCollapse_projection (p : P) :
    f (cylinderCoverCollapse w hf p) = cylCollapse (aHom w) (f p) :=
  (hf.upTransform_spec _ _ p).2

theorem cylinderCover_normalized_collapse_triangle_zero (t : OrdTri P) :
    normalizeOrdTriangle
      ((orderCxMap (cylinderCoverCollapse w hf)
        (cylinderCoverCollapse_monotone w hf)).onF t) = 0 := by
  classical
  unfold normalizeOrdTriangle
  split
  · rename_i h
    have h01 := hf.strictMono h.1
    have h12 := hf.strictMono h.2
    change f (cylinderCoverCollapse w hf t.1.1) <
      f (cylinderCoverCollapse w hf t.1.2.1) at h01
    change f (cylinderCoverCollapse w hf t.1.2.1) <
      f (cylinderCoverCollapse w hf t.1.2.2) at h12
    rw [cylinderCoverCollapse_projection w hf, cylinderCoverCollapse_projection w hf] at h01 h12
    exact False.elim ((by
      refine ⟨fun t => ?_⟩
      have h01 := roseDimension_strictMono t.2.1
      have h12 := roseDimension_strictMono t.2.2
      have hlo : 1 ≤ roseDimension t.1.1 := by cases t.1.1 <;> simp [roseDimension]
      have hhi : roseDimension t.1.2.2 ≤ 2 := by cases t.1.2.2 <;> simp [roseDimension]
      omega : IsEmpty (StrictOrdTri (Rose α))).false ⟨(_,
      _, _), h01, h12⟩)
  · rfl

theorem cylinderCover_normalized_collapse_zero (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain2 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => grind
  | single t n =>
    rw [normalizedStrictChain2_single, cylinderCover_normalized_collapse_triangle_zero,
      smul_zero]

/-- The genuine preimage of the presentation cylinder has no strict two-cycles
in any actual covering poset. -/
theorem cylinderCover_two_cycle_zero (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) : c = 0 := by
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id (cylinderCoverCollapse w hf)
    monotone_id (cylinderCoverCollapse_monotone w hf)
    (hf.le_upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))) c hc
  haveI := (⟨fun t => (by
    refine ⟨fun t => ?_⟩
    have h01 := cylinderDimension_strictMono w t.2.1
    have h12 := cylinderDimension_strictMono w t.2.2.1
    have h23 := cylinderDimension_strictMono w t.2.2.2
    have hb := presPosDimension_le_two w (ConeAdj.inc  t.1.2.2.2)
    change cylinderDimension w t.1.2.2.2 ≤ 2 at hb
    omega : IsEmpty (StrictOrdTet (CylBase w))).false ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
      hf.strictMono t.2.1, hf.strictMono t.2.2.1, hf.strictMono t.2.2.2⟩⟩ : IsEmpty (StrictOrdTet P))
  have hy0 : y = 0 := by
    ext t
    exact isEmptyElim t
  rw [hy0, map_zero, cylinderCover_normalized_collapse_zero, normalizedStrictChain2_id,
    zero_sub] at hy
  exact neg_eq_zero.mp hy.symm

end
section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
include hf

/-- A genuine presentation-cover cycle whose triangles avoid the relator cone
vertices is zero. Thus relator-cone triangles detect every actual two-cycle. -/
theorem presCover_cycle_zero_of_cylinder_support (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hs : ∀ t ∈ c.support, f t.1.2.2 ∈ coneAdjBaseSet (S := circSet w)) : c = 0 := by
  let S  := {p | f p ∈ coneAdjBaseSet }
  obtain ⟨d, hd, hdc⟩ := exists_strictSubposet_cycle S c (by
    intro t ht
    have hlast := hs t ht
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩) hc
  have hz  := cylinderCover_two_cycle_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) d hdc
  simp_all

/-- Equality of relator-cone triangle coefficients detects equality of actual cover cycles. -/
theorem presCover_cycles_eq_of_cone_coefficients (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ t, f t.1.2.2 ∉ coneAdjBaseSet (S := circSet w) → c t = d t) : c = d := by
  classical
  exact sub_eq_zero.mp (presCover_cycle_zero_of_cylinder_support w f hf _ (by
    simp_all) (by
    intro t ht
    by_contra hn
    simp_all))

end
variable {α : Type u}

def roseBaseEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.base, Rose.edg i b), lt_of_le_of_ne (Rose.base_le_edg i b) (by simp)⟩

def roseMidEdge (i : α) (b : Bool) : StrictOrdEdge (Rose α) :=
  ⟨(Rose.mid i, Rose.edg i b), lt_of_le_of_ne (Rose.mid_le_edg i b) (by simp)⟩

/-- The actual strict rose edges are exactly the two half-incidences for each generator end. -/
theorem rose_strict_edge_cases (e : StrictOrdEdge (Rose α)) :
    ∃ i b, e = roseBaseEdge i b ∨ e = roseMidEdge i b := by
  rcases e with ⟨⟨a, b⟩, h⟩
  have hl := h.le
  cases a with
  | base =>
    cases b with
    | base => grind
    | mid i => exact hl.elim
    | edg i b => simp [StrictOrdEdge, roseBaseEdge, roseMidEdge]
  | mid i =>
    cases b with
    | base => exact hl.elim
    | mid k =>
      change i = k at hl
      grind
    | edg k b =>
      change i = k at hl
      simp_all [StrictOrdEdge, roseBaseEdge, roseMidEdge]
  | edg i s =>
    cases b with
    | base => exact hl.elim
    | mid k => exact hl.elim
    | edg k c =>
      change i = k ∧ s = c at hl
      grind

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
section
variable {α P : Type u} [PartialOrder P] (f : P → Rose α) (hf : IsPosetCover f)

end
variable {α P : Type u} [PartialOrder P] (f : P → Rose α) (hf : IsPosetCover f)

/-- The midpoint boundary equation for the actual finite chain complex of a rose cover. -/
theorem roseCover_boundary_mid (v : P) (i : α) (hv : f v = Rose.mid i)
    (c : StrictOrdEdge P →₀ ℤ) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c v =
      -c (hf.strictEdgeLiftFrom (roseMidEdge i false) v hv) -
        c (hf.strictEdgeLiftFrom (roseMidEdge i true) v hv) := by
  classical
  let l := hf.strictEdgeLiftFrom (roseMidEdge i false) v hv
  let r := hf.strictEdgeLiftFrom (roseMidEdge i true) v hv
  have hl : l.1.1 = v := rfl
  have hr : r.1.1 = v := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) h
    rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
    cases (congrArg (fun e  => e.1.2) hp)
  change _ = -c l - c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [hc, hd]
                     ring
  | single e n =>
    rw [bdry1_single ]
    have ht := (show e.1.2 ≠ v by
      intro ht
      obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
      rcases he with he | he <;>
        have hp := (congrArg (fun r  => r.1.2) he).symm.trans
          ((congrArg f ht).trans hv) <;> cases hp)
    by_cases he : e = l
    · simp_all [strictOrderCx]
    · by_cases her : e = r
      · simp_all [strictOrderCx]
      · have hs  := fun h => (by
        obtain ⟨k, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
        rcases he with he | he
        · cases ((congrArg (fun r  => r.1.1) he).symm.trans
              ((congrArg f h).trans hv))
        · have hk := Rose.mid.inj ((congrArg (fun r  => r.1.1) he).symm.trans
              ((congrArg f h).trans hv))
          subst k
          have hl := hf.strictEdgeLiftFrom_unique _ v hv e he h
          cases b <;> grind : e = hf.strictEdgeLiftFrom (roseMidEdge i false) v hv ∨
      e = hf.strictEdgeLiftFrom (roseMidEdge i true) v hv).elim he her
        simp_all [strictOrderCx]

/-- The edge-end boundary equation for the actual finite chain complex of a rose cover. -/
theorem roseCover_boundary_end (q : P) (i : α) (b : Bool) (hq : f q = Rose.edg i b)
    (c : StrictOrdEdge P →₀ ℤ) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) c q =
      c (hf.strictEdgeLiftTo (roseBaseEdge i b) q hq) +
        c (hf.strictEdgeLiftTo (roseMidEdge i b) q hq) := by
  classical
  let l := hf.strictEdgeLiftTo (roseBaseEdge i b) q hq
  let r := hf.strictEdgeLiftTo (roseMidEdge i b) q hq
  have hl : l.1.2 = q := rfl
  have hr : r.1.2 = q := rfl
  have hne : l ≠ r := by
    intro h
    have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) h
    rw [hf.strictEdgeLiftTo_projection, hf.strictEdgeLiftTo_projection] at hp
    cases (congrArg (fun e  => e.1.1) hp)
  change _ = c l + c r
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [hc, hd]
                     ring
  | single e n =>
    rw [bdry1_single ]
    have hs := (show e.1.1 ≠ q by
      intro hs
      obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
      rcases he with he | he <;>
        have hp := (congrArg (fun r  => r.1.1) he).symm.trans
          ((congrArg f hs).trans hq) <;> cases hp)
    by_cases he : e = l
    · simp_all [strictOrderCx]
    · by_cases her : e = r
      · simp_all [strictOrderCx]
      · have ht  := fun h => (by
        obtain ⟨k, s, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
        rcases he with he | he
        · obtain ⟨hk, hs⟩ := Rose.edg.inj ((congrArg (fun r  => r.1.2) he).symm.trans
              ((congrArg f h).trans hq))
          subst k
          subst s
          exact Or.inl (hf.strictEdgeLiftTo_unique _ q hq e he h)
        · obtain ⟨hk, hs⟩ := Rose.edg.inj ((congrArg (fun r  => r.1.2) he).symm.trans
              ((congrArg f h).trans hq))
          subst k
          subst s
          exact Or.inr (hf.strictEdgeLiftTo_unique _ q hq e he h) : e = hf.strictEdgeLiftTo (roseBaseEdge i b) q hq ∨
      e = hf.strictEdgeLiftTo (roseMidEdge i b) q hq).elim he her
        simp_all [strictOrderCx]

/-- Actual incidence edges over the positive selected half of each rose generator. -/
def roseCoverGeneratorEdges : Set (StrictOrdEdge P) :=
  {e | ∃ i, (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true}

/-- Restrict the actual finite chain to its selected generator incidences. -/
def roseCoverGeneratorCoordinates :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (roseCoverGeneratorEdges f hf →₀ ℤ) :=
  Finsupp.lsubtypeDomain (roseCoverGeneratorEdges f hf)

@[simp] theorem roseCoverGeneratorCoordinates_apply (c : StrictOrdEdge P →₀ ℤ)
    (e : roseCoverGeneratorEdges f hf) : roseCoverGeneratorCoordinates f hf c e = c e.val := rfl

/-- Actual lifted midpoint vertices, with their actual generator label. -/
def roseCoverMidpoints := {p : P × α // f p.1 = Rose.mid p.2}

/-- The actual positive selected incidence leaving a lifted midpoint. -/
def roseCoverMidpointEdge (p : roseCoverMidpoints f) :
    roseCoverGeneratorEdges f hf :=
  ⟨hf.strictEdgeLiftFrom (roseMidEdge p.val.2 true) p.val.1 p.property,
    p.val.2, hf.strictEdgeLiftFrom_projection _ _ _⟩

/-- A proved equivalence between actual midpoint vertices and selected actual incidence edges. -/
def roseCoverMidpointEdgeEquiv :
    roseCoverMidpoints f ≃ roseCoverGeneratorEdges f hf :=
  Equiv.ofBijective (roseCoverMidpointEdge f hf)
    ⟨by
      intro p q h
      have he := congrArg Subtype.val h
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun e  => e.val.1) he
      · have hp := congrArg ((strictOrderCxMap f hf.strictMono).onE) he
        change (strictOrderCxMap f hf.strictMono).onE
          (hf.strictEdgeLiftFrom _ p.val.1 p.property) =
          (strictOrderCxMap f hf.strictMono).onE
            (hf.strictEdgeLiftFrom _ q.val.1 q.property) at hp
        rw [hf.strictEdgeLiftFrom_projection, hf.strictEdgeLiftFrom_projection] at hp
        exact Rose.mid.inj (congrArg (fun e  => e.val.1) hp), by
      rintro ⟨e, i, he⟩
      have hv : f e.val.1 = Rose.mid i :=
        congrArg (fun r  => r.val.1) he
      refine ⟨⟨(e.val.1, i), hv⟩, ?_⟩
      apply Subtype.ext
      exact (hf.strictEdgeLiftFrom_unique _ e.val.1 hv e he rfl).symm⟩

/-- The actual incidence from a lifted midpoint to its chosen end. -/
def roseCoverMidpointEndEdge (p : roseCoverMidpoints f) (b : Bool) :
    StrictOrdEdge P := hf.strictEdgeLiftFrom (roseMidEdge p.val.2 b) p.val.1 p.property

/-- The actual incidence from a lifted base vertex to the same lifted end. -/
def roseCoverMidpointBaseEdge (p : roseCoverMidpoints f) (b : Bool) :
    StrictOrdEdge P := hf.strictEdgeLiftTo (roseBaseEdge p.val.2 b)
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
theorem roseCoverGeneratorChain_boundary (p : roseCoverMidpoints f) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) (roseCoverGeneratorChain f hf p) =
      Finsupp.single (roseCoverMidpointBaseEdge f hf p true).val.1 1 -
        Finsupp.single (roseCoverMidpointBaseEdge f hf p false).val.1 1 := by
  unfold roseCoverGeneratorChain
  rw [map_sub, map_add, map_sub, bdry1_single , bdry1_single ,
    bdry1_single , bdry1_single ]
  simp  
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
theorem roseCoverGeneratorChain_coordinates (p : roseCoverMidpoints f) :
    roseCoverGeneratorCoordinates f hf (roseCoverGeneratorChain f hf p) =
      Finsupp.single (roseCoverMidpointEdge f hf p) 1 := by
  classical
  ext e
  obtain ⟨i, hi⟩ := e.property
  have hn : ∀ b, roseCoverMidpointBaseEdge f hf p b ≠ e.val := by
    intro b he
    have hp := (hf.strictEdgeLiftTo_projection (roseBaseEdge p.val.2 b)
      (roseCoverMidpointEndEdge f hf p b).val.2 _).symm.trans
        ((congrArg ((strictOrderCxMap f hf.strictMono).onE) he).trans hi)
    have hs := congrArg (fun r : StrictOrdEdge (Rose α) => r.val.1) hp
    cases hs
  have hm : roseCoverMidpointEndEdge f hf p false ≠ e.val := by
    intro he
    have hp := (hf.strictEdgeLiftFrom_projection (roseMidEdge p.val.2 false)
      p.val.1 p.property).symm.trans
        ((congrArg ((strictOrderCxMap f hf.strictMono).onE) he).trans hi)
    have ht := congrArg (fun r : StrictOrdEdge (Rose α) => r.val.2) hp
    exact Bool.noConfusion (Rose.edg.inj ht).2
  change (roseCoverGeneratorChain f hf p) e.val =
    _
  unfold roseCoverGeneratorChain
  simp  
  rw [Finsupp.single_eq_of_ne (Ne.symm (hn false)), Finsupp.single_eq_of_ne (Ne.symm hm),
    Finsupp.single_eq_of_ne (Ne.symm (hn true))]
  simp  
  have heq : (roseCoverMidpointEndEdge f hf p true = e.val) ↔
      (roseCoverMidpointEdge f hf p = e) := by
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  simp only [Finsupp.single_apply, heq]

/-- Selected coordinates detect finite chains whose boundary is supported on the base fibre. -/
theorem roseCover_chain_eq_zero_of_boundary_off_base (c : StrictOrdEdge P →₀ ℤ)
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0)
    (hz : ∀ (e : StrictOrdEdge P) (i : α),
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i true → c e = 0) : c = 0 := by
  have hm : ∀ (e : StrictOrdEdge P) i b,
      (strictOrderCxMap f hf.strictMono).onE e = roseMidEdge i b → c e = 0 := by
    intro e i b he
    cases b with
    | true => grind
    | false =>
      have hv : f e.1.1 = Rose.mid i :=
        congrArg (fun r  => r.1.1) he
      have hl := hf.strictEdgeLiftFrom_unique _ e.1.1 hv e he rfl
      have hr := hz (hf.strictEdgeLiftFrom _ e.1.1 hv) i
        (hf.strictEdgeLiftFrom_projection _ _ _)
      have hb := roseCover_boundary_mid f hf e.1.1 i hv c
      grind
  ext e
  obtain ⟨i, b, he⟩ := rose_strict_edge_cases ((strictOrderCxMap f hf.strictMono).onE e)
  rcases he with he | he
  · have hq : f e.1.2 = Rose.edg i b :=
      congrArg (fun r  => r.1.2) he
    have hl := hf.strictEdgeLiftTo_unique _ e.1.2 hq e he rfl
    have hr := hm (hf.strictEdgeLiftTo _ e.1.2 hq) i b
      (hf.strictEdgeLiftTo_projection _ _ _)
    have hb := roseCover_boundary_end f hf e.1.2 i b hq c
    grind
  grind

/-- Realize arbitrary finite selected coefficients by genuine generator chains. -/
def roseCoverRealizeGeneratorCoordinates :
    (roseCoverGeneratorEdges f hf →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e =>
    roseCoverGeneratorChain f hf ((roseCoverMidpointEdgeEquiv f hf).symm e))

/-- Realization recovers exactly the prescribed actual selected coefficients. -/
theorem roseCoverRealizeGeneratorCoordinates_coordinates
    (c : roseCoverGeneratorEdges f hf →₀ ℤ) :
    roseCoverGeneratorCoordinates f hf (roseCoverRealizeGeneratorCoordinates f hf c) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_coordinates]
    change n • Finsupp.single ((roseCoverMidpointEdgeEquiv f hf)
      _) 1 = _
    simp

/-- Every realized finite generator chain has zero boundary outside the actual base fibre. -/
theorem roseCoverRealizeGeneratorCoordinates_boundary_off_base
    (c : roseCoverGeneratorEdges f hf →₀ ℤ) (v : P) (hv : f v ≠ Rose.base) :
    FiniteChains.Comb.bdry1 (strictOrderCx P) (roseCoverRealizeGeneratorCoordinates f hf c) v = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [roseCoverRealizeGeneratorCoordinates, Finsupp.linearCombination_single, map_smul,
      roseCoverGeneratorChain_boundary]
    let p := (roseCoverMidpointEdgeEquiv f hf).symm e
    have hn : ∀ b, v ≠ (roseCoverMidpointBaseEdge f hf p b).val.1 := by
      intro b he
      apply hv
      exact (congrArg f he).trans (congrArg (fun r  => r.val.1) (hf.strictEdgeLiftTo_projection (roseBaseEdge p.val.2 b)
        _
        _))
    aesop

/-- Every finite chain with boundary supported on the base fibre is reconstructed from its actual coordinates. -/
theorem roseCover_chain_reconstruct (c : StrictOrdEdge P →₀ ℤ)
    (hc : ∀ v, f v ≠ Rose.base → FiniteChains.Comb.bdry1 (strictOrderCx P) c v = 0) :
    roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c := by
  apply sub_eq_zero.mp
  apply roseCover_chain_eq_zero_of_boundary_off_base f hf
  · intro v hv
    rw [map_sub, Finsupp.sub_apply,
      roseCoverRealizeGeneratorCoordinates_boundary_off_base f hf _ v hv, hc v hv, sub_self]
  · intro e i he
    have h := congrArg (fun z  => z ⟨e, i, he⟩)
      (roseCoverRealizeGeneratorCoordinates_coordinates f hf (roseCoverGeneratorCoordinates f hf c))
    simp_all

/-- For genuine cycles the actual selected coordinate equation is equivalent to chain vanishing. -/
theorem roseCover_cycle_eq_zero_iff_coordinates (c : StrictOrdEdge P →₀ ℤ)
    (hc : FiniteChains.Comb.bdry1 (strictOrderCx P) c = 0) :
    c = 0 ↔ roseCoverGeneratorCoordinates f hf c = 0 := by
  constructor
  · grind
  · intro h
    have hr := (by
      grind [roseCover_chain_reconstruct] : roseCoverRealizeGeneratorCoordinates f hf (roseCoverGeneratorCoordinates f hf c) = c)
    grind

end FiniteChains.PresModel
namespace FiniteChains.Comb
/-! Upper cones in the genuine strict simplicial cell model. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f : P → Q) (hf : StrictMono f) (c : Q) (hc : ∀ x, f x < c)

def strictTopConeEdgeTriangle (e : (strictOrderCx P).E) : (strictOrderCx Q).F :=
  ⟨(f e.1.1, f e.1.2, c), hf e.2, hc _⟩

def strictTopConeEdgeChain : ((strictOrderCx P).E →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1)

def strictTopConeRadialEdge (x : P) : (strictOrderCx Q).E := ⟨(f x, c), hc x⟩

def strictTopConeRadialChain : (P →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx Q).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => Finsupp.single (strictTopConeRadialEdge f c hc x) 1)

theorem strictTopConeEdgeTriangle_boundary (e : (strictOrderCx P).E) :
    bdry2 (strictOrderCx Q) (Finsupp.single (strictTopConeEdgeTriangle f hf c hc e) 1) =
      Finsupp.single ((strictOrderCxMap f hf).onE e) 1 +
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.2) 1 -
        Finsupp.single (strictTopConeRadialEdge f c hc e.1.1) 1 := by
  simp [bdry2, strictOrderCx, pathChain]
  abel

theorem strictTopConeEdgeChain_boundary (z : (strictOrderCx P).E →₀ ℤ) :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z +
        strictTopConeRadialChain f c hc (bdry1 (strictOrderCx P) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => grind [strictOrderCx]
  | single e n =>
      rw [strictTopConeEdgeChain, Finsupp.linearCombination_single, map_smul,
        strictTopConeEdgeTriangle_boundary]
      change _ = Finsupp.mapDomain _ _ + _
      simp [strictTopConeRadialChain, smul_sub]
      abel

/-- Every mapped strict edge cycle has an explicit nondegenerate upper-cone filling. -/
theorem strictTopConeEdgeChain_cycle_boundary (z : (strictOrderCx P).E →₀ ℤ)
    (hz : bdry1 (strictOrderCx P) z = 0) :
    bdry2 (strictOrderCx Q) (strictTopConeEdgeChain f hf c hc z) =
      chain1 (strictOrderCxMap f hf) z := by
  grind [strictTopConeEdgeChain_boundary, strictOrderCx]

/-- Every triangle of the upper fan ends at its actual cone vertex. -/
theorem strictTopConeEdgeChain_eq_zero_off_top (z : (strictOrderCx P).E →₀ ℤ)
    (t : (strictOrderCx Q).F) (ht : t.1.2.2 ≠ c) :
    strictTopConeEdgeChain f hf c hc z t = 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all
  | single e n =>
      have hne : strictTopConeEdgeTriangle f hf c hc e ≠ t := by
        grind [strictTopConeEdgeTriangle]
      simp_all [strictTopConeEdgeChain]

/-! Genuine strict tetrahedron fans, with their alternating boundary. -/

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-! The genuine strict cone maps preserve all finite-chain coefficients. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f : P → Q) (hf : StrictMono f) (c : Q) (hc : ∀ x, f x < c) (hfi : Function.Injective f)

include hfi in
theorem strictTopConeEdgeTriangle_injective :
    Function.Injective (strictTopConeEdgeTriangle f hf c hc) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · exact hfi (congrArg (fun t  => t.1.1) h)
  · exact hfi (congrArg (fun t  => t.1.2.1) h)

theorem strictTopConeEdgeChain_eq_mapDomain (z : (strictOrderCx P).E →₀ ℤ) :
    strictTopConeEdgeChain f hf c hc z =
      Finsupp.mapDomain (strictTopConeEdgeTriangle f hf c hc) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, Finsupp.mapDomain_add, hz, hw]
  | single e n => simp [strictTopConeEdgeChain]

end
variable (P : Type) [PartialOrder P]

/-- The actual Mathlib differential detects precisely the actual cellular two-cycles. -/
theorem mathlibOrderNerve_cycle_iff (c : OrdTri P →₀ ℤ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) = 0 ↔ FiniteChains.Comb.bdry2 (orderCx P) c = 0 := by
  rw [mathlibOrderNerve_d2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (ordEdgeNerveEquiv P).injective
    simp_all
  simp_all

/-- The actual Mathlib alternating-face two-cycle kernel has genuine order-cell coordinates. -/
def mathlibOrderNerveCycleEquiv :
    LinearMap.ker (FiniteChains.Comb.bdry2 (orderCx P)) ≃ₗ[ℤ]
      LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom) where
  toFun c := ⟨Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P) c.val,
    by simpa  [Finsupp.equivMapDomain_eq_mapDomain] using
        (mathlibOrderNerve_cycle_iff P c.val).mpr c.property⟩
  invFun c := ⟨(Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P)).symm c.val, by
    apply (mathlibOrderNerve_cycle_iff P _).mp
    have he := (Finsupp.domLCongr (R := ℤ) 
      (ordTriNerveEquiv P)).apply_symm_apply c.val
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] at he
    rw [he]
    exact c.property⟩
  left_inv c := Subtype.ext (LinearEquiv.symm_apply_apply _ c.val)
  right_inv c := Subtype.ext (LinearEquiv.apply_symm_apply _ c.val)
  map_add' c d := Subtype.ext (map_add _ _ _)
  map_smul' n c := Subtype.ext (map_smul _ _ _)

/-- The actual Mathlib three-differential lands in its actual two-cycle kernel. -/
theorem mathlibOrderNerve_d2_d3 (c : CategoryTheory.ComposableArrows P 3 →₀ ℤ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 2).hom c) = 0 := by
  obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective c
  rw [mathlibOrderNerve_d3, mathlibOrderNerve_d2, bdry2_ordBoundary3,
    Finsupp.mapDomain_zero]

/-- The actual Mathlib third differential with its genuine cycle-kernel codomain. -/
def mathlibOrderNerveBoundary3Cycles :
    (CategoryTheory.ComposableArrows P 3 →₀ ℤ) →ₗ[ℤ]
      LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom) :=
  ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom).codRestrict _ (mathlibOrderNerve_d2_d3 P)

/-- Actual order-cell second homology agrees with the quotient formed from
Mathlib's genuine alternating-face differentials. -/
def mathlibOrderNerveH2Equiv : OrderNerveH2 P ≃ₗ[ℤ]
    (LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom)) ⧸
        LinearMap.range (mathlibOrderNerveBoundary3Cycles P) :=
  Submodule.Quotient.equiv _ _ (mathlibOrderNerveCycleEquiv P)
    (by
      ext c
      constructor
      · rintro ⟨d, ⟨y, rfl⟩, rfl⟩
        refine ⟨Finsupp.mapDomain (ordTetNerveEquiv P) y, ?_⟩
        apply Subtype.ext
        change _ = (Finsupp.domLCongr  
          _) _
        rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_eq_mapDomain]
        exact mathlibOrderNerve_d3 P y
      · rintro ⟨y, rfl⟩
        obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
        refine ⟨ordBoundary3Cycles P d, ⟨d, rfl⟩, ?_⟩
        apply Subtype.ext
        change (Finsupp.domLCongr  
          _) _ = _
        rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_eq_mapDomain]
        exact (mathlibOrderNerve_d3 P d).symm)

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Actual chains in strict lower intervals and their cone fillings. -/
variable {P : Type u} [PartialOrder P]

end FiniteChains.Comb
namespace FiniteChains.Comb
open scoped Classical
/-! Vanishing of an actual top-cone internal boundary reflects lower-interval two-cycles. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

end FiniteChains.Comb
namespace FiniteChains.Davis
open RACG Comb
/-! The chamber group injection in the genuine, nondegenerate simplicial model. -/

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

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! The full Davis nerve covers the quotient cube poset, including its three-cells. -/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- The actual quotient projection is a poset covering, before removing any chambers. -/
theorem qProjCube_isPosetCover : IsPosetCover (qProjCube (A := A)) where
  mono := by
    intro p q h
    refine ⟨h.1, fun w hw => ?_⟩
    rw [qProjCube_sgn_of_not_mem (fun hc => hw (h.1 hc)), qProjCube_sgn_of_not_mem hw]
    exact (phi_rep_eq_of_inChamber (inChamber_rep_of_le h) hw).symm
  surj c := exists_zOld_qProjCube c
  up _ _ h := existsUnique_up_old h
  down _ _ h := existsUnique_down_old h

end FiniteChains.Davis
