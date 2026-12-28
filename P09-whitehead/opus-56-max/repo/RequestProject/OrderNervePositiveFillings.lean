module

public import RequestProject.OrderUniversalDeck
public import RequestProject.ChamberZConnected
public import RequestProject.OrderThreeNormalization

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

def StrictBelow v := {p : P // p < v}

instance (v : P) : PartialOrder (StrictBelow v) := Subtype.partialOrder _

def strictRayEdge (v : P) (e : StrictOrdEdge P) : StrictBelow v →₀ ℤ := by
  classical
  exact if h : e.1.2 = v then Finsupp.single ⟨e.1.1, h ▸ e.2⟩ 1 else 0

def strictRayChain (v : P) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] StrictBelow v →₀ ℤ :=
  Finsupp.linearCombination ℤ (strictRayEdge v)

def strictTopLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictBelow v) →₀ ℤ := by
  classical
  exact if h : t.1.2.2 = v then Finsupp.single
    ⟨(⟨t.1.1, h ▸ t.2.1.trans t.2.2⟩, ⟨t.1.2.1, h ▸ t.2.2⟩), t.2.1⟩ 1 else 0

def strictTopLinkChain (v : P) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] StrictOrdEdge (StrictBelow v) →₀ ℤ :=
  Finsupp.linearCombination ℤ (strictTopLinkTriangle v)

/-- At a maximal vertex, extracting cone rays from the actual triangle boundary
is the actual boundary of the extracted link edge chain. -/
theorem strictTopLink_boundary v (hm : ∀ p, v ≤ p → p = v)
    (c : StrictOrdTri P →₀ ℤ) :
    strictRayChain v (bdry2 (strictOrderCx P) c) =
      bdry1 (strictOrderCx _) (strictTopLinkChain v c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.2.2 (he ▸ t.2.2.le)
      grind
    rw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.2.2 = v
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht,
        bdry1, strictOrderCx, smul_sub]
    · simp [strictRayChain, strictRayEdge, strictTopLinkChain, strictTopLinkTriangle,
        strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02, hmid, ht]

/-- Genuine cover two-cycles give genuine one-cycles in the link of each maximal apex. -/
theorem strictTopLink_cycle v (hm : ∀ p, v ≤ p → p = v)
    (c : StrictOrdTri P →₀ ℤ) (hc : bdry2 (strictOrderCx P) c = 0) :
    bdry1 (strictOrderCx _) (strictTopLinkChain v c) = 0 := by
  rw [← strictTopLink_boundary v hm, hc, map_zero]

/-- The actual triangle over an actual edge in the strict lower interval. -/
def strictConeTriangle (v : P) (e : StrictOrdEdge (StrictBelow v)) : StrictOrdTri P :=
  ⟨(e.1.1.val, e.1.2.val, v), e.2, e.1.2.property⟩

/-- Extracting a link preserves each genuine cone-triangle coefficient. -/
theorem strictTopLinkChain_apply v (c : StrictOrdTri P →₀ ℤ)
    e :
    strictTopLinkChain v c e = c (strictConeTriangle v e) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single t n =>
    rcases t with ⟨⟨a, b, z⟩, hab, hbz⟩
    rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
    by_cases ht : z = v
    · subst z
      simp [strictTopLinkChain, strictTopLinkTriangle, strictConeTriangle,
        Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictBelow,
        Subtype.mk.injEq, Prod.mk.injEq]
    · simp [strictTopLinkChain, strictTopLinkTriangle, ht, strictConeTriangle,
        StrictOrdTri, StrictOrdEdge, StrictBelow]

theorem strictOrderCxMap_onE_injective  [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (strictOrderCxMap f hf).onE := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · apply hi
    exact congrArg (fun t  => t.1.1) h
  · apply hi
    exact congrArg (fun t  => t.1.2) h

/-- An actual injective strict cellular map preserves its edge coefficients. -/
theorem strictOrderCxMap_chain1_apply  [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f)
    (c : StrictOrdEdge P →₀ ℤ) (e : StrictOrdEdge P) :
    chain1 (strictOrderCxMap f hf) c ((strictOrderCxMap f hf).onE e) = c e := Finsupp.mapDomain_apply_of_injective (strictOrderCxMap_onE_injective f hf hi) c e

/-- An actual order isomorphism induces an equivalence of actual strict edges. -/
def strictOrderEdgeEquiv  [PartialOrder Q] (e : P ≃o Q) :
    StrictOrdEdge P ≃ StrictOrdEdge Q where
  toFun := (strictOrderCxMap e e.strictMono).onE
  invFun := (strictOrderCxMap e.symm e.symm.strictMono).onE
  left_inv x := by
    simp [strictOrderCxMap]
  right_inv x := by
    simp [strictOrderCxMap]

/-! Strict cellular fillings give genuine fillings in the homogeneous full nerve. -/
def ordStrictInclusion1 : (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ]
    OrdEdge P →₀ ℤ := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onE

theorem ordNormalization_one_boundary c :
    bdry2 (orderCx P) (ordNormalizationHomotopy1 c) =
      c - ordStrictInclusion1 (normalizeOrdChain1 c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]; abel
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    by_cases he : a = b
    · simp_all [ordNormalizationHomotopy1, normalizeOrdEdge, bdry2, orderCx, pathChain]
    · simp [ordNormalizationHomotopy1, normalizeOrdEdge,
        ordStrictInclusion1, strictOrderIncl, he]

def strictOrdTetWeak (t : StrictOrdTet P) : OrdTet P :=
  ⟨t.1, t.2.1.le, t.2.2.1.le, t.2.2.2.le⟩

theorem ordBoundary3_strict_inclusion (y : StrictOrdTet P →₀ ℤ) :
    ordBoundary3 (Finsupp.mapDomain strictOrdTetWeak y) =
      ordStrictInclusion2 (strictOrdBoundary3 y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [Finsupp.mapDomain_add, map_add, hc, hd, map_add, map_add]
  | single t n =>
    rw [ordBoundary3, strictOrdBoundary3]
    simp  [strictOrdTetBoundary]
    simp [ordTetBoundary, strictOrdTetWeak, ordStrictInclusion2, strictOrderIncl]

theorem weak_twoCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c)
    (c : OrdTri P →₀ ℤ) (hc : bdry2 (orderCx P) c = 0) :
    ∃ y : OrdTet P →₀ ℤ, ordBoundary3 y = c := by
  obtain ⟨y, hy⟩ := hfill _ (normalizeOrdChain2_cycle c hc)
  refine ⟨Finsupp.mapDomain strictOrdTetWeak y + ordNormalizationHomotopy2 c, ?_⟩
  rw [map_add, ordBoundary3_strict_inclusion, hy, ← ordNormalization_cycle_boundary c hc]
  abel

theorem ordNerveChain3_mem_inc c :
    ordNerveChain3 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => aesop
  | single t n =>
    simp  [ordNerveChain3]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

theorem nerve_oneCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c)
    (c : Nerve.Ch P) (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    rw [ordNerveChain1_decode hi, hd]
  obtain ⟨y, hy⟩ := (by
    obtain ⟨y, hy⟩ := hfill _ (by
      rw [bdry1_normalizeOrdChain1, ((ordNerveChain1_cycle_iff _).mp (by grind) : bdry1 (orderCx P) (decodeOrdNerve1 c) = 0)])
    refine ⟨ordStrictInclusion2 y + ordNormalizationHomotopy1 (decodeOrdNerve1 c), ?_⟩
    rw [map_add, (by
      change bdry2 _ (chain2 (strictOrderIncl P) y) = _
      rw [bdry2_chain2, hy]
      rfl : bdry2 (orderCx P) _ =
        ordStrictInclusion1 _), ordNormalization_one_boundary]
    simp : ∃ y : OrdTri P →₀ ℤ, bdry2 (orderCx P) y = (decodeOrdNerve1 c))
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]

theorem nerve_twoCycle_filling_of_strict
    (hfill : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 →
      ∃ y : StrictOrdTet P →₀ ℤ, strictOrdBoundary3 y = c)
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 3 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain2 (decodeOrdNerve2 c) = c := by
    rw [ordNerveChain2_decode hi, hd]
  obtain ⟨y, hy⟩ := weak_twoCycle_filling_of_strict hfill _ ((ordNerveChain2_cycle_iff _).mp (by grind) : bdry2 (orderCx P) (decodeOrdNerve2 c) = 0)
  refine ⟨ordNerveChain3 y, ordNerveChain3_mem_inc y, ?_⟩
  rw [← ordNerveChain2_ordBoundary3, hy, he]

/-! Finite one-cycle fillings when every component has trivial edge-path pi1. -/
/-- A componentwise path contraction gives actual finite cellular fillings.
Connectedness or finiteness of the whole poset is not required. -/
theorem order_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    (c : OrdEdge P →₀ ℤ) (hc : bdry1 (orderCx P) c = 0) :
    ∃ y : OrdTri P →₀ ℤ, bdry2 (orderCx P) y = c := by
  classical
  let r  := fun v => Quotient.out (orderComponentLabel P v)
  have hr (e : OrdEdge P) : r e.1.1 = r e.1.2 :=
    congrArg Quotient.out (orderComponentLabel_eq_of_le e.2)
  have hreach v : Reach (orderCx P) (r v) v :=
    (orderComponentLabel_eq_iff _ _).mp (Quotient.out_eq _)
  choose p hp using hreach
  have hface (e : (orderCx P).E) : ∃ y : OrdTri P →₀ ℤ,
      bdry2 (orderCx P) y = Finsupp.single e (1 : ℤ) + pathChain (p e.1.1) -
        pathChain (p e.1.2) := by
    let l := p e.1.1 ++ [(e, true)] ++ revPath (p e.1.2)
    obtain ⟨y, hy⟩ := (hsc _ l (((hp e.1.1).append (show IsPath _ _
        [(e, true)] e.1.1 e.1.2 from ⟨rfl, rfl⟩)).append (by
      rw [hr e]
      exact isPath_revPath (hp e.1.2)))).exists_boundary
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s : (P →₀ ℤ) →ₗ[ℤ] OrdEdge P →₀ ℤ :=
    Finsupp.linearCombination ℤ fun v => pathChain (p v)
  let t : (OrdEdge P →₀ ℤ) →ₗ[ℤ] _ :=
    Finsupp.linearCombination ℤ f
  have hs (v : P) : s (Finsupp.single v 1) = pathChain (p v) := by
    aesop
  have ht (z : OrdEdge P →₀ ℤ) : bdry2 (orderCx P) (t z) =
      z - s (bdry1 (orderCx P) z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      rw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_sub]
      simp  [orderCx]
      abel
  exact ⟨t c, by simp_all⟩

theorem nerve_oneCycle_filling_of_simplyConnected (hsc : SimplyConnected (orderCx P))
    c (hi : c ∈ Nerve.Inc P)
    (hd : Nerve.lengthProjection 2 c = c) (hc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc P, Nerve.bdry y = c := by
  have he : ordNerveChain1 (decodeOrdNerve1 c) = c := by
    rw [ordNerveChain1_decode hi, hd]
  obtain ⟨y, hy⟩ := order_oneCycle_filling_of_simplyConnected hsc _ ((ordNerveChain1_cycle_iff _).mp (by grind) : bdry1 (orderCx P) (decodeOrdNerve1 c) = 0)
  refine ⟨ordNerveChain2 y, ordNerveChain2_mem_inc y, ?_⟩
  rw [← ordNerveChain1_bdry2, hy, he]

end FiniteChains.Comb
namespace FiniteChains.Comb
section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
def strictBelowCongr {a b : P} (h : a = b) : StrictBelow a ≃o StrictBelow b := by
  cases h
  exact OrderIso.refl _

namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- The order in a common lower interval is reflected by an actual covering projection. -/
theorem le_of_le_below {a b v} (ha : a ≤ v) (hb : b ≤ v) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hcb, hfc⟩, _⟩ := hf.down b _ h
  have hc  := hf.down_inj (hcb.trans hb) ha hfc
  grind

def lowerIntervalLift v (q : StrictBelow (f v)) : StrictBelow v := by
  let a := Classical.choose (hf.down v q.1 q.2.le)
  have hs : a ≤ v ∧ f a = q.1 := (Classical.choose_spec (hf.down v q.1 q.2.le)).1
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
end
/-! Actual edge and triangle coordinates of the universal-cover order complex. -/
variable {P : Type u} [PartialOrder P] {a : P}

def uOrderEdge (e : OrdEdge (UOrder P a)) : UE (orderCx P) a :=
  ⟨(e.1.1, ⟨(uOrderEnd e.1.1, uOrderEnd e.1.2), uOrderEnd_monotone e.2⟩), rfl⟩

def uOrderFace (t : OrdTri (UOrder P a)) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1, uOrderEnd t.1.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2⟩), rfl⟩

theorem uOrder_up_injective {v w z : UOrder P a} (hw : v ≤ w) (hz : v ≤ z)
    (he : uOrderEnd w = uOrderEnd z) : w = z := by
  obtain ⟨hvw, ew⟩ := hw
  obtain ⟨hvz, ez⟩ := hz <;> grind

theorem uOrderEdge_injective : Function.Injective (uOrderEdge  (a := a)) := by
  intro e f h
  have hroot  := congrArg (fun g  => g.1.1) h
  exact Subtype.ext (Prod.ext hroot (uOrder_up_injective e.2 (hroot ▸ f.2) (congrArg (fun g  => g.1.2.1.2) h)))

theorem uOrderFace_injective : Function.Injective (uOrderFace  (a := a)) := by
  intro t s h
  have hroot  := congrArg (fun g  => g.1.1) h
  exact Subtype.ext (Prod.ext hroot (Prod.ext (uOrder_up_injective t.2.1 (hroot ▸ s.2.1) (congrArg (fun g  => g.1.2.1.2.1) h)) (uOrder_up_injective (t.2.1.trans t.2.2) (hroot ▸ s.2.1.trans s.2.2) (congrArg (fun g  => g.1.2.1.2.2) h))))

theorem uOrderEdge_surjective : Function.Surjective (uOrderEdge  (a := a)) := by
  rintro ⟨⟨v, e⟩, hv⟩
  have hv' : uOrderEnd v = e.1.1 := hv
  let h  := hv'.le.trans e.2
  let w := uOrderStep v e.1.2 h
  exact ⟨⟨(v, w), uOrderStep_le v _ h⟩, Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext hv (uOrderStep_end v _ h))))⟩

theorem uOrderFace_surjective : Function.Surjective (uOrderFace  (a := a)) := by
  rintro ⟨⟨v, t⟩, hv⟩
  have hv' : uOrderEnd v = t.1.1 := hv
  let h  := hv'.le.trans t.2.1
  let w := uOrderStep v t.1.2.1 h
  let h'  := (uOrderStep_end v _ h).le.trans t.2.2
  let z := uOrderStep w t.1.2.2 h'
  exact ⟨⟨(v, w, z), uOrderStep_le v _ h, uOrderStep_le w _ h'⟩, Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext hv (Prod.ext (uOrderStep_end v _ h) (uOrderStep_end w _ h')))))⟩

/-! The cellular identification of the genuine universal-cover order complex. -/

/-- The constructed cellular map identifies the lifted-order cells with the existing
path-class universal-cover cells, and preserves their actual attaching paths. -/
def uOrderHom : Hom (orderCx (UOrder P a)) (uCover (orderCx P) a) where
  onV := id
  onE := uOrderEdge
  onF := uOrderFace
  src_onE _ := rfl
  tgt_onE := fun e => e.2.2
  base_onF _ := rfl
  att_onF := fun t => by
    obtain ⟨⟨v, w, z⟩, hvw, hwz⟩ := t
    have hvw' : extend (ordPos (uOrderEnd_monotone hvw)) v = w := hvw.2
    have hwz' : extend (ordPos (uOrderEnd_monotone hwz)) w = z := hwz.2
    have hvz' : extend (ordPos (uOrderEnd_monotone (hvw.trans hwz))) v = z :=
      (hvw.trans hwz).2
    have hback : extend (ordNeg (uOrderEnd_monotone (hvw.trans hwz))) z = v := by
      have h := extend_revGerm 
        (eb := ordPos (uOrderEnd_monotone (hvw.trans hwz))) rfl
      simp_all
    change uLiftPath [ordPos (uOrderEnd_monotone hvw), ordPos (uOrderEnd_monotone hwz),
      ordNeg (uOrderEnd_monotone (hvw.trans hwz))] v =
        [(uOrderEdge ⟨(v, w), hvw⟩, true), (uOrderEdge ⟨(w, z), hwz⟩, true),
          (uOrderEdge ⟨(v, z), hvw.trans hwz⟩, false)]
    rw [uLiftPath_cons rfl, hvw', uLiftPath_cons rfl, hwz', uLiftPath_cons rfl,
      uLiftPath_nil]
    simp only [ordPos, ordNeg, liftGerm_true, liftGerm_false]
    congr 1
    congr 1
    congr 1
    congr 1
    apply Subtype.ext
    aesop

theorem uOrderHom_chain2_injective :
    Function.Injective (chain2 (uOrderHom  (a := a))) :=
  Finsupp.mapDomain_injective uOrderFace_injective

theorem uOrderHom_chain2_surjective :
    Function.Surjective (chain2 (uOrderHom  (a := a))) :=
  Finsupp.mapDomain_surjective uOrderFace_surjective

theorem uOrderHom_cycle_iff (c : OrdTri _ →₀ ℤ) :
    bdry2 _ (chain2 uOrderHom c) = 0 ↔
      bdry2 (orderCx (UOrder P a)) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective uOrderEdge_injective
    aesop
  grind

/-- Every actual universal-cover two-cycle has a unique finite cycle in the
constructed lifted-order complex as its preimage. -/
theorem exists_unique_uOrder_cycle (c : UF (orderCx P) a →₀ ℤ)
    (hc : bdry2 (uCover (orderCx P) a) c = 0) :
    ∃! d : OrdTri _ →₀ ℤ,
      chain2 uOrderHom d = c ∧ bdry2 (orderCx _) d = 0 := by
  obtain ⟨d, hd⟩ := uOrderHom_chain2_surjective c
  refine ⟨d, ⟨hd, (uOrderHom_cycle_iff d).mp (hd.symm ▸ hc)⟩, ?_⟩
  grind [uOrderHom_chain2_injective]

/-! Connectivity of the actual path-class universal-cover order complex. -/
def uOrderHomInv : Hom (uCover (orderCx P) a) (orderCx (UOrder P a)) :=
  homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩

theorem uOrderHomInv_vertex (v : UOrder P a) : uOrderHomInv.onV v = v :=
  homInv_onV_comp uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ v

theorem uOrderHomInv_path (p : List ((orderCx (UOrder P a)).E × Bool)) :
    mapPath uOrderHomInv (mapPath uOrderHom p) = p :=
  mapPath_homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ p

/-- The actual lifted-order complex is connected, without any connectivity assumption
on the original poset: path classes use only the component of the chosen base point. -/
theorem uOrder_complex_isConnected : IsConnected (orderCx (UOrder P a)) := by
  intro v w
  obtain ⟨p, hp⟩ := isConnected_univCover   v w
  refine ⟨mapPath uOrderHomInv p, ?_⟩
  simpa  [uOrderHomInv_vertex] using isPath_mapPath uOrderHomInv hp

/-- Actual loops in the lifted-order complex contract, by the inverse of the
constructed cellular comparison with the path-class universal cover. -/
theorem uOrder_complex_simplyConnected : SimplyConnected (orderCx (UOrder P a)) := by
  intro v p hp
  have hi := mapPath_htpy uOrderHomInv (simplyConnected_univCover   v
    _ (isPath_mapPath uOrderHom hp))
  simp_all [uOrderHomInv_path, uOrderHomInv_vertex]

/-! The actual lifted three-boundary under the universal-cover order identification. -/
def uOrderTet (t : OrdTet (UOrder P a)) : UOrdTet P a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1,
    uOrderEnd t.1.2.2.1, uOrderEnd t.1.2.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2.1,
    uOrderEnd_monotone t.2.2.2⟩), rfl⟩

/-- The four actual lifted faces have precisely the alternating nerve boundary. -/
theorem uOrderTet_boundary (t : OrdTet (UOrder P a)) :
    Finsupp.mapDomain uOrderFace (ordTetBoundary t) = uOrdTetBoundary (uOrderTet t) := by
  obtain ⟨⟨v, w, z, r⟩, hvw, hwz, hzr⟩ := t
  let t : OrdTet _ := ⟨(v, w, z, r), hvw, hwz, hzr⟩
  have h0 : uOrderFace ⟨(w, z, r), hwz, hzr⟩ = uOrdTetFace0 (uOrderTet t) := by
    apply Subtype.ext
    exact Prod.ext hvw.2.symm (Subtype.ext rfl)
  have h1 : uOrderFace ⟨(v, z, r), hvw.trans hwz, hzr⟩ =
      uOrdTetFace1 (uOrderTet t) := rfl
  have h2 : uOrderFace ⟨(v, w, r), hvw, hwz.trans hzr⟩ =
      uOrdTetFace2 (uOrderTet t) := rfl
  have h3 : uOrderFace ⟨(v, w, z), hvw, hwz⟩ = uOrdTetFace3 (uOrderTet t) := rfl
  have hsub (x y : OrdTri (UOrder P a) →₀ ℤ) :
      Finsupp.mapDomain uOrderFace _ =
        _ :=
    (Finsupp.lmapDomain ℤ ℤ uOrderFace).map_sub x y
  simp  [ordTetBoundary, hsub, Finsupp.mapDomain_add, uOrdTetBoundary]
  grind

/-- The cellular comparison commutes with the full actual universal-cover three-boundary. -/
theorem uOrderHom_ordBoundary3 (c : OrdTet (UOrder P a) →₀ ℤ) :
    chain2 uOrderHom (ordBoundary3 c) = uOrdBoundary3 (Finsupp.mapDomain uOrderTet c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
    rw [ordBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain uOrderFace _ = _
    rw [uOrderTet_boundary, Finsupp.mapDomain_single, uOrdBoundary3,
      Finsupp.linearCombination_single]

/-- Genuine finite three-chains lift to genuine finite lifted-order three-chains. -/
theorem exists_uOrder_three_chain (c : UOrdTet P a →₀ ℤ) :
    ∃ d : OrdTet (UOrder P a) →₀ ℤ, Finsupp.mapDomain uOrderTet d = c :=
  Finsupp.mapDomain_surjective (by
    rintro ⟨⟨v, t⟩, hv⟩
    have hv' : uOrderEnd v = t.1.1 := hv
    let h  := hv'.le.trans t.2.1
    let w := uOrderStep v t.1.2.1 h
    let h' : uOrderEnd w ≤ t.1.2.2.1 := (uOrderStep_end v _ h).le.trans t.2.2.1
    let z := uOrderStep w t.1.2.2.1 h'
    let h''  := (uOrderStep_end w _ h').le.trans t.2.2.2
    let r := uOrderStep z t.1.2.2.2 h''
    exact ⟨⟨(v, w, z, r), uOrderStep_le v _ h, uOrderStep_le w _ h',
      uOrderStep_le z _ h''⟩, Subtype.ext (Prod.ext rfl (Subtype.ext
      (Prod.ext hv (Prod.ext (uOrderStep_end v _ h)
        (Prod.ext (uOrderStep_end w _ h') (uOrderStep_end z _ h''))))))⟩) c

end FiniteChains.Comb
namespace FiniteChains.Comb.IsPosetCover
/-! A punctured lower link stays in the sheet of its specified lifted top cell. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)

def puncturedLowerOrderIso v a :
    {p : P // p < v ∧ f p ≠ a} ≃o {q : Q // q < f v ∧ q ≠ a} where
  toFun p := ⟨f p.1, hf.strictMono p.2.1, p.2.2⟩
  invFun q := ⟨(hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).1,
    (hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).2, by
      grind [lowerIntervalLift]⟩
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
  exact hi.postcomp_orderIso (hf.puncturedLowerOrderIso v a)

end FiniteChains.Comb.IsPosetCover
