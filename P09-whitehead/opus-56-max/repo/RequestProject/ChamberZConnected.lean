module

public import RequestProject.StrictOrderComplex
public import RequestProject.OrderComplexPi1Transfer

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
instance cylP_partialOrder {X S : Type u} [PartialOrder X] [PartialOrder S]
    (a : S →o X) : PartialOrder (CylP a) :=
  { (inferInstance : Preorder (CylP a)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · trivial
      · trivial
      · exact congrArg Sum.inr (le_antisymm hpq hqp) }

instance coneAdj_partialOrder {P T : Type u} [PartialOrder P] (S : T → P → Prop) :
    PartialOrder (ConeAdj S) :=
  { (inferInstance : Preorder (ConeAdj S)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · trivial
      · trivial
      · exact congrArg Sum.inr hpq }

theorem cylP_isConnected {X S : Type u} [Preorder X] [Preorder S]
    (a : S →o X) (hc : IsConnected (orderCx X)) : IsConnected (orderCx (CylP a)) := by
  intro p q
  obtain ⟨l, hl⟩ := hc _ _
  exact (orderComponentLabel_eq_iff _ _).mp
    ((orderComponentLabel_eq_of_le (le_cylIn_cylRetr  a p)).trans
      (((orderComponentLabel_eq_iff _ _).mpr (⟨_, isPath_mapPath (orderCxMap _ (cylIn_monotone a)) hl⟩)).trans
        (orderComponentLabel_eq_of_le (le_cylIn_cylRetr  a q)).symm))

theorem coneAdj_isConnected {P T : Type u} [Preorder P] (S : T → P → Prop)
    (hc : IsConnected (orderCx P)) (hs : ∀ t, ∃ p, S t p) :
    IsConnected (orderCx (ConeAdj S)) := by
  have hv : ∀ v , ∃ p : P,
      orderComponentLabel _ v = orderComponentLabel _ (ConeAdj.inc (S := S) p) := by
    intro v
    cases v with
    | inl p => aesop
    | inr t =>
      obtain ⟨p, hp⟩ := hs t
      exact ⟨p, (orderComponentLabel_eq_of_le (ConeAdj.inc_le_apex_of_mem hp)).symm⟩
  intro v w
  obtain ⟨p, hp⟩ := hv v
  obtain ⟨q, hq⟩ := hv w
  obtain ⟨l, hl⟩ := hc p q
  exact (orderComponentLabel_eq_iff _ _).mp
    (hp.trans (((orderComponentLabel_eq_iff _ _).mpr (⟨_, isPath_mapPath (orderCxMap _ (ConeAdj.inc_monotone )) hl⟩)).trans hq.symm))

variable {P T R : Type u} [PartialOrder P] [PartialOrder R] {S : T → P → Prop}

def coneAdjBaseSet : Set (ConeAdj S) := Set.range (ConeAdj.inc (S := S))

theorem coneAdjBaseSet_down_closed {p q : ConeAdj S}
    (hq : q ∈ coneAdjBaseSet) (hpq : p ≤ q) : p ∈ coneAdjBaseSet := by
  obtain ⟨r, rfl⟩ := hq
  cases p with
  | inl p => exact ⟨p, rfl⟩
  | inr t => exact hpq.elim

def coneAdjBaseOrderIso : coneAdjBaseSet (S := S) ≃o P where
  toFun q := Classical.choose q.2
  invFun p := ⟨ConeAdj.inc p, ⟨p, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv p := Sum.inl.inj (Classical.choose_spec
    (show ConeAdj.inc (S := S) p ∈ coneAdjBaseSet from ⟨p, rfl⟩))
  map_rel_iff' {q r} := by
    have h : ConeAdj.inc  (Classical.choose q.2) ≤
        ConeAdj.inc (S := S) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      grind
    exact h

def coneAdjCoverBaseEnd (f : R → ConeAdj S) :
    {r : R // f r ∈ coneAdjBaseSet} → P :=
  fun r => coneAdjBaseOrderIso ⟨f r.1, r.2⟩

theorem coneAdjCoverBaseEnd_isPosetCover (f : R → ConeAdj S) (hf : IsPosetCover f) :
    IsPosetCover (coneAdjCoverBaseEnd f) :=
  (hf.restriction f coneAdjBaseSet).postcomp_orderIso coneAdjBaseOrderIso

omit [PartialOrder R] in
theorem coneAdjCoverBaseEnd_spec (f : R → ConeAdj S)
    (r : {r : R // f r ∈ coneAdjBaseSet}) :
    ConeAdj.inc (coneAdjCoverBaseEnd f r) = f r.1 := Classical.choose_spec r.2

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! The degree-one dictionary for actual order chains and their finite prisms. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

def ordNerveChain0 : (P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun p => FreeAbelianGroup.of [p])

theorem ordNerveChain0_bdry1 (c : OrdEdge P →₀ ℤ) :
    ordNerveChain0 (bdry1 (orderCx P) c) = Nerve.bdry (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    rw [bdry1_single]
    simp [ordNerveChain0, ordNerveChain1, orderCx, Nerve.bdryOn]

theorem ordNerveChain1_mem_inc (c : OrdEdge P →₀ ℤ) :
    ordNerveChain1 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => aesop
  | single e n =>
    simp  [ordNerveChain1]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    grind

theorem ordNerveChain1_lengthProjection (c : OrdEdge P →₀ ℤ) :
    Nerve.lengthProjection 2 (ordNerveChain1 c) = ordNerveChain1 c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n => simp [ordNerveChain1]

theorem ordNerveChain1_chain1 (f : P → Q) (hf : Monotone f) (c : OrdEdge P →₀ ℤ) :
    ordNerveChain1 (chain1 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
    change ordNerveChain1 (Finsupp.mapDomain _
      _) = _
    simp [ordNerveChain1, orderCxMap]

/-! Naturality of genuine lifted tetrahedra, including the transported first face. -/
def uOrdTetMap (f : P → Q) (hf : Monotone f) (a : P) (t : UOrdTet P a) : UOrdTet Q (f a) :=
  ⟨(@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) t.1.1, ordTetMap f hf t.1.2), by
    rw [endV_univLiftV, t.2]
    rfl⟩

theorem uOrdTetMap_face0 (f : P → Q) (hf : Monotone f) (a : P) (t : UOrdTet P a) :
    univLiftF a (orderCxMap f hf) (uOrdTetFace0 t) = uOrdTetFace0 (uOrdTetMap f hf a t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact univLiftV_extend a _ (eb := ordPos t.1.2.2.1)
       t.2
  · rfl

theorem uOrdTetMap_boundary (f : P → Q) (hf : Monotone f) (a : P) (t : UOrdTet P a) :
    Finsupp.mapDomain (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
      (uOrdTetBoundary t) = uOrdTetBoundary (uOrdTetMap f hf a t) := by
  let L : (_ →₀ ℤ) →ₗ[ℤ] (UF (orderCx Q) (f a) →₀ ℤ) :=
    Finsupp.lmapDomain ℤ ℤ (@univLiftF _ _ a (orderCxMap f hf))
  change L _ = _
  simp  [uOrdTetBoundary]
  simp  [L]
  rw [uOrdTetMap_face0]
  rfl

theorem univLift_uOrdBoundary3 (f : P → Q) (hf : Monotone f) (a : P)
    (y : UOrdTet P a →₀ ℤ) :
    chain2 (univLift (orderCx P) (orderCxMap f hf) a) (uOrdBoundary3 y) =
      uOrdBoundary3 (Finsupp.mapDomain (uOrdTetMap f hf a) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
    rw [uOrdBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain (@univLiftF _ _ a _)
      (uOrdTetBoundary t) = _
    rw [uOrdTetMap_boundary, Finsupp.mapDomain_single, uOrdBoundary3,
      Finsupp.linearCombination_single]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Genuine finite triangle fillings for two-leg order contractions in degree one. -/
variable {P : Type u} [PartialOrder P]

def normalizedStrictChain1 (g : P → P) (hg : Monotone g) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge P →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap g hg)).comp (chain1 (strictOrderIncl P)))

theorem normalizedStrictChain1_single (g : P → P) (hg : Monotone g)
    (e : StrictOrdEdge P) (n : ℤ) :
    normalizedStrictChain1 g hg (Finsupp.single e n) =
      n • normalizeOrdEdge ⟨(g e.1.1, g e.1.2), hg e.2.le⟩ := by
  change normalizeOrdChain1 (Finsupp.mapDomain _
    (Finsupp.mapDomain _ _)) = _
  aesop

theorem normalizedStrictChain1_id (c : StrictOrdEdge P →₀ ℤ) :
    normalizedStrictChain1 id monotone_id c = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => grind
  | single e n =>
    rw [normalizedStrictChain1_single]
    simp [normalizeOrdEdge, e.2.ne]

theorem normalizedStrictChain1_zero_of_comparable_equal
    (g : P → P) (hg : Monotone g) (he : ∀ {a b : P}, a ≤ b → g a = g b)
    (c : StrictOrdEdge P →₀ ℤ) : normalizedStrictChain1 g hg c = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => grind
  | single e n =>
    rw [normalizedStrictChain1_single]
    simp [normalizeOrdEdge, he e.2.le]

theorem strict_oneCycle_comparable_boundary (g h : P → P)
    (hg : Monotone g) (hh : Monotone h) (hgh : ∀ x, g x ≤ h x)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ,
      bdry2 (strictOrderCx P) y = normalizedStrictChain1 h hh c -
        normalizedStrictChain1 g hg c := by
  let w := chain1 (strictOrderIncl P) c
  let p := Nerve.prism g h (ordNerveChain1 w)
  let b := Nerve.lengthProjection 3 p
  refine ⟨normalizeOrdChain2 (decodeOrdNerve2 b), ?_⟩
  rw [bdry2_normalizeOrdChain2, (by
    apply ordNerveChain1_injective
    rw [ordNerveChain1_bdry2, ordNerveChain2_decode (Nerve.lengthProjection_mem_inc _ (Nerve.prism_mem_inc hg hh hgh (ordNerveChain1_mem_inc w))), (Nerve.lengthProjection_idempotent _ _), map_sub, ← Nerve.lengthProjection_bdry, (by
    simpa [(by
    rw [← ordNerveChain0_bdry1, (by
    rw [bdry1_chain1, hc, map_zero] : bdry1 _ w = 0), map_zero] : Nerve.bdry (ordNerveChain1 w) = 0)] using Nerve.bdry_prism_add_prism_bdry g h (ordNerveChain1 w) : Nerve.bdry p = _), map_sub,
      ← ordNerveChain1_chain1 h hh, ← ordNerveChain1_chain1 g hg,
      ordNerveChain1_lengthProjection, ordNerveChain1_lengthProjection] : bdry2 (orderCx P) (decodeOrdNerve2 b) =
      chain1 (orderCxMap h hh) w - chain1 (orderCxMap g hg) w), map_sub]
  rfl

theorem strict_oneCycle_boundary_of_roof_collapse (g h : P → P)
    (hg : Monotone g) (hh : Monotone h) (hgi : ∀ x, g x ≤ x)
    (hgh : ∀ x, g x ≤ h x) (he : ∀ {a b : P}, a ≤ b → h a = h b)
    (c : StrictOrdEdge P →₀ ℤ) (hc : bdry1 (strictOrderCx P) c = 0) :
    ∃ y : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) y = c := by
  obtain ⟨y, hy⟩ := strict_oneCycle_comparable_boundary g id hg monotone_id hgi c hc
  obtain ⟨z, hz⟩ := strict_oneCycle_comparable_boundary g h hg hh hgh c hc
  refine ⟨y - z, ?_⟩
  rw [map_sub, hy, hz, normalizedStrictChain1_id,
    normalizedStrictChain1_zero_of_comparable_equal h hh he]
  abel

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Finite chains and cycles on an actual induced subposet. -/
variable {P : Type u} [PartialOrder P] (S : Set P)

def ordSubposetIncl : Hom (orderCx S) (orderCx P) :=
  orderCxMap Subtype.val (fun _ _ h => h)

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_ordSubposet_cycle (c : OrdTri P →₀ ℤ)
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ d : OrdTri S →₀ ℤ,
      chain2 (ordSubposetIncl S) d = c ∧ bdry2 (orderCx S) d = 0 :=
  exists_cycle_lift _ (by
    intro a b h
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun e : OrdEdge P => e.1.1) h
    · exact congrArg (fun e : OrdEdge P => e.1.2) h : Function.Injective (ordSubposetIncl S).onE) (by
    intro a b h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun t : OrdTri P => t.1.1) h
    · apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun t : OrdTri P => t.1.2.1) h
      · exact congrArg (fun t : OrdTri P => t.1.2.2) h) c
    (fun t ht => (by
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨(⟨t.1.1, ha⟩, ⟨t.1.2.1, hb⟩, ⟨t.1.2.2, hc⟩), t.2⟩,
          Subtype.ext rfl⟩ : t ∈ Set.range (ordSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S).mpr (hs t ht)) hc

end FiniteChains.Comb
namespace FiniteChains.Comb
open FreeAbelianGroup
/-! Recovering genuine cellular one-cycles from homogeneous increasing nerve cycles. -/
variable {P : Type u} [PartialOrder P]

def decodeOrdVertexList : List P → P →₀ ℤ
  | [a] => Finsupp.single a 1
  | _ => 0

def decodeOrdNerve0 : Nerve.Ch P →+ (P →₀ ℤ) := lift decodeOrdVertexList

omit [PartialOrder P] in
theorem decodeOrdNerve0_encode (c : P →₀ ℤ) :
    decodeOrdNerve0 (ordNerveChain0 c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single p n => simp [ordNerveChain0, decodeOrdNerve0, decodeOrdVertexList]

omit [PartialOrder P] in
theorem ordNerveChain0_injective : Function.Injective (ordNerveChain0 (P := P)) := by
  intro c d h
  simpa  [decodeOrdNerve0_encode] using congrArg decodeOrdNerve0 h

theorem ordNerveChain1_cycle_iff (c : OrdEdge P →₀ ℤ) :
    Nerve.bdry (ordNerveChain1 c) = 0 ↔ bdry1 (orderCx P) c = 0 := by
  rw [← ordNerveChain0_bdry1]
  exact ⟨fun h => ordNerveChain0_injective  (h.trans (map_zero _).symm),
    fun h => by simp_all⟩

theorem ordNerveChain1_decode {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain1 (decodeOrdNerve1 c) = Nerve.lengthProjection 2 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve1_of]
    classical
    cases l with
    | nil => rfl
    | cons a l =>
      cases l with
      | nil => rfl
      | cons b l =>
        cases l <;> simp_all [decodeOrdEdgeList, ordNerveChain1]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => grind

end FiniteChains.Comb
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! Cellular two-cycle generation for the actual modified-chamber poset. -/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {M : CayGroup A → Prop} {att : NeSpx A →o X}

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

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb Nerve
/-! Exactness in degree two of the full cellular nerve of the actual Davis poset. -/

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Every cellular two-cycle in the actual Davis complex is the boundary of a finitely
 supported cellular three-chain. This keeps the three-cells of the full nerve. -/
theorem exists_cellular_bdry3_of_cycle_davis (A : CommRel V)
    (z : OrdTri (Sph A) →₀ ℤ) (hz : Comb.bdry2 (orderCx (Sph A)) z = 0) :
    ∃ y : OrdTet (Sph A) →₀ ℤ, ordBoundary3 y = z := by
  obtain ⟨y, hy, hdy⟩ := exists_bdry_eq_of_cycle_davis A (ordNerveChain2_mem_inc z)
    ((ordNerveChain2_cycle_iff z).mpr hz)
  refine ⟨decodeOrdNerve3 y, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hy,
    ← lengthProjection_bdry, hdy, ordNerveChain2_lengthProjection]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}
  {X : Type u} [Preorder X] [Nonempty X] {M : CayGroup A → Prop}
  {att : NeSpx A →o X}

omit [Fintype V] [Nonempty X] in
theorem zChamber_reachable (hc : IsConnected (orderCx X)) (w : CayGroup A)
    {p q : Zpos A X M att} (hp : InZChamber w p) (hq : InZChamber w q) :
    Reach (orderCx (Zpos A X M att)) p q := by
  classical
  apply (orderComponentLabel_eq_iff p q).mp
  by_cases hw : M w
  · let rp := zChamberRetr hw ⟨p, hp⟩
    let rq := zChamberRetr hw ⟨q, hq⟩
    obtain ⟨x, hx⟩ := zChamberRetr_mem hw ⟨p, hp⟩
    obtain ⟨y, hy⟩ := zChamberRetr_mem hw ⟨q, hq⟩
    have hpx := orderComponentLabel_eq_of_le
      (show rp.1 ≤ p from zChamberRetr_le hw ⟨p, hp⟩)
    have hqy := orderComponentLabel_eq_of_le
      (show rq.1 ≤ q from zChamberRetr_le hw ⟨q, hq⟩)
    have hm : Monotone (zNew  (att := att) ⟨w, hw⟩) :=
      fun _ _ h => ⟨rfl, h⟩
    obtain ⟨l, hl⟩ := hc x y
    have hr : Reach (orderCx (Zpos A X M att))
        (zNew (att := att) ⟨w, hw⟩ x) (zNew (att := att) ⟨w, hw⟩ y) :=
      ⟨_, isPath_mapPath (orderCxMap _ hm) hl⟩
    have hxy := (orderComponentLabel_eq_iff _ _).mpr hr
    grind
  · exact (orderComponentLabel_eq_of_le (zApex_le hw hp)).symm.trans
      (orderComponentLabel_eq_of_le (zApex_le hw hq))

/-- Connectivity follows from the connected base and the actual nonempty attaching
intersections, by induction on chamber word length. -/
theorem zpos_isConnected (hc : IsConnected (orderCx X)) :
    IsConnected (orderCx (Zpos A X M att)) := by
  classical
  obtain ⟨b, hb⟩ := (by
    classical
    by_cases hw : M 1
    · exact ⟨zNew ⟨1, hw⟩ (Classical.choice inferInstance), rfl⟩
    · exact ⟨_, inZChamber_zApex hw⟩ : ∃ p : Zpos A X M att, InZChamber 1 p)
  have hr : ∀ n w, RACG.clen A w = n → ∀ p ,
      InZChamber w p → orderComponentLabel _ p = orderComponentLabel _ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw p hp
      by_cases hw1 : w = 1
      · subst w
        exact (orderComponentLabel_eq_iff _ _).mpr (zChamber_reachable hc 1 hp hb)
      · obtain ⟨j, hj⟩ := exists_zJSet  (M := M) (att := att) hw1
        have hjw := zJSet_imp_inZChamber hj
        obtain ⟨y, hy, hjy⟩ := (mem_shorter_zchamber_iff hjw).2 hj
        exact ((orderComponentLabel_eq_iff _ _).mpr
          (zChamber_reachable hc w hp hjw)).trans (ih _ (by omega) y rfl j hjy)
  intro p q
  obtain ⟨w, hw⟩ := exists_inZChamber p
  obtain ⟨v, hv⟩ := exists_inZChamber q
  exact (orderComponentLabel_eq_iff _ _).mp
    ((hr _ w rfl p hw).trans (hr _ v rfl q hv).symm)

end FiniteChains.Davis
