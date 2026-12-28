module

public import RequestProject.StrictOrderComplex

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
/-! Finite chains and cycles on an actual induced subposet. -/
variable {P : Type u} [PartialOrder P] (S : Set P)

def strictSubposetIncl : Hom (strictOrderCx S) (strictOrderCx P) :=
  strictOrderCxMap Subtype.val fun _ _ h => h

theorem strictSubposetIncl_onE_injective :
    Function.Injective (strictSubposetIncl S).onE := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e  => e.1.1) h
  · exact congrArg (fun e  => e.1.2) h

theorem strictSubposetIncl_onF_injective :
    Function.Injective (strictSubposetIncl S).onF := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun t  => t.1.1) h
  · apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun t  => t.1.2.1) h
    · exact congrArg (fun t  => t.1.2.2) h

/-- A triangle is in the induced subcomplex exactly when its three vertices lie in it. -/
theorem strictSubposetIncl_onF_range (t : StrictOrdTri P) :
    t ∈ Set.range (strictSubposetIncl S).onF ↔
      t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1.1.2, a.1.2.1.2, a.1.2.2.2⟩
  · intro hh
    exact ⟨⟨(⟨t.1.1, hh.1⟩, ⟨t.1.2.1, hh.2.1⟩, ⟨t.1.2.2, hh.2.2⟩), t.2⟩,
      Subtype.ext rfl⟩

/-- Every finite chain supported on the actual subcomplex is the image of a finite
chain on that subcomplex. If it is a cycle, its unique lift is a cycle too. -/
theorem exists_strictSubposet_cycle (c : StrictOrdTri P →₀ ℤ)
    (hs : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S)
    (hc : bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri S →₀ ℤ,
      chain2 (strictSubposetIncl S) d = c ∧ bdry2 (strictOrderCx S) d = 0 :=
  exists_cycle_lift _ (strictSubposetIncl_onE_injective S) (strictSubposetIncl_onF_injective S) c
    (fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht)) hc

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Actual cellular maps into a pulled-back ordered cover.

-/
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
  (f : P → Q) (hf : IsPosetCover f) (g : R → Q) (hg : Monotone g)

def strictPullbackOriginal :
    Hom (strictOrderCx (PosetCoverPullback f g)) (orderCx P) :=
  (orderCxMap _ (posetPullbackOriginal_monotone f g)).comp
    (strictOrderIncl _)

def strictPullbackProjection :
    Hom (strictOrderCx (PosetCoverPullback f g)) (strictOrderCx R) :=
  strictOrderCxMap _ (hf.pullback g hg).strictMono

omit [PartialOrder Q] in
theorem pullback_lt {a b : PosetCoverPullback f g}
    (hp : a.1.1 ≤ b.1.1) (hr : a.1.2 < b.1.2) : a < b := lt_iff_le_not_ge.mpr ⟨⟨hp, hr.le⟩, fun h => (not_le_of_gt hr) h.2⟩

variable {K : Complex2.{u}} (r : Hom K (orderCx P)) (s : Hom K (strictOrderCx R))
  (h : (orderCxMap f hf.mono).comp r =
    (orderCxMap g hg).comp ((strictOrderIncl R).comp s))

def strictPullbackVertex (a : K.V) : PosetCoverPullback f g :=
  ⟨(r.onV a, s.onV a), congrArg (fun k : Hom K _ => k.onV a) h⟩

def strictPullbackEdge (e : K.E) : StrictOrdEdge (PosetCoverPullback f g) := by
  have he := congrArg (fun k : Hom K (orderCx Q) => k.onE e) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onE e).1.1, (s.onE e).1.1), congrArg (fun x : OrdEdge Q => x.1.1) he⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onE e).1.2, (s.onE e).1.2), congrArg (fun x : OrdEdge Q => x.1.2) he⟩
  exact ⟨(a, b), pullback_lt f g (r.onE e).2 (s.onE e).2⟩

def strictPullbackFace (t : K.F) : StrictOrdTri (PosetCoverPullback f g) := by
  have ht := congrArg (fun k : Hom K (orderCx Q) => k.onF t) h
  let a : PosetCoverPullback f g :=
    ⟨((r.onF t).1.1, (s.onF t).1.1), congrArg (fun x : OrdTri Q => x.1.1) ht⟩
  let b : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.1, (s.onF t).1.2.1), congrArg (fun x : OrdTri Q => x.1.2.1) ht⟩
  let c : PosetCoverPullback f g :=
    ⟨((r.onF t).1.2.2, (s.onF t).1.2.2), congrArg (fun x : OrdTri Q => x.1.2.2) ht⟩
  exact ⟨(a, b, c), pullback_lt f g (r.onF t).2.1 (s.onF t).2.1,
    pullback_lt f g (r.onF t).2.2 (s.onF t).2.2⟩

theorem strictPullbackEdge_first e :
    (strictPullbackOriginal f g).onE (strictPullbackEdge f hf g hg r s h e) = r.onE e := rfl

theorem strictPullbackEdge_second e :
    (strictPullbackProjection f hf g hg).onE (strictPullbackEdge f hf g hg r s h e) =
      s.onE e := rfl

theorem strictPullbackFace_first t :
    (strictPullbackOriginal f g).onF (strictPullbackFace f hf g hg r s h t) = r.onF t := rfl

theorem strictPullbackFace_second t :
    (strictPullbackProjection f hf g hg).onF (strictPullbackFace f hf g hg r s h t) =
      s.onF t := rfl

theorem list_eq_of_two_maps  (p : A → B) (q : A → C)
    (hi : ∀ x y, p x = p y → q x = q y → x = y)
    (l m : List A) (hp : l.map p = m.map p) (hq : l.map q = m.map q) : l = m := by
  induction l generalizing m with
  | nil => simp_all
  | cons x l ih =>
      cases m <;> grind

theorem pullback_germ_ext
    (x y : (strictOrderCx _).E × Bool)
    (hp : ((strictPullbackOriginal f g).onE x.1, x.2) =
      ((strictPullbackOriginal f g).onE y.1, y.2))
    (hq : ((strictPullbackProjection f hf g hg).onE x.1, x.2) =
      ((strictPullbackProjection f hf g hg).onE y.1, y.2)) : x = y := by
  refine Prod.ext ?_ (congrArg (fun e  => e.2) hp)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e  => e.1.1.1) hp)
      (congrArg (fun e  => e.1.1.1) hq)
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun e  => e.1.1.2) hp)
      (congrArg (fun e  => e.1.1.2) hq)

/-- Two genuinely commuting cellular maps produce a cellular map into the
actual ordered fibre product. Its attaching paths follow from both projections. -/
def strictOrderPullbackHom :
    Hom K (strictOrderCx (PosetCoverPullback f g)) where
  onV := strictPullbackVertex f hf g hg r s h
  onE := strictPullbackEdge f hf g hg r s h
  onF := strictPullbackFace f hf g hg r s h
  src_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.src_onE e) (s.src_onE e)
  tgt_onE e := by
    apply Subtype.ext
    exact Prod.ext (r.tgt_onE e) (s.tgt_onE e)
  base_onF t := by
    apply Subtype.ext
    exact Prod.ext (r.base_onF t) (s.base_onF t)
  att_onF t := by
    apply list_eq_of_two_maps
      _
      _
      (pullback_germ_ext f hf g hg)
    · rw [← (strictPullbackOriginal f g).att_onF, strictPullbackFace_first]
      simpa  [Function.comp_def, strictPullbackEdge_first]
        using r.att_onF t
    · rw [← (strictPullbackProjection f hf g hg).att_onF, strictPullbackFace_second]
      simpa  [Function.comp_def, strictPullbackEdge_second]
        using s.att_onF t

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Normalization preserves the coefficients of all genuine order simplices. -/

variable {P : Type} [PartialOrder P]

def ordTriangleCoefficient (t : OrdTri P) : Nerve.Ch P →+ ℤ := by
  classical
  exact FreeAbelianGroup.lift fun l =>
    if l = [t.1.1, t.1.2.1, t.1.2.2] then 1 else 0

/-- Reading a flag coefficient in the full nerve agrees with reading its cellular coordinate. -/
theorem ordTriangleCoefficient_encode t (c : OrdTri P →₀ ℤ) :
    ordTriangleCoefficient t (ordNerveChain2 c) = c t := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single w n =>
    have he : [w.1.1, w.1.2.1, w.1.2.2] = [t.1.1, t.1.2.1, t.1.2.2] ↔ w = t := by
      constructor
      · intro h
        apply Subtype.ext
        simp only [List.cons.injEq, and_true] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · rintro rfl
        rfl
    simp [ordNerveChain2, ordTriangleCoefficient, FreeAbelianGroup.lift_apply_of,
      Finsupp.single_apply, he]

theorem normalizeOrdChain2_apply c t :
    normalizeOrdChain2 c t = c ((strictOrderIncl P).onF t) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single w n =>
    rw [normalizeOrdChain2_single]
    by_cases hw : w.1.1 < w.1.2.1 ∧ w.1.2.1 < w.1.2.2
    · have he : (⟨w.1, hw⟩ : StrictOrdTri P) = t ↔ w = (strictOrderIncl P).onF t := by
        constructor <;> intro h <;> apply Subtype.ext
        · exact congrArg (fun u : StrictOrdTri P => u.val) h
        · exact congrArg (fun u : OrdTri P => u.val) h
      simp [normalizeOrdTriangle, hw, Finsupp.single_apply, he]
    · have he : w ≠ (strictOrderIncl P).onF t := by
        intro h
        apply hw
        simpa [h, strictOrderIncl] using t.2
      simp [normalizeOrdTriangle, hw, he]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Explicit finite cellular prisms for two monotone maps with different
source and target posets. Proof terms only; not compiled. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (f g : P → Q) (hf : Monotone f) (hg : Monotone g) (hfg : ∀ x, f x ≤ g x)

def ordMapPrismEdge (e : OrdEdge P) : OrdTri Q →₀ ℤ :=
  Finsupp.single ⟨(f e.1.1, g e.1.1, g e.1.2), hfg _, hg e.2⟩ 1 -
  Finsupp.single ⟨(f e.1.1, f e.1.2, g e.1.2), hf e.2, hfg _⟩ 1

def ordMapPrismTriangle (t : OrdTri P) : OrdTet Q →₀ ℤ :=
  Finsupp.single ⟨(f t.1.1, g t.1.1, g t.1.2.1, g t.1.2.2),
    hfg _, hg t.2.1, hg t.2.2⟩ 1 -
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, g t.1.2.1, g t.1.2.2),
    hf t.2.1, hfg _, hg t.2.2⟩ 1 +
  Finsupp.single ⟨(f t.1.1, f t.1.2.1, f t.1.2.2, g t.1.2.2),
    hf t.2.1, hf t.2.2, hfg _⟩ 1

def ordMapPrism1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] OrdTri Q →₀ ℤ :=
  Finsupp.linearCombination ℤ (ordMapPrismEdge f g hf hg hfg)

def ordMapPrism2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] OrdTet Q →₀ ℤ :=
  Finsupp.linearCombination ℤ (ordMapPrismTriangle f g hf hg hfg)

theorem ordMapPrism_identity (c : OrdTri P →₀ ℤ) :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) c) =
    chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add]
    rw [add_add_add_comm, hc, hd]
    abel
  | single t n =>
    simpa [ordMapPrism2, Comb.bdry2, smul_sub] using (congrArg (fun z  => n • z)
      (by
        simp [ordMapPrismTriangle, ordMapPrism1, ordMapPrismEdge, ordBoundary3,
          ordTetBoundary, Comb.bdry2, orderCx, pathChain, chain2]
        abel : ordBoundary3 (ordMapPrismTriangle f g hf hg hfg t) +
      ordMapPrism1 f g hf hg hfg (Comb.bdry2 (orderCx P) (Finsupp.single t 1)) =
    chain2 (orderCxMap g hg) (Finsupp.single t 1) -
      chain2 (orderCxMap f hf) (Finsupp.single t 1)))

/-- Actual finite tetrahedra comparing the images of a cellular cycle. -/
theorem ordMapPrism_cycle (c : OrdTri P →₀ ℤ) (hc : Comb.bdry2 (orderCx P) c = 0) :
    ordBoundary3 (ordMapPrism2 f g hf hg hfg c) =
      chain2 (orderCxMap g hg) c - chain2 (orderCxMap f hf) c := by
  have h := ordMapPrism_identity f g hf hg hfg c
  simp_all

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Relative chains at a minimal vertex of an actual order complex. -/
variable {P : Type u} [PartialOrder P] (p : P)

def cornerTriangleEdge (t : OrdTri P) :
    (orderCx (Set.Ioi p)).E →₀ ℤ := by
  classical
  exact if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩, ⟨t.1.2.2, h.2.trans_le t.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (orderCx (Set.Ioi p)).E →₀ ℤ :=
  Finsupp.linearCombination ℤ (cornerTriangleEdge p)

def cornerTetrahedronTriangle (t : OrdTet P) :
    (orderCx (Set.Ioi p)).F →₀ ℤ := by
  classical
  exact if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩,
      ⟨t.1.2.2.1, h.2.trans_le t.2.2.1⟩,
      ⟨t.1.2.2.2, (h.2.trans_le t.2.2.1).trans_le t.2.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    (orderCx (Set.Ioi p)).F →₀ ℤ :=
  Finsupp.linearCombination ℤ (cornerTetrahedronTriangle p)

/-- Extracting a minimal corner from a three-boundary gives the negative boundary
of its actual upper-interval triangle chain. -/
theorem cornerTriangleEdge_ordTetBoundary
    (hp : ∀ v : P, v ≤ p → v = p) t :
    cornerChain2 p (ordTetBoundary t) =
      -bdry2 _ (cornerTetrahedronTriangle p t) := by
  classical
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
        cornerTetrahedronTriangle]
    · have hpb : p < b := lt_of_le_of_ne hab (Ne.symm hb)
      simp  [ordTetBoundary, cornerChain2]
      simp [cornerTriangleEdge,
        cornerTetrahedronTriangle, hpb, hpb.trans_le hbc, hb,
        bdry2, orderCx, pathChain]
      abel
  · simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
      cornerTetrahedronTriangle, ha, (by
      grind : b ≠ p)]

theorem cornerChain2_ordBoundary3 (hp : ∀ v : P, v ≤ p → v = p)
    c :
    cornerChain2 p (ordBoundary3 c) = -bdry2 _ (cornerChain3 p c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add, neg_add]
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        cornerTriangleEdge_ordTetBoundary p hp, cornerChain3,
        Finsupp.linearCombination_single, map_smul, smul_neg]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Forgetting the deck coordinate of the actual lifted three-boundary. -/
variable {P : Type u} [PartialOrder P] (a : P)

theorem hurewicz_uOrdTetBoundary t :
    hurewicz _ a (uOrdTetBoundary t) = ordTetBoundary t.1.2 := by
  have hs (c d : UF (orderCx P) a →₀ ℤ) :
      Finsupp.mapDomain (univProj (orderCx P) a).onF (c - d) =
        Finsupp.mapDomain (univProj (orderCx P) a).onF c -
          Finsupp.mapDomain (univProj (orderCx P) a).onF d :=
    (Finsupp.lmapDomain ℤ ℤ _).map_sub c d
  change Finsupp.mapDomain _ _ = _
  simp  [uOrdTetBoundary, hs, Finsupp.mapDomain_add]
  rfl

/-- Augmentation commutes with the actual degree-three cellular boundary. -/
theorem hurewicz_uOrdBoundary3 c :
    hurewicz _ a (uOrdBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (fun t : UOrdTet P a => t.1.2) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
      rw [uOrdBoundary3, Finsupp.linearCombination_single, map_smul,
        hurewicz_uOrdTetBoundary, Finsupp.mapDomain_single, ordBoundary3,
        Finsupp.linearCombination_single]

end FiniteChains.Comb
namespace FiniteChains.Comb.IsPosetCover
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)

/-- The actual unique lift of a strict edge from a specified actual source vertex. -/
def strictEdgeLiftFrom (e : StrictOrdEdge Q) v (hv : f v = e.1.1) :
    StrictOrdEdge P := by
  let h : f v ≤ e.1.2 := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.up v e.1.2 h)
  have hq : v ≤ q ∧ f q = e.1.2 := (Classical.choose_spec (hf.up v e.1.2 h)).1
  exact ⟨(v, q), lt_of_le_of_ne hq.1 (by
    grind)⟩

theorem strictEdgeLiftFrom_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftFrom e v hv) = e := by
  apply Subtype.ext
  grind [strictOrderCxMap, strictEdgeLiftFrom]

theorem strictEdgeLiftFrom_unique (e : StrictOrdEdge Q) v hv
    (r : StrictOrdEdge P) (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (hs : r.1.1 = v) : r = hf.strictEdgeLiftFrom e v hv := by
  apply Subtype.ext
  apply Prod.ext hs
  exact hf.up_inj  (hs ▸ r.2.le) (hf.strictEdgeLiftFrom e v hv).2.le (congrArg (fun s  => s.1.2)
    (hr.trans (hf.strictEdgeLiftFrom_projection e v hv).symm))

/-- The actual unique lift of a strict edge to a specified actual target vertex. -/
def strictEdgeLiftTo (e : StrictOrdEdge Q) v (hv : f v = e.1.2) :
    StrictOrdEdge P := by
  let h : e.1.1 ≤ f v := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.down v e.1.1 h)
  have hq : q ≤ v ∧ f q = e.1.1 := (Classical.choose_spec (hf.down v e.1.1 h)).1
  exact ⟨(q, v), lt_of_le_of_ne hq.1 (by
    grind)⟩

theorem strictEdgeLiftTo_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftTo e v hv) = e := by
  apply Subtype.ext
  all_goals grind [strictOrderCxMap, strictEdgeLiftTo]

theorem strictEdgeLiftTo_unique (e : StrictOrdEdge Q) v hv
    (r : StrictOrdEdge P) (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (ht : r.1.2 = v) : r = hf.strictEdgeLiftTo e v hv := by
  apply Subtype.ext
  apply Prod.ext
  · exact hf.down_inj  (ht ▸ r.2.le) (hf.strictEdgeLiftTo e v hv).2.le (congrArg (fun s  => s.1.1)
      (hr.trans (hf.strictEdgeLiftTo_projection e v hv).symm))
  trivial

end FiniteChains.Comb.IsPosetCover
section
namespace FiniteChains.Nerve
open FreeAbelianGroup

/-- The recursive list boundary is the alternating face sum in every degree. -/
theorem bdryOn_ofFn  n (v : Fin _ → P) :
    bdryOn (List.ofFn v) =
      ∑ i : Fin _, (-1) ^ i.val •
        of (List.ofFn fun j : Fin n => v (i.succAbove j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, bdryOn_cons, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_succ, pow_succ]
    rw [sub_eq_add_neg]
    simp

end FiniteChains.Nerve

namespace FiniteChains.Comb
open CategoryTheory FreeAbelianGroup
open scoped Simplicial
variable {P : Type} [PartialOrder P]

/-- An order-nerve simplex, with all its vertices retained in order. -/
def orderNerveVertexList  (s : ComposableArrows P n) : List P :=
  List.ofFn s.obj

theorem orderNerveVertexList_chain  (s : ComposableArrows P n) :
    List.IsChain (· ≤ ·) (orderNerveVertexList s) := by
  rw [orderNerveVertexList, List.isChain_iff_pairwise, List.pairwise_ofFn]
  intro i j hij
  exact s.monotone hij.le

theorem orderNerveVertexList_length  (s : ComposableArrows P n) :
    (orderNerveVertexList s).length = n + 1 := List.length_ofFn

theorem orderNerveVertexList_injective n :
    Function.Injective (orderNerveVertexList (P := P) (n := n)) := fun s t h => CategoryTheory.Functor.ext (congrFun (List.ofFn_injective h))

/-- Every increasing list of the required length is a genuine Mathlib simplex. -/
def orderNerveOfVertexList n (l : List P)
    (hl : List.IsChain (· ≤ ·) l) (hlen : l.length = n + 1) :
    ComposableArrows P n :=
  (show Monotone fun i : Fin _ => l[i.val]'(by omega) from by
      intro i j hij
      rcases hij.eq_or_lt with he | he
      · exact le_of_eq (congrArg fun k : Fin (n + 1) => l[k.val]'(by omega) he)
      · exact (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hl))
          i.val j.val (by omega) (by omega) he).functor

/-- Coefficient-preserving encoding, in arbitrary degree. -/
def orderNerveGradedEncode n :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun s => of (orderNerveVertexList s)

theorem orderNerveGradedEncode_single n (s : ComposableArrows P n) r :
    orderNerveGradedEncode n (Finsupp.single s r) = r • of (orderNerveVertexList s) :=
  Finsupp.linearCombination_single ℤ r s

def orderNerveGradedDecodeList n (l : List P) :
    ComposableArrows P n →₀ ℤ := by
  classical
  exact if h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    then Finsupp.single h.choose 1 else 0

def orderNerveGradedDecode n :
    Nerve.Ch P →ₗ[ℤ] ComposableArrows P n →₀ ℤ :=
  (lift (orderNerveGradedDecodeList n)).toIntLinearMap

theorem orderNerveGradedDecode_of n (l : List P) :
    orderNerveGradedDecode n (of l) = orderNerveGradedDecodeList n l :=
  lift_apply_of _ _

theorem orderNerveGradedDecodeList_vertexList n (s : ComposableArrows P n) :
    orderNerveGradedDecodeList n (orderNerveVertexList s) = Finsupp.single s 1 := by
  classical
  have h : ∃ t : ComposableArrows P n, orderNerveVertexList t = orderNerveVertexList s := ⟨s, rfl⟩
  grind [orderNerveGradedDecodeList, orderNerveVertexList_injective]

theorem orderNerveGradedDecode_encode n (c : ComposableArrows P n →₀ ℤ) :
    orderNerveGradedDecode n (orderNerveGradedEncode n c) = c := by
  induction c using Finsupp.induction_linear <;> simp_all [orderNerveGradedDecodeList_vertexList, orderNerveGradedDecode, orderNerveGradedEncode]

theorem orderNerveGradedEncode_injective n :
    Function.Injective (orderNerveGradedEncode (P := P) n) := by
  intro c d h
  simpa  [orderNerveGradedDecode_encode] using congrArg (orderNerveGradedDecode n) h

theorem orderNerveGradedEncode_decode (n : ℕ) {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    orderNerveGradedEncode n (orderNerveGradedDecode n c) = Nerve.lengthProjection (n + 1) c := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [orderNerveGradedDecode_of, Nerve.lengthProjection_of]
    by_cases hlen : l.length = n + 1
    · have he := (by
      apply List.ext_getElem
      · simp_all [orderNerveVertexList]
      · intro i hi hj
        simp only [orderNerveVertexList, List.getElem_ofFn]
        rfl : orderNerveVertexList (orderNerveOfVertexList n l hl hlen) = l)
      grind [orderNerveGradedDecodeList_vertexList, orderNerveGradedEncode_single]
    grind [orderNerveVertexList_length, orderNerveGradedDecodeList]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => grind

end FiniteChains.Comb

end
section
end
