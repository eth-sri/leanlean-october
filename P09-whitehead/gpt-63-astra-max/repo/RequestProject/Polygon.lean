module

public import RequestProject.SpineCorrections

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u v
open scoped Classical

namespace FiniteChains.Davis

open Comb Cell

section
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P] {vc : Fin M → κ} {ec : Fin M → ι}
  (hc : Compat vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-! The actual polygon disk lifted from each centre of a surface poset cover. -/

/-- A lifted copy of the polygon before its boundary sides are identified.
Different boundary positions may represent different points of the cover. -/
structure CoveredPolygon (v : PolygonCoverPole hc f) where
  V : Fin M → P
  W : Fin M → P
  E : Fin M → P
  D : Fin M → P
  G : Fin M → P
  F : Fin M → P
  R : Fin M → P
  T1 : Fin M → P
  T2 : Fin M → P
  I : Fin M → P
  projV : ∀ p, f (V p) = cV hc p
  projW : ∀ p, f (W p) = cW hc p
  projE : ∀ p, f (E p) = cE hc p
  projD : ∀ p, f (D p) = cD hc p
  projG : ∀ p, f (G p) = cG hc p
  projF : ∀ p, f (F p) = cF hc p
  projR : ∀ p, f (R p) = cR hc p
  projT1 : ∀ p, f (T1 p) = cT1 hc p
  projT2 : ∀ p, f (T2 p) = cT2 hc p
  projI : ∀ p, f (I p) = cI hc p
  ve : ∀ p, V p ≤ E p
  v1e : ∀ p, V (p + 1) ≤ E p
  vd : ∀ p, V p ≤ D p
  wd : ∀ p, W p ≤ D p
  vg : ∀ p, V p ≤ G p
  w1g : ∀ p, W (p + 1) ≤ G p
  wf : ∀ p, W p ≤ F p
  w1f : ∀ p, W (p + 1) ≤ F p
  cr : ∀ p, v.1 ≤ R p
  wr : ∀ p, W p ≤ R p
  et1 : ∀ p, E p ≤ T1 p
  d1t1 : ∀ p, D (p + 1) ≤ T1 p
  gt1 : ∀ p, G p ≤ T1 p
  gt2 : ∀ p, G p ≤ T2 p
  ft2 : ∀ p, F p ≤ T2 p
  dt2 : ∀ p, D p ≤ T2 p
  ri : ∀ p, R p ≤ I p
  fi : ∀ p, F p ≤ I p
  r1i : ∀ p, R (p + 1) ≤ I p

include hf in
/-- Every actual pole determines an actual lifted disk.  Only the proved
unique upper/lower interval lifting of a poset cover is used. -/
theorem exists_coveredPolygon v : Nonempty (CoveredPolygon hc f v) := by
  have up {x a b} (e : f x = a) (h : a ≤ b) := (hf.up x b (e.trans_le h)).exists
  have down {x a b} (e : f x = a) (h : b ≤ a) := (hf.down x b (h.trans_eq e.symm)).exists
  have lift {x y a b} (p : f x = a) (q : f y = b) (h : a ≤ b) : f x ≤ f y := by rwa [p, q]
  -- Lift the central fan, then the collar, moving across one incidence at a time.
  choose R cr r using fun p => up v.2 (cC_le_cR hc p)
  choose I ci i using fun p => up v.2 (ctr_lt_inn hc p).le
  have ri p := hf.le_of_le_above (cr p) (ci p) (lift (r p) (i p) (cR_le_cI hc p))
  have r1i p := hf.le_of_le_above (cr (p + 1)) (ci p) (lift (r (p + 1)) (i p) (cR1_le_cI hc p))
  choose W wr w using fun p => down (r p) (cW_le_cR hc p)
  choose F fi a using fun p => down (i p) (cF_le_cI hc p)
  have wf p := hf.le_of_le_below ((wr p).trans (ri p)) (fi p) (lift (w p) (a p) (cW_le_cF hc p))
  have w1f p := hf.le_of_le_below ((wr (p + 1)).trans (r1i p)) (fi p)
    (lift (w (p + 1)) (a p) (cW1_le_cF hc p))
  choose T2 ft2 t using fun p => up (a p) (cF_le_cT2 hc p)
  choose V vt2 b using fun p => down (t p) (cV_le_cT2 hc p)
  choose D dt2 d using fun p => down (t p) (cD_le_cT2 hc p)
  choose G gt2 g using fun p => down (t p) (cG_le_cT2 hc p)
  have vd p := hf.le_of_le_below (vt2 p) (dt2 p) (lift (b p) (d p) (cV_le_cD hc p))
  have wd p := hf.le_of_le_below ((wf p).trans (ft2 p)) (dt2 p) (lift (w p) (d p) (cW_le_cD hc p))
  have vg p := hf.le_of_le_below (vt2 p) (gt2 p) (lift (b p) (g p) (cV_le_cG hc p))
  have w1g p := hf.le_of_le_below ((w1f p).trans (ft2 p)) (gt2 p)
    (lift (w (p + 1)) (g p) (cW1_le_cG hc p))
  choose T1 gt1 s using fun p => up (g p) (cG_le_cT1 hc p)
  have d1t1 p := hf.le_of_le_above (wd (p + 1)) ((w1g p).trans (gt1 p))
    (lift (d (p + 1)) (s p) (cD1_le_cT1 hc p))
  choose E et1 e using fun p => down (s p) (cE_le_cT1 hc p)
  have ve p := hf.le_of_le_below ((vg p).trans (gt1 p)) (et1 p) (lift (b p) (e p) (cV_le_cE hc p))
  have v1e p := hf.le_of_le_below ((vd (p + 1)).trans (d1t1 p)) (et1 p)
    (lift (b (p + 1)) (e p) (cV1_le_cE hc p))
  exact ⟨⟨V, W, E, D, G, F, R, T1, T2, I, b, w, e, d, g, a, r, s, t, i,
    ve, v1e, vd, wd, vg, w1g, wf, w1f, cr, wr, et1, d1t1, gt1, gt2, ft2, dt2, ri, fi, r1i⟩⟩

def coveredPolygon v :=
  Classical.choice (exists_coveredPolygon hc f hf v)

namespace CoveredPolygon

variable {hc f} {v : PolygonCoverPole hc f} (D : CoveredPolygon hc f v)

def sector p :=
  triangleFlagChain (D.V p) (D.V (p + 1)) (D.W (p + 1))
    (D.E p) (D.D (p + 1)) (D.G p) (D.T1 p) +
  triangleFlagChain (D.V p) (D.W (p + 1)) (D.W p)
    (D.G p) (D.F p) (D.D p) (D.T2 p) +
  triangleFlagChain v.1 (D.W p) (D.W (p + 1))
    (D.R p) (D.F p) (D.R (p + 1)) (D.I p)

def fundamental := ∑ p : Fin M, D.sector p

theorem sector_mem_inc p : D.sector p ∈ Nerve.Inc P := (Nerve.Inc _).add_mem ((Nerve.Inc _).add_mem
    (triangleFlagChain_mem_inc (D.ve p) (D.v1e p) (D.vd (p + 1)) (D.wd (p + 1))
      (D.w1g p) (D.vg p) (D.et1 p) (D.d1t1 p) (D.gt1 p))
    (triangleFlagChain_mem_inc (D.vg p) (D.w1g p) (D.w1f p) (D.wf p)
      (D.wd p) (D.vd p) (D.gt2 p) (D.ft2 p) (D.dt2 p)))
    (triangleFlagChain_mem_inc (D.cr p) (D.wr p) (D.wf p) (D.w1f p)
      (D.wr (p + 1)) (D.cr (p + 1)) (D.ri p) (D.fi p) (D.r1i p))

theorem fundamental_mem_inc : D.fundamental ∈ Nerve.Inc P :=
  (Nerve.Inc _).sum_mem fun p _ => D.sector_mem_inc p

theorem fundamental_degree : Nerve.lengthProjection 3 D.fundamental = D.fundamental := by
  simp [fundamental, sector, triangleFlagChain]

theorem sector_boundary p :
    Nerve.bdry (D.sector p) =
      flagEdge (D.V p) (D.V (p + 1)) (D.E p) +
      flagEdge (D.V (p + 1)) (D.W (p + 1)) (D.D (p + 1)) -
      flagEdge (D.V p) (D.W p) (D.D p) +
      flagEdge v.1 (D.W p) (D.R p) -
      flagEdge v.1 (D.W (p + 1)) (D.R (p + 1)) := by
  simp only [sector, map_add, bdry_triangleFlagChain, flagEdge]
  abel

/-- All lifted collar and radial terms cancel before any projection. -/
theorem fundamental_boundary :
    Nerve.bdry D.fundamental =
      ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p) := by
  have hshift (g : Fin M → Nerve.Ch P) : (∑ p : Fin M, g (p + 1)) = ∑ p : Fin M, g p :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  simp only [fundamental, map_sum, sector_boundary,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  grind

def cellularFundamental :=
  normalizeOrdChain2 (decodeOrdNerve2 D.fundamental)

theorem cellularFundamental_coefficient t :
    D.cellularFundamental t = ordTriangleCoefficient ((strictOrderIncl P).onF t)
      D.fundamental := by
  erw [cellularFundamental, normalizeOrdChain2_apply, ← ordTriangleCoefficient_encode,
    ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree]

def boundaryEdges : OrdEdge P →₀ ℤ :=
  ∑ p : Fin M,
    (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
      Finsupp.single ⟨(D.V (p + 1), D.E p), D.v1e p⟩ 1)

theorem boundaryEdges_encode : ordNerveChain1 D.boundaryEdges =
    ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p) := by
  simp [boundaryEdges, ordNerveChain1, flagEdge]

theorem decodedFundamental_boundary :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 D.fundamental) = D.boundaryEdges := by
  apply ordNerveChain1_injective
  erw [ordNerveChain1_bdry2, ordNerveChain2_decode D.fundamental_mem_inc,
    D.fundamental_degree, D.fundamental_boundary, D.boundaryEdges_encode]

theorem V_ne_E p : D.V p ≠ D.E p := by
  intro h
  have hh := congrArg f h
  erw [D.projV, D.projE] at hh
  cases hh

theorem V1_ne_E p : D.V (p + 1) ≠ D.E p := by
  intro h
  have hh := congrArg f h
  erw [D.projV, D.projE] at hh
  cases hh

def boundaryEdgeLeft (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V p, D.E p), lt_of_le_of_ne (D.ve p) (D.V_ne_E p)⟩

def boundaryEdgeRight (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V (p + 1), D.E p), lt_of_le_of_ne (D.v1e p) (D.V1_ne_E p)⟩

/-- The boundary of the genuine normalized lifted filling consists exactly of
the lifted polygon sides, with their actual endpoints and coefficients. -/
theorem cellularFundamental_boundary : Comb.bdry2 (strictOrderCx P) D.cellularFundamental =
    ∑ p : Fin M, (Finsupp.single (D.boundaryEdgeLeft p) 1 -
      Finsupp.single (D.boundaryEdgeRight p) 1) := by
  simp [cellularFundamental, bdry2_normalizeOrdChain2, D.decodedFundamental_boundary, boundaryEdges, normalizeOrdEdge, D.V_ne_E, D.V1_ne_E, boundaryEdgeLeft, boundaryEdgeRight]

theorem cellularFundamental_relative : PolygonRelativeChain hc f D.cellularFundamental := by
  intro e he
  have hn :=
    Finsupp.mem_support_iff.mp he
  have hleft p :
      InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.2) := by
    change InPolygonBoundary hc (f (D.V p)) ∧ InPolygonBoundary hc (f (D.E p))
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  have hright p :
      InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.2) := by
    change InPolygonBoundary hc (f (D.V (p + 1))) ∧ InPolygonBoundary hc (f (D.E p))
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  by_contra hb
  have hneL p : D.boundaryEdgeLeft p ≠ e := by
    grind
  have hneR p : D.boundaryEdgeRight p ≠ e := by
    grind
  apply hn
  erw [D.cellularFundamental_boundary]
  simp [hneL, hneR]

variable (hc f)

/-- The chosen lift has coefficient one at its own pole and zero at every
other pole.  This computes the full lifted coefficients before any projection. -/
theorem cellularFundamental_pole_coefficient (hM : 2 ≤ M)
    u :
    D.cellularFundamental (polygonCoverPoleFlag hc f hf u) = if v = u then 1 else 0 := by
  let t := polygonCoverPoleFlag hc f hf u
  have ht := polygonCoverPoleFlagPlus_projection hc f hf u.1 u.2 0
  change f t.1.1 = cC hc ∧ f t.1.2.1 = cR hc 0 ∧ f t.1.2.2 = cI hc 0 at ht
  have hv p : D.V p ≠ t.1.1 := by
    intro h
    have hh := (D.projV p).symm.trans ((congrArg f h).trans ht.1)
    cases hh
  have hw p : D.W p ≠ t.1.1 := by
    intro h
    have hh := (D.projW p).symm.trans ((congrArg f h).trans ht.1)
    cases hh
  have hplus p :
      [v.1, D.R p, D.I p] = [t.1.1, t.1.2.1, t.1.2.2] ↔ v = u ∧ p = 0 := by
    constructor
    · intro h
      simp only [List.cons.injEq, and_true] at h
      have hpu : p = 0 := by
        have hh := (D.projI p).symm.trans ((congrArg f h.2.2).trans ht.2.2)
        exact Cell.inn.inj hh
      exact ⟨Subtype.ext h.1, hpu⟩
    · rintro ⟨rfl, rfl⟩
      have hr := hf.up_inj (D.cr 0) t.2.1.le
        ((D.projR 0).trans ht.2.1.symm)
      have hi := hf.up_inj ((D.cr 0).trans (D.ri 0))
        (t.2.1.trans t.2.2).le ((D.projI 0).trans ht.2.2.symm)
      simp only [hr, hi]
      rfl
  have hminus p :
      [v.1, D.R (p + 1), D.I p] ≠ [t.1.1, t.1.2.1, t.1.2.2] := by
    intro h
    simp only [List.cons.injEq, and_true] at h
    have hp : p = 0 := by
      have hh := (D.projI p).symm.trans ((congrArg f h.2.2).trans ht.2.2)
      exact Cell.inn.inj hh
    have hp' : p + 1 = 0 := by
      have hh := (D.projR (p + 1)).symm.trans ((congrArg f h.2.1).trans ht.2.1)
      exact Cell.rad.inj hh
    exact fin_succ_ne_self hM p (hp'.trans hp.symm)
  change D.cellularFundamental t = _
  erw [D.cellularFundamental_coefficient]
  simp only [fundamental, sector, triangleFlagChain, map_sum, map_add, map_sub,
    ordTriangleCoefficient, FreeAbelianGroup.lift_apply_of, strictOrderIncl]
  simp only [hplus, hminus, if_false]
  simp only [List.cons.injEq, and_true, hv, hw, false_and, if_false,
    sub_zero, zero_add, add_zero]
  by_cases h : v = u <;> simp [h]

theorem cellularFundamental_pole_coefficients (hM : 2 ≤ M) :
    polygonCoverPoleCoefficients hc f hf D.cellularFundamental = Finsupp.single v 1 := by
  grind [polygonCoverPoleCoefficients_apply, CoveredPolygon.cellularFundamental_pole_coefficient]

end CoveredPolygon

/-- The actual oriented polygon filling attached to one actual pole lift. -/
def polygonCoverFilling v :=
  (coveredPolygon hc f hf v).cellularFundamental

theorem polygonCoverFilling_relative v :
    PolygonRelativeChain hc f (polygonCoverFilling hc f hf v) :=
  (coveredPolygon hc f hf v).cellularFundamental_relative

theorem polygonCoverFilling_pole_coefficients (hM : 2 ≤ M) v :
    polygonCoverPoleCoefficients hc f hf (polygonCoverFilling hc f hf v) =
      Finsupp.single v 1 :=
  CoveredPolygon.cellularFundamental_pole_coefficients hc f hf
    (coveredPolygon hc f hf v) hM

/-- Reconstruct a finite relative two-chain from its actual polygon coefficients. -/
def polygonCoverReconstruct :=
  Finsupp.linearCombination ℤ (polygonCoverFilling hc f hf)

theorem polygonCoverReconstruct_relative a :
    PolygonRelativeChain hc f (polygonCoverReconstruct hc f hf a) := by
  induction a using Finsupp.induction_linear with
  | zero => exact PolygonRelativeChain.zero hc f
  | add a b ha hb =>
    simpa using PolygonRelativeChain.add hc f ha hb
  | single v n =>
    simpa [polygonCoverReconstruct] using PolygonRelativeChain.smul hc f (polygonCoverFilling_relative hc f hf v) n

theorem polygonCoverReconstruct_coefficients (hM : 2 ≤ M)
    a :
    polygonCoverPoleCoefficients hc f hf (polygonCoverReconstruct hc f hf a) = a := by
  induction a using Finsupp.induction_linear <;> simp_all [polygonCoverReconstruct, polygonCoverFilling_pole_coefficients, Finsupp.smul_single]

/-- Every genuine relative two-chain in every actual surface cover is exactly
the finite sum of genuine lifted polygon fillings with its actual pole
coefficients.  All internal flags and the collar are included. -/
theorem polygonRelative_reconstruct (hd : PolygonData vc ec)
    c (hrel : PolygonRelativeChain hc f c) :
    c = polygonCoverReconstruct hc f hf (polygonCoverPoleCoefficients hc f hf c) := by
  apply polygonRelative_ext hc hd f hf c _ hrel (polygonCoverReconstruct_relative hc f hf _)
  symm
  apply polygonCoverReconstruct_coefficients hc f hf
  have := hd.three_le
  omega

end

variable {κ ι P Q : Type} {M : ℕ} [NeZero M] [PartialOrder P] [PartialOrder Q] {vc : Fin M → κ}
  {ec : Fin M → ι} (hc : Compat vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f)

namespace CoveredPolygon

variable {v : PolygonCoverPole hc f} (D E : CoveredPolygon hc f v)

section

include hf

/-! Naturality and deck reconstruction of the actual lifted polygon filling. -/

/-- All positions in a lifted polygon are forced by its centre, including the
identified boundary positions. This removes all dependence on interval choices. -/
theorem fundamental_unique : D.fundamental = E.fundamental := by
  have hR := funext fun p => hf.up_inj (D.cr p) (E.cr p)
    ((D.projR p).trans (E.projR p).symm)
  have hI := funext fun p => hf.up_inj
    ((D.cr p).trans (D.ri p)) ((E.cr p).trans (E.ri p))
    ((D.projI p).trans (E.projI p).symm)
  have hW := funext fun p => hf.down_inj (D.wr p)
    (by erw [hR]; exact E.wr p) ((D.projW p).trans (E.projW p).symm)
  have hF := funext fun p => hf.down_inj (D.fi p)
    (by erw [hI]; exact E.fi p) ((D.projF p).trans (E.projF p).symm)
  have hT2 := funext fun p => hf.up_inj (D.ft2 p)
    (by erw [hF]; exact E.ft2 p) ((D.projT2 p).trans (E.projT2 p).symm)
  have hV := funext fun p => hf.down_inj
    ((D.vd p).trans (D.dt2 p))
    (by erw [hT2]; exact (E.vd p).trans (E.dt2 p))
    ((D.projV p).trans (E.projV p).symm)
  have hD := funext fun p => hf.down_inj (D.dt2 p)
    (by erw [hT2]; exact E.dt2 p) ((D.projD p).trans (E.projD p).symm)
  have hG := funext fun p => hf.down_inj (D.gt2 p)
    (by erw [hT2]; exact E.gt2 p) ((D.projG p).trans (E.projG p).symm)
  have hT1 := funext fun p => hf.up_inj (D.gt1 p)
    (by erw [hG]; exact E.gt1 p) ((D.projT1 p).trans (E.projT1 p).symm)
  have hE := funext fun p => hf.down_inj (D.et1 p)
    (by erw [hT1]; exact E.et1 p) ((D.projE p).trans (E.projE p).symm)
  simp only [fundamental, sector, hR, hI, hW, hF, hT2, hV, hD, hG, hT1, hE]

theorem cellularFundamental_unique : D.cellularFundamental = E.cellularFundamental := by
  simp [cellularFundamental, fundamental_unique hc f hf D E]

end

variable (g : Q → SCell vc ec hc) (h : P → Q) (hm : Monotone h) (hp : ∀ p, g (h p) = f p)

def mapPole : PolygonCoverPole hc g := ⟨h v.1, (hp v.1).trans v.2⟩

/-- Mapping every actual polygon position through a map of covers preserves
the complete disk diagram. -/
def map : CoveredPolygon hc g (mapPole hc f g h hp (v := v)) where
  V := h ∘ D.V
  W := h ∘ D.W
  E := h ∘ D.E
  D := h ∘ D.D
  G := h ∘ D.G
  F := h ∘ D.F
  R := h ∘ D.R
  T1 := h ∘ D.T1
  T2 := h ∘ D.T2
  I := h ∘ D.I
  projV p := (hp _).trans (D.projV p)
  projW p := (hp _).trans (D.projW p)
  projE p := (hp _).trans (D.projE p)
  projD p := (hp _).trans (D.projD p)
  projG p := (hp _).trans (D.projG p)
  projF p := (hp _).trans (D.projF p)
  projR p := (hp _).trans (D.projR p)
  projT1 p := (hp _).trans (D.projT1 p)
  projT2 p := (hp _).trans (D.projT2 p)
  projI p := (hp _).trans (D.projI p)
  ve p := hm (D.ve p)
  v1e p := hm (D.v1e p)
  vd p := hm (D.vd p)
  wd p := hm (D.wd p)
  vg p := hm (D.vg p)
  w1g p := hm (D.w1g p)
  wf p := hm (D.wf p)
  w1f p := hm (D.w1f p)
  cr p := hm (D.cr p)
  wr p := hm (D.wr p)
  et1 p := hm (D.et1 p)
  d1t1 p := hm (D.d1t1 p)
  gt1 p := hm (D.gt1 p)
  gt2 p := hm (D.gt2 p)
  ft2 p := hm (D.ft2 p)
  dt2 p := hm (D.dt2 p)
  ri p := hm (D.ri p)
  fi p := hm (D.fi p)
  r1i p := hm (D.r1i p)

theorem map_fundamental :
    (D.map hc f g h hm hp).fundamental = Nerve.cmap h D.fundamental := by
  simp only [fundamental, sector, map, triangleFlagChain, map_add, map_sub, map_sum,
    Nerve.cmap_of, List.map_cons, List.map_nil, Function.comp_apply, mapPole]

theorem map_cellularFundamental hs :
    (D.map hc f g h hm hp).cellularFundamental =
      chain2 (strictOrderCxMap h hs) D.cellularFundamental := by
  have he : decodeOrdNerve2 (D.map hc f g h hm hp).fundamental =
      chain2 (orderCxMap h hs.monotone) (decodeOrdNerve2 D.fundamental) := by
    apply ordNerveChain2_injective
    erw [ordNerveChain2_decode (D.map hc f g h hm hp).fundamental_mem_inc,
      (D.map hc f g h hm hp).fundamental_degree, ordNerveChain2_chain2,
      ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree,
      map_fundamental]
  simp_all [cellularFundamental, normalizeOrdChain2_strict_map]

end CoveredPolygon

/-- Canonical lifted polygon fillings are natural under genuine strict maps of
surface covers. No equivariant choice is imposed on interval lifts. -/
theorem polygonCoverFilling_map
    (g : Q → SCell vc ec hc) hg
    (h : P → Q) hs (hp : ∀ p, g (h p) = f p)
    v :
    chain2 (strictOrderCxMap h hs) (polygonCoverFilling hc f hf v) =
      polygonCoverFilling hc g hg ⟨h v.1, (hp v.1).trans v.2⟩ := by
  let D := coveredPolygon hc f hf v
  erw [show polygonCoverFilling hc f hf v = D.cellularFundamental from rfl,
    ← CoveredPolygon.map_cellularFundamental hc f D g h hs.monotone hp hs]
  exact CoveredPolygon.cellularFundamental_unique hc g hg _ _

/-- With an actual transitive deck parametrization of the pole fibre, the
finite sheet coefficient is precisely a group-ring multiple of one canonical
polygon filling. -/
theorem polygonRelative_eq_deck_sum (hd : PolygonData vc ec)
    {G : Type} [Group G] (deck : G → P ≃o P)
    (hdeck : ∀ g p, f (deck g p) = f p)
    v (e : G ≃ PolygonCoverPole hc f)
    (he : ∀ g, (e g).1 = deck g v.1)
    c (hrel : PolygonRelativeChain hc f c) :
    c = Finsupp.linearCombination ℤ
      (fun g : G => chain2 (strictOrderCxMap (deck g) (deck g).strictMono)
        (polygonCoverFilling hc f hf v))
      (polygonCoverGroupCoefficient hc f hf e.symm c).coeff := by
  have hsum (a : PolygonCoverPole hc f →₀ ℤ) :
      polygonCoverReconstruct hc f hf a = Finsupp.linearCombination ℤ
        (fun g : G => chain2 (strictOrderCxMap (deck g) (deck g).strictMono)
          (polygonCoverFilling hc f hf v)) (Finsupp.mapDomain e.symm a) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => erw [map_add, Finsupp.mapDomain_add, map_add, ha, hb]
    | single w n =>
      erw [polygonCoverReconstruct, Finsupp.linearCombination_single,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        polygonCoverFilling_map hc f hf f hf (deck (e.symm w))
          (deck (e.symm w)).strictMono (hdeck (e.symm w)) v]
      apply congrArg (fun x => n • polygonCoverFilling hc f hf x)
      apply Subtype.ext
      have hh := he (e.symm w)
      simpa only [e.apply_symm_apply] using hh
  exact (polygonRelative_reconstruct hc f hf hd c hrel).trans
    (hsum (polygonCoverPoleCoefficients hc f hf c))

end FiniteChains.Davis

namespace FiniteChains.Davis.CoveredPolygon

open RACG Mirror Comb Cell
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P] {vc : Fin M → κ} {ec : Fin M → ι}
  (hc : Compat vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f) {v : PolygonCoverPole hc f}
  (D : CoveredPolygon hc f v)

/-! The boundary of the explicit subdivided polygon is its actual lifted
boundary path, with all sheets retained. -/

def subdivisionBoundaryEdge p :=
  edgeHop (D.ve p) ++ revPath (edgeHop (D.v1e p))

theorem subdivisionBoundaryEdge_isPath p :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryEdge hc f p) (spx1 (D.V p)) (spx1 (D.V (p + 1))) :=
  (isPath_edgeHop (D.ve p)).append (isPath_revPath (isPath_edgeHop (D.v1e p)))

def subdivisionBoundaryPath : ℕ → List ((orderCx (NeSpx (cmpRel P))).E × Bool)
  | 0 => []
  | n + 1 => subdivisionBoundaryPath n ++ D.subdivisionBoundaryEdge hc f (cyc M n)

theorem subdivisionBoundaryPath_isPath n :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryPath hc f n) (spx1 (D.V (cyc M 0))) (spx1 (D.V (cyc M n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih.append (D.subdivisionBoundaryEdge_isPath hc f (cyc M n))
    rw [← cyc_succ] at h
    exact h

theorem barycentricChain1_boundaryEdges :
    barycentricChain1 D.boundaryEdges =
      pathChain (D.subdivisionBoundaryPath hc f M) := by
  have hstep p :
      pathChain (D.subdivisionBoundaryEdge hc f p) =
        barycentricChain1 (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
          Finsupp.single ⟨(D.V (p + 1), D.E p), D.v1e p⟩ 1) := by
    rw [subdivisionBoundaryEdge, pathChain_append, pathChain_revPath, map_sub]
    simp [edgeHop, hop, pathChain, ordPos, ordNeg, barycentricChain1,
      barycentricEdge, sub_eq_add_neg]
  have hpath n : pathChain (D.subdivisionBoundaryPath hc f n) =
      ∑ k ∈ Finset.range n, pathChain (D.subdivisionBoundaryEdge hc f (cyc M k)) := by
    induction n with
    | zero => simp [subdivisionBoundaryPath, pathChain]
    | succ n ih => rw [subdivisionBoundaryPath, pathChain_append, ih, Finset.sum_range_succ]
  have hcyc i : cyc M i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hpath]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [hcyc]
  rw [boundaryEdges, map_sum]
  exact Finset.sum_congr rfl fun p _ => (hstep p).symm

theorem subdivisionBoundaryEdge_projection p :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryEdge hc f p) = bdEdge hc p := by
  simp only [subdivisionBoundaryEdge, edgeHop, edgeHopRev, hop, bdEdge, revPath, revGerm,
    mapPath, List.map_append, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [ordPos, ordNeg, Bool.not_false, Bool.not_true, orderCxMap,
    barycentricMap_spx1, barycentricMap_spx2, D.projV, D.projE]
  simp only [List.cons_append, List.nil_append]
  congr <;> exact Subsingleton.elim ..

theorem subdivisionBoundaryPath_projection n :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryPath hc f n) = bdPath hc n := by
  induction n <;> simp_all [subdivisionBoundaryPath, mapPath_append, D.subdivisionBoundaryEdge_projection, bdPath]

theorem subdivisionFundamental_boundary :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 (decodeOrdNerve2 D.fundamental)) =
      pathChain (D.subdivisionBoundaryPath hc f M) := by
  simp [barycentricChain2_boundary, D.decodedFundamental_boundary, D.barycentricChain1_boundaryEdges]

end FiniteChains.Davis.CoveredPolygon

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb Cell
variable (q : ℕ) [NeZero q]
local instance : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩

def universalSpineOldReceiverEquiv :=
  MulEquiv.ofBijective (universalSpineOldReceiver q) (universalSpineOldReceiver_bijective q)

theorem universalSpineOldBase_eq : universalSpineOldBase q = posQCube (gBase q) := by
  change (genusSpineToOld q).onV (markedSpineTree q).root.1 = _
  erw [markedSpineTree_root]
  rfl

theorem exists_universalOldCocycle :
    ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q))) (PresGroup (namedSpinePresentation q)),
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q),
        c.readPath p.1 = (universalSpineOldReceiverEquiv q).symm (Pi1.mk p) :=
  OrdCocycle.exists_of_monodromy isConnected_orderCx_qOld (universalSpineOldBase q)
    (universalSpineOldReceiverEquiv q).symm.toMonoidHom

def universalOldCocycle := Classical.choose (exists_universalOldCocycle q)

theorem universalOldCocycle_monodromy :
    (universalOldCocycle q).monodromy (universalSpineOldBase q) =
      (universalSpineOldReceiverEquiv q).symm.toMonoidHom := by
  apply MonoidHom.ext
  intro z
  induction z using Quotient.inductionOn with
  | h p => exact Classical.choose_spec (exists_universalOldCocycle q) p

theorem universalOldCocycle_monodromy_bijective :
    Function.Bijective ((universalOldCocycle q).monodromy (universalSpineOldBase q)) := by
  erw [universalOldCocycle_monodromy]
  exact (universalSpineOldReceiverEquiv q).symm.bijective

abbrev UniversalPolygonCover :=
  DescendedSurfaceCover posQCube
    posQCube_monotone (universalOldCocycle q)

def universalPolygonProjection :=
  descendedSurfaceProjection posQCube posQCube_monotone (universalOldCocycle q)

theorem universalPolygonProjection_isPosetCover : IsPosetCover (universalPolygonProjection q) :=
  descendedSurfaceProjection_isPosetCover posQCube posQCube_monotone (universalOldCocycle q)

def universalPolygonRawPole : PolygonCoverPole (gc q) (universalPolygonProjection q) :=
  ⟨⟨cC (gc q), 1⟩, rfl⟩

def universalPolygonRaw := coveredPolygon (gc q) (universalPolygonProjection q)
  (universalPolygonProjection_isPosetCover q) (universalPolygonRawPole q)

def universalPolygonShift :=
  (descendedSurfaceCocycle posQCube posQCube_monotone (universalOldCocycle q)).coverDeck
    ((universalPolygonRaw q).V (cyc (8 * q) 0)).sheet⁻¹

def universalPolygonPole :=
  CoveredPolygon.mapPole (gc q) (universalPolygonProjection q) (universalPolygonProjection q)
    (universalPolygonShift q) (fun _ => rfl) (v := universalPolygonRawPole q)

/-- All polygon positions are translated together so the first boundary
vertex is in the identity sheet. The actual polygon orientation is retained. -/
def universalPolygon :=
  (universalPolygonRaw q).map (gc q) (universalPolygonProjection q)
    (universalPolygonProjection q) (universalPolygonShift q)
    (universalPolygonShift q).monotone fun _ => rfl

theorem universalPolygon_initial_sheet :
    ((universalPolygon q).V (cyc (8 * q) 0)).sheet = 1 := inv_mul_cancel _

def universalPolygonRealization :=
  barycentricCoverRealization posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q)

theorem universalPolygonRealization_monotone : Monotone (universalPolygonRealization q) :=
  barycentricCoverRealization_monotone posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q)

def universalPolygonLift :=
  uOrderHom.comp (orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q))

theorem universalPolygonRealization_end σ :
    uOrderEnd (universalPolygonRealization q σ) =
      posQCube (barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ) :=
  barycentricCoverRealization_end posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q) σ

theorem universalPolygonLift_projects :
    (univProj (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)).comp
      (universalPolygonLift q) =
      (surfCx (cmpRel (GenusVertex q))).comp
        (orderCxMap (barycentricMap (universalPolygonProjection q)
          (universalPolygonProjection_isPosetCover q).mono)
          (barycentricMap_monotone _ (universalPolygonProjection_isPosetCover q).mono)) := by
  apply Hom.ext'
  · funext σ
    exact universalPolygonRealization_end q σ
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalPolygonRealization_end q e.1.1)
      (universalPolygonRealization_end q e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalPolygonRealization_end q t.1.1)
      (Prod.ext (universalPolygonRealization_end q t.1.2.1)
        (universalPolygonRealization_end q t.1.2.2))

theorem universalPolygonLift_initial :
    (universalPolygonLift q).onV (spx1 ((universalPolygon q).V (cyc (8 * q) 0))) =
      UV.base _ (universalSpineOldBase q) := by
  apply (universalOldCocycle q).readVertex_fibre_injective (universalSpineOldBase q)
    (universalOldCocycle_monodromy_bijective q).1
  · change uOrderEnd (universalPolygonRealization q _) = _
    erw [universalPolygonRealization_end, barycentricMap_spx1,
      (universalPolygon q).projV, endV_base, universalSpineOldBase_eq]
    rfl
  · change (universalOldCocycle q).readVertex (universalSpineOldBase q)
      (barycentricCoverRealization posQCube posQCube_monotone (universalOldCocycle q)
        (universalSpineOldBase q) isConnected_orderCx_qOld
        (universalOldCocycle_monodromy_bijective q) _) = _
    simp [barycentricCoverRealization_read, barycentricCoverReading, chainMax_spx1, descendedSurfaceSimplex, barycentricMap_spx1, descendedSurfaceProjection, OrdCocycle.val_refl, universalPolygon_initial_sheet, OrdCocycle.readVertex_base]

/-- The subdivided source polygon, now in actual old universal-cover cells. -/
def universalOldPolygonChain :=
  chain2 (universalPolygonLift q)
    (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental))

theorem universalOldPolygonChain_boundary :
    Comb.bdry2 _ (universalOldPolygonChain q) =
      pathChain (uLiftPath (mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)))
        (UV.base _ (universalSpineOldBase q))) := by
  erw [universalOldPolygonChain, bdry2_chain2,
    (universalPolygon q).subdivisionFundamental_boundary]
  change Finsupp.mapDomain (universalPolygonLift q).onE (pathChain _) = _
  erw [← pathChain_map]
  apply congrArg pathChain
  have hp := isPath_mapPath (universalPolygonLift q)
    ((universalPolygon q).subdivisionBoundaryPath_isPath (gc q) (universalPolygonProjection q) (8 * q))
  erw [universalPolygonLift_initial] at hp
  have he := eq_uLiftPath_of_isPath _ _ _ hp
  have hproj : mapPath (univProj (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q))
      (mapPath (universalPolygonLift q)
        ((universalPolygon q).subdivisionBoundaryPath (gc q) (universalPolygonProjection q) (8 * q))) =
      mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)) := by
    erw [mapPath_comp, universalPolygonLift_projects, ← mapPath_comp,
      (universalPolygon q).subdivisionBoundaryPath_projection (gc q)
        (universalPolygonProjection q) (universalPolygonProjection_isPosetCover q)]
    congr 2 <;> exact Subsingleton.elim ..
  erw [hproj] at he
  exact he

end

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! The pre-substitution correction uses precisely the old marking corrections
already used after substitution. -/

theorem universalOldBasePath :
    IsPath (spineOldCx q).src (spineOldCx q).tgt []
      (universalSpineOldBase q) (spineOldBase q) := universalSpineOldBase_eq q

def universalOldBaseTransport :=
  uCoverPathTransport (universalOldBasePath q)

theorem universalOldBaseTransport_base :
    (universalOldBaseTransport q).onV (UV.base (spineOldCx q) (spineOldBase q)) =
      UV.base (spineOldCx q) (universalSpineOldBase q) := rfl

def universalSpineMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (uLiftPath (spineOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q))))

def universalSurfaceMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (uLiftPath (surfaceOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q))))

def universalOldMarkingCorrection g i :=
  (univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
    (universalSpineOldReceiver q g)
    (chain2 (universalOldBaseTransport q) (spineOldMarkingCorrection q i))

theorem universalOldMarkingCorrection_boundary
    g i :
    Comb.bdry2 _ (universalOldMarkingCorrection q g i) =
      pathChain (uLiftPath (spineOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) -
      pathChain (uLiftPath (surfaceOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) := by
  erw [universalOldMarkingCorrection, DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  have hp : IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    erw [endV_base, universalSpineOldBase_eq]
    exact spineOldMarking_isPath q i
  have hs : IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    erw [endV_base, universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i
  erw [universalOldBaseTransport,
    uCoverPathTransport_pathChain _ _ (spineOldMarking_isPath q i),
    uCoverPathTransport_pathChain _ _ (surfaceOldMarking_isPath q i)]
  change chain1 ((univDeck (spineOldCx q) (universalSpineOldBase q)).cellHom
      (universalSpineOldReceiver q g))
      (pathChain (uLiftPath (spineOldMarking q i)
        ((universalOldBaseTransport q).onV (UV.base (spineOldCx q) (spineOldBase q))))) -
    chain1 ((univDeck (spineOldCx q) (universalSpineOldBase q)).cellHom
      (universalSpineOldReceiver q g))
      (pathChain (uLiftPath (surfaceOldMarking q i)
        ((universalOldBaseTransport q).onV (UV.base (spineOldCx q) (spineOldBase q))))) = _
  erw [universalOldBaseTransport_base, univDeck_pathChain _ _ _ hp,
    univDeck_pathChain _ _ _ hs]

def universalOldMarkingCorrections :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => universalOldMarkingCorrection q x.1 x.2

theorem universalOldMarkingCorrections_boundary
    c :
    Comb.bdry2 _ (universalOldMarkingCorrections q c) =
      universalSpineMarkingChains q c - universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    erw [map_add, map_add, hc, hd, map_add, map_add]
    abel
  | single x n =>
    simp [universalOldMarkingCorrections, universalSpineMarkingChains, universalSurfaceMarkingChains, Finsupp.linearCombination_single, map_smul, universalOldMarkingCorrection_boundary, smul_sub]

theorem universalSpine_marking_path i :
    mapPath (universalSpineToOld q) (treeMarkedSpineLoop q i).1 = spineOldMarking q i := by
  change mapPath ((genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q)))
    (markedSpineLoop q i).1 = _
  erw [← mapPath_comp, markedSpineLoop_inclusion]
  rfl

theorem universalSpine_receiver_root g :
    ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
      (universalSpineOldReceiver q) g (markedSpineTree q).root =
        deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)) := by
  simp [ReceivedTree.receiverVertex, SpanningTree.mappedTreeReference, SpanningTree.treePath_root, mapPath, extendList_nil]

theorem universalSpineMarkingChains_eq
    c :
    chain1 (universalNamedSpineComparison q)
      (ReceivedTree.markedChainMap (markedSpineTree q) (universalSpineWordReceiver q)
        (fun i => (treeMarkedSpineLoop q i).1) c) = universalSpineMarkingChains q c := by
  simp [universalNamedSpineComparison, ReceivedTree.comparison_markedChainMap, ReceivedTree.geometricMarkedChainMap, universalSpineMarkingChains, universalSpine_marking_path, universalSpine_receiver_root]

def universalReferenceMarkingCoefficients :=
  (ReceivedTree.cellCoordinates (Fin q × Bool)).symm (namedSpineSurfaceMarkingCoefficient q)

def universalReferenceOldChain :=
  universalOldPolygonChain q + universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)

/-- Once the exact polygon boundary is read in marked Fox coordinates, the
prescribed old class has precisely the original received-spine boundary. -/
theorem universalReferenceOldChain_boundary
    (hpolygon : Comb.bdry2 _ (universalOldPolygonChain q) =
      universalSurfaceMarkingChains q (universalReferenceMarkingCoefficients q)) :
    Comb.bdry2 _ (universalReferenceOldChain q) =
      chain1 (universalNamedSpineComparison q)
        (ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q)) := by
  erw [ReceivedTree.markedChain, universalSpineMarkingChains_eq]
  erw [universalReferenceOldChain, map_add, hpolygon, universalOldMarkingCorrections_boundary]
  abel

end

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-! Actual group-ring polygon coefficients for the named quotient's surface cover. -/

abbrev NamedPolygonDeckGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

/-- The genuine deck action on the first coordinate of the actual surface
pullback cover; the surface cell itself remains fixed. -/
def namedSurfaceDeck (g : NamedPolygonDeckGroup ρ q u) :
    NamedSurfaceCover ρ q u ≃o NamedSurfaceCover ρ q u where
  toFun p := ⟨(uOrderDeck g p.1.1, p.1.2), (uOrderDeck_end g p.1.1).trans p.2⟩
  invFun p := ⟨(uOrderDeck g⁻¹ p.1.1, p.1.2), (uOrderDeck_end g⁻¹ p.1.1).trans p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g⁻¹ (deckV g p.1.1) = p.1.1
      rw [← deckV_mul, inv_mul_cancel, deckV_one]
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g (deckV g⁻¹ p.1.1) = p.1.1
      rw [← deckV_mul, mul_inv_cancel, deckV_one]
    · rfl
  map_rel_iff' {p r} := and_congr (uOrderDeckOrderIso g).map_rel_iff Iff.rfl

@[simp] theorem namedSurfaceDeck_projection g
    p :
    namedSurfaceProjection ρ q u (namedSurfaceDeck ρ q u g p) =
      namedSurfaceProjection ρ q u p := rfl

theorem namedSurfaceDeck_mul g h
    p :
    namedSurfaceDeck ρ q u (g * h) p =
      namedSurfaceDeck ρ q u g (namedSurfaceDeck ρ q u h p) := by
  apply Subtype.ext
  exact Prod.ext (deckV_mul g h p.1.1) rfl

abbrev NamedPolygonPole := PolygonCoverPole (gc q) (namedSurfaceProjection ρ q u)

/-- One actual pole lift, chosen from the proved surjectivity of the actual
surface projection. -/
def namedPolygonPole : NamedPolygonPole ρ q u :=
  ⟨Classical.choose ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q))),
    Classical.choose_spec ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q)))⟩

def namedPolygonPoleOrbit (g : NamedPolygonDeckGroup ρ q u) : NamedPolygonPole ρ q u :=
  ⟨namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1, (namedPolygonPole ρ q u).2⟩

/-- Regularity applies on the exact original universal-cover endpoint fibre;
the pullback's surface coordinate is fixed at the polygon centre. -/
theorem namedPolygonPoleOrbit_bijective :
    Function.Bijective (namedPolygonPoleOrbit ρ q u) := by
  constructor
  · intro g h he
    have hfirst := congrArg (fun p : NamedPolygonPole ρ q u => p.1.1.1) he
    change deckV g (namedPolygonPole ρ q u).1.1.1 =
      deckV h (namedPolygonPole ρ q u).1.1.1 at hfirst
    obtain ⟨d, _, hd⟩ := isRegular_univProj.simply_transitive
      (namedPolygonPole ρ q u).1.1.1
      (deckV g (namedPolygonPole ρ q u).1.1.1)
      (endV_deckV g (namedPolygonPole ρ q u).1.1.1).symm
    exact (hd g rfl).trans (hd h hfirst.symm).symm
  · intro v
    let v₀ := namedPolygonPole ρ q u
    have hcell := v₀.2.trans v.2.symm
    have hend :=
      v₀.1.2.trans ((congrArg (fun x =>
        qNew (namedSurfaceLabel ρ q u x)) hcell).trans v.1.2.symm)
    obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive
      v₀.1.1.1 v.1.1.1 hend
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hg hcell

/-- The actual quotient fundamental group, rather than any hypothesized block
embedding, indexes the complete pole fibre. -/
def namedPolygonPoleEquiv :=
  Equiv.ofBijective (namedPolygonPoleOrbit ρ q u) (namedPolygonPoleOrbit_bijective ρ q u)

@[simp] theorem namedPolygonPoleEquiv_apply g :
    (namedPolygonPoleEquiv ρ q u g).1 =
      namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1 := rfl

/-- Rebase the actual sheet coordinates at any prescribed actual pole. This
allows the reference pole to be transported from the pre-substitution cover. -/
def namedPolygonPoleEquivAt v :=
  (Equiv.mulRight ((namedPolygonPoleEquiv ρ q u).symm v)).trans
    (namedPolygonPoleEquiv ρ q u)

theorem namedPolygonPoleEquivAt_apply v
    g :
    (namedPolygonPoleEquivAt ρ q u v g).1 = namedSurfaceDeck ρ q u g v.1 := by
  erw [namedPolygonPoleEquiv_apply, namedSurfaceDeck_mul]
  have he := congrArg Subtype.val ((namedPolygonPoleEquiv ρ q u).apply_symm_apply v)
  simpa

def namedPolygonCoefficientAt v
    c :=
  polygonCoverGroupCoefficient (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (namedPolygonPoleEquivAt ρ q u v).symm c

def namedPolygonFillingAt v :=
  polygonCoverFilling (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) v

def namedPolygonMultipleAt v :=
  (Finsupp.linearCombination ℤ fun g => chain2
    (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
    (namedPolygonFillingAt ρ q u v)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- The actual scalar reconstruction can be based at the particular pole
arising from the chosen pre-substitution geometric reference. -/
theorem namedPolygon_reconstruct_at_pole v
    c
    (hrel : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u) c) :
    c = namedPolygonMultipleAt ρ q u v (namedPolygonCoefficientAt ρ q u v c) :=
  polygonRelative_eq_deck_sum (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (genus_polygonData q)
    (namedSurfaceDeck ρ q u) (namedSurfaceDeck_projection ρ q u)
    v (namedPolygonPoleEquivAt ρ q u v) (namedPolygonPoleEquivAt_apply ρ q u v) c hrel

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

open Nerve
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Polygon reconstruction yields a boundary supported on actual old cells.
All deck coefficients are retained in the actual quotient group. -/

theorem decodeOrdNerve2_cmap_homogeneous (f : P → Q) hf
    c (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c) :
    decodeOrdNerve2 (cmap f c) = chain2 (orderCxMap f hf) (decodeOrdNerve2 c) := by
  have he := (ordNerveChain2_decode hc).trans hd
  calc
    _ = decodeOrdNerve2 (cmap f (ordNerveChain2 (decodeOrdNerve2 c))) := by simp_all
    _ = _ := by rw [← ordNerveChain2_chain2, decodeOrdNerve2_encode]

variable {a : P}

theorem uOrderEdge_deck g (e : OrdEdge (UOrder P a)) :
    uOrderEdge ((orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE e) =
      deckE g (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (endV (deckV g e.1.1), endV (deckV g e.1.2)) = (endV e.1.1, endV e.1.2)
    simp only [endV_deckV]

theorem uOrderHomInv_deckE g (e : UE (orderCx P) a) :
    uOrderHomInv.onE (deckE g e) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onE
        (uOrderHomInv.onE e) := by
  have hinv (e : UE (orderCx P) a) : uOrderEdge (uOrderHomInv.onE e) = e :=
    homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  apply uOrderEdge_injective
  simp [hinv, uOrderEdge_deck]

theorem uOrderHomInv_deckF g (t : UF (orderCx P) a) :
    uOrderHomInv.onF (deckF g t) =
      (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone).onF
        (uOrderHomInv.onF t) := by
  have hinv (t : UF (orderCx P) a) : uOrderFace (uOrderHomInv.onF t) = t :=
    homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  apply uOrderFace_injective
  simp [hinv, uOrderFace_deck]

theorem universalNerveChain1_deck g
    c :
    universalNerveChain1 (chain1 ((univDeck (orderCx P) a).cellHom g) c) =
      cmap (uOrderDeckOrderIso g) (universalNerveChain1 c) := by
  have he : chain1 uOrderHomInv (chain1 ((univDeck (orderCx P) a).cellHom g) c) =
      chain1 (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone)
        (chain1 uOrderHomInv c) := by
    change Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain (deckE g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onE c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext e
    exact uOrderHomInv_deckE g e
  change ordNerveChain1 (chain1 uOrderHomInv
    (chain1 ((univDeck (orderCx P) a).cellHom g) c)) = _
  rw [he, ordNerveChain1_chain1]
  rfl

theorem universalNerveChain2_deck g
    c :
    universalNerveChain2 ((univDeck (orderCx P) a).faceChains g c) =
      cmap (uOrderDeckOrderIso g) (universalNerveChain2 c) := by
  have he : chain2 uOrderHomInv ((univDeck (orderCx P) a).faceChains g c) =
      chain2 (orderCxMap (uOrderDeckOrderIso g) (uOrderDeckOrderIso g).monotone)
        (chain2 uOrderHomInv c) := by
    change Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain (deckF g) c) =
      Finsupp.mapDomain _ (Finsupp.mapDomain uOrderHomInv.onF c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext t
    exact uOrderHomInv_deckF g t
  change ordNerveChain2 (chain2 uOrderHomInv
    ((univDeck (orderCx P) a).faceChains g c)) = _
  rw [he, ordNerveChain2_chain2]
  rfl

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

def namedAttachingDeck (g : NamedPolygonDeckGroup ρ q u) :
    namedAttachingCover q ρ u ≃o namedAttachingCover q ρ u where
  toFun p := ⟨uOrderDeck g p.1, by rw [uOrderDeck_end]; exact p.2⟩
  invFun p := ⟨uOrderDeck g⁻¹ p.1, by rw [uOrderDeck_end]; exact p.2⟩
  left_inv p := by
    apply Subtype.ext
    change deckV g⁻¹ (deckV g p.1) = p.1
    rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv p := by
    apply Subtype.ext
    change deckV g (deckV g⁻¹ p.1) = p.1
    rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' := (uOrderDeckOrderIso g).map_rel_iff

theorem namedAttachingIntoUniversal_deck_square g :
    (namedAttachingIntoUniversal q ρ u).comp
      (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
      ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g).comp (namedAttachingIntoUniversal q ρ u) := by
  apply Hom.ext'
  · rfl
  · funext e
    exact uOrderEdge_deck g ((orderCxMap Subtype.val
      fun _ _ h => h).onE e)
  · funext t
    exact uOrderFace_deck g ((orderCxMap Subtype.val
      fun _ _ h => h).onF t)

theorem namedAttachingIntoUniversal_chain1_deck g
    c :
    chain1 (namedAttachingIntoUniversal q ρ u)
      (chain1 (orderCxMap (namedAttachingDeck ρ q u g)
        (namedAttachingDeck ρ q u g).monotone) c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g)
          (chain1 (namedAttachingIntoUniversal q ρ u) c) := by
  rw [← chain1_comp_apply, namedAttachingIntoUniversal_deck_square, chain1_comp_apply]

theorem namedAttachingDeck_projection g
    p :
    qAttachingCoverEnd (namedQuotientBase ρ q u) (namedAttachingDeck ρ q u g p) =
      qAttachingCoverEnd (namedQuotientBase ρ q u) p := by
  change qPositiveOldOrderIso ⟨uOrderEnd (uOrderDeck g p.1), _⟩ =
    qPositiveOldOrderIso ⟨uOrderEnd p.1, _⟩
  congr 1
  exact Subtype.ext (uOrderDeck_end g p.1)

theorem namedAttachingSurfaceLowerLift_deck g
    p :
    attachingSurfaceLowerLift (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (namedAttachingDeck ρ q u g p) =
      uOrderDeck g (attachingSurfaceLowerLift (namedSurfaceLabel ρ q u)
        (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u) p) := by
  have h₁ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
    (namedAttachingDeck ρ q u g p)
  have h₂ := attachingSurfaceLowerLift_spec (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u) p
  apply (uOrderEnd_isPosetCover (namedQuotientPos_isConnected ρ q u)).down_inj
    h₁.1 ((uOrderDeckOrderIso g).monotone h₂.1)
  erw [h₁.2, uOrderDeck_end, h₂.2, namedAttachingDeck_projection]

theorem namedAttachingToSurface_deck g
    p :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (namedAttachingDeck ρ q u g p) =
      namedSurfaceDeck ρ q u g
        (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
          (namedQuotientPos_isConnected ρ q u) p) := by
  apply Subtype.ext
  exact Prod.ext (namedAttachingSurfaceLowerLift_deck ρ q u g p)
    (congrArg chainMax (namedAttachingDeck_projection ρ q u g p))

def namedAttachingNerveSurfaceChain :=
  normalizeOrdChain2.toAddMonoidHom.comp
    ((chain2 (orderCxMap
      (attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
        (namedQuotientPos_isConnected ρ q u))
      (attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
        (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)))).toAddMonoidHom.comp
      decodeOrdNerve2)

theorem namedAttachingNerveSurfaceChain_deck g
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c) :
    namedAttachingNerveSurfaceChain ρ q u (cmap (namedAttachingDeck ρ q u g) c) =
      chain2 (strictOrderCxMap (namedSurfaceDeck ρ q u g)
        (namedSurfaceDeck ρ q u g).strictMono) (namedAttachingNerveSurfaceChain ρ q u c) := by
  let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hF := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  have hs : (orderCxMap F hF).comp
      (orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone) =
      (orderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).monotone).comp
        (orderCxMap F hF) := by
    apply Hom.ext'
    · funext p; exact namedAttachingToSurface_deck ρ q u g p
    · funext e
      apply Subtype.ext
      exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
        (namedAttachingToSurface_deck ρ q u g _)
    · funext t
      apply Subtype.ext
      exact Prod.ext (namedAttachingToSurface_deck ρ q u g _)
        (Prod.ext (namedAttachingToSurface_deck ρ q u g _)
          (namedAttachingToSurface_deck ρ q u g _))
  change normalizeOrdChain2 (chain2 (orderCxMap F hF)
    (decodeOrdNerve2 (cmap (namedAttachingDeck ρ q u g) c))) = _
  rw [decodeOrdNerve2_cmap_homogeneous _ (namedAttachingDeck ρ q u g).monotone c hc hd,
    ← chain2_comp_apply, hs, chain2_comp_apply, normalizeOrdChain2_strict_map]
  rfl

def namedAttachingNerveMultiple (c : Ch (namedAttachingCover q ρ u)) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (namedAttachingCover q ρ u) :=
  (Finsupp.linearCombination ℤ fun g => cmap (namedAttachingDeck ρ q u g) c).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

def namedQuotientNerveMultiple
    (c : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) :=
  (Finsupp.linearCombination ℤ fun g => cmap (uOrderDeckOrderIso g) c).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem namedAttachingNerveMultiple_single c
    g n :
    namedAttachingNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (namedAttachingDeck ρ q u g) c := by
  simp [namedAttachingNerveMultiple]

@[simp] theorem namedQuotientNerveMultiple_single
    (c : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (g : NamedPolygonDeckGroup ρ q u) n :
    namedQuotientNerveMultiple ρ q u c (MonoidAlgebra.single g n) =
      n • cmap (uOrderDeckOrderIso g) c := by
  exact Finsupp.linearCombination_single ℤ n g

theorem namedAttachingNerveMultiple_mem_inc c
    (hc : c ∈ Inc _) w :
    namedAttachingNerveMultiple ρ q u c w ∈ Inc _ := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simpa using AddSubgroup.add_mem _ hw hz
  | single g n =>
      simpa using AddSubgroup.zsmul_mem _ (cmap_mem_inc_of_monotone (namedAttachingDeck ρ q u g).monotone hc) n

theorem namedAttachingNerveMultiple_degree c
    k (hc : lengthProjection k c = c)
    w :
    lengthProjection k (namedAttachingNerveMultiple ρ q u c w) =
      namedAttachingNerveMultiple ρ q u c w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp only [namedAttachingNerveMultiple_single,
        map_zsmul, lengthProjection_cmap, hc]

theorem namedAttachingNerveSurfaceChain_multiple
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c) v
    (hv : namedAttachingNerveSurfaceChain ρ q u c = namedPolygonFillingAt ρ q u v)
    w :
    namedAttachingNerveSurfaceChain ρ q u (namedAttachingNerveMultiple ρ q u c w) =
      namedPolygonMultipleAt ρ q u v w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp only [map_add, MonoidAlgebra.coeff_add, hw, hz]
  | single g n =>
      rw [namedAttachingNerveMultiple_single, map_zsmul,
        namedAttachingNerveSurfaceChain_deck ρ q u g c hc hd, hv,
        namedPolygonMultipleAt]
      let f := fun g => chain2
        (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      change n • f g = Finsupp.linearCombination ℤ f (Finsupp.single g n)
      exact (Finsupp.linearCombination_single ℤ n g).symm

theorem namedQuotientNerveMultiple_add (c d)
    w :
    namedQuotientNerveMultiple ρ q u (c + d) w =
      namedQuotientNerveMultiple ρ q u c w + namedQuotientNerveMultiple ρ q u d w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp only [map_add, MonoidAlgebra.coeff_add, hw, hz]; abel
  | single g n =>
      simp only [namedQuotientNerveMultiple_single,
        map_add, smul_add]

theorem namedQuotientNerveMultiple_bdry (c)
    w :
    namedQuotientNerveMultiple ρ q u (Nerve.bdry c) w =
      Nerve.bdry (namedQuotientNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp only [namedQuotientNerveMultiple_single,
        map_zsmul, cmap_bdry]

theorem namedQuotientNerveMultiple_attaching c
    w :
    namedQuotientNerveMultiple ρ q u (cmap Subtype.val c) w =
      cmap Subtype.val (namedAttachingNerveMultiple ρ q u c w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero =>
      rfl
  | add w z hw hz => simp only [map_add, MonoidAlgebra.coeff_add, hw, hz]
  | single g n =>
      simp only [namedQuotientNerveMultiple_single, namedAttachingNerveMultiple_single,
        map_zsmul, cmap_comp]
      rfl

theorem namedQuotientNerveMultiple_old (c)
    (hc : c ∈ IncOn fun p => InQOld (uOrderEnd p))
    w :
    namedQuotientNerveMultiple ρ q u c w ∈ IncOn fun p => InQOld (uOrderEnd p) := by
  obtain ⟨d, hd, hdc⟩ := exists_preimage_of_mem_incOn
    (fun p =>
      InQOld (uOrderEnd p)) hc
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simpa only [map_add] using AddSubgroup.add_mem _ hw hz
  | single g n =>
      rw [namedQuotientNerveMultiple_single]
      apply AddSubgroup.zsmul_mem
      erw [← hdc, cmap_comp]
      exact cmap_mem_incOn_of_maps
        (f := fun p : {p : UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) //
          InQOld (uOrderEnd p)} => (uOrderDeckOrderIso g) p.1)
        ((uOrderDeckOrderIso g).monotone.comp fun _ _ h => h)
        (fun p => by exact (uOrderDeck_end g p.1).symm ▸ p.2)
        hd

theorem namedQuotientNerveMultiple_universal1
    c
    w :
    namedQuotientNerveMultiple ρ q u (universalNerveChain1 c) w =
      universalNerveChain1 (Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [namedQuotientNerveMultiple_single, universalNerveChain1_deck]

theorem namedQuotientNerveMultiple_universal2
    c
    w :
    namedQuotientNerveMultiple ρ q u (universalNerveChain2 c) w =
      universalNerveChain2 (Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          c) w.coeff) := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [namedQuotientNerveMultiple_single, universalNerveChain2_deck]

/-- The reverse subdivision comparison supplies the missing old three-chain.
The reference is required to be the actual degree-one polygon filling. -/
theorem namedAttaching_polygon_multiple_old_boundary
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    (C D : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (c d : Ch (namedAttachingCover q ρ u))
    (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    (yC yD : Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
    (hyC : yC ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hyD : yD ∈ IncOn (fun p => InQOld (uOrderEnd p)))
    (hC : C = cmap Subtype.val c + Nerve.bdry yC)
    (hD : D = cmap Subtype.val d + Nerve.bdry yD)
    v
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    w
    (hpolygon : namedAttachingNerveSurfaceChain ρ q u c = namedPolygonMultipleAt ρ q u v w)
    (hboundary : Nerve.bdry C = namedQuotientNerveMultiple ρ q u (Nerve.bdry D) w) :
    ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      Nerve.bdry y = C - namedQuotientNerveMultiple ρ q u D w := by
  let dw := namedAttachingNerveMultiple ρ q u d w
  have hdw := namedAttachingNerveMultiple_mem_inc ρ q u d hd w
  have hdwdegree :=
    namedAttachingNerveMultiple_degree ρ q u d 3 hddegree w
  have hD' : namedQuotientNerveMultiple ρ q u D w =
      cmap Subtype.val dw + Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w) := by
    rw [hD, namedQuotientNerveMultiple_add, namedQuotientNerveMultiple_attaching,
      namedQuotientNerveMultiple_bdry]
  have hb : Nerve.bdry c = Nerve.bdry dw := by
    apply cmap_val_injective _
      ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
    have h := hboundary
    rw [namedQuotientNerveMultiple_bdry, hC, hD', map_add, map_add,
      Nerve.bdry_bdry, Nerve.bdry_bdry, add_zero, add_zero, ← cmap_bdry, ← cmap_bdry] at h
    exact h
  have himage : namedAttachingNerveSurfaceChain ρ q u c =
      namedAttachingNerveSurfaceChain ρ q u dw := by
    rw [hpolygon, namedAttachingNerveSurfaceChain_multiple ρ q u d hd hddegree v hreference w]
  obtain ⟨b, hbi, _, hbcd⟩ := attachingSurface_nerve_relative_comparison
    (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u) c dw hc hdw hcdegree hdwdegree hb himage
  have hbOld : cmap (Subtype.val : namedAttachingCover q ρ u → _) b ∈
      IncOn (fun p => InQOld (uOrderEnd p)) :=
    cmap_mem_incOn_of_maps
      (f := (Subtype.val : namedAttachingCover q ρ u →
        UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)))
      (fun _ _ h => h) (fun p => p.2.1) hbi
  refine ⟨(cmap Subtype.val b :
      Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) +
      yC - namedQuotientNerveMultiple ρ q u yD w,
    AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ hbOld hyC)
      (namedQuotientNerveMultiple_old ρ q u yD hyD w), ?_⟩
  rw [map_sub, map_add, ← cmap_bdry, ← hbcd, map_sub, hC, hD']
  let inc : namedAttachingCover q ρ u →
      UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) := Subtype.val
  change (cmap inc c - cmap inc dw) + Nerve.bdry yC -
      Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w) =
    (cmap inc c + Nerve.bdry yC) -
      (cmap inc dw + Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w))
  abel

/-- The geometric comparison feeds the full coefficient-rigidity theorem.
Its scalar is the actual polygon coefficient at the specified reference pole. -/
theorem finiteSpine_polygon_reference_principal
    hrho
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    c d
    (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    yC yD
    (hyC : yC ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hyD : yD ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hC : quotientCorrectedRelativeNerveChain q ρ u hrho β =
      cmap Subtype.val c + Nerve.bdry yC)
    (hD : quotientCorrectedRelativeNerveChain q ρ u hrho γ =
      cmap Subtype.val d + Nerve.bdry yD)
    v
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    (hrelative : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c))
    (hmark : quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (quotientSurfaceMarkingChains q ρ u hrho
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => γ (Sum.inr i))))
        (namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)).coeff) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  let w := namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)
  have hpolygon :=
    namedPolygon_reconstruct_at_pole ρ q u v _ hrelative
  have hboundary : Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho β) =
      namedQuotientNerveMultiple ρ q u
        (Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho γ)) w := by
    rw [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho β hβ,
      quotientCorrectedRelativeNerveChain_boundary q ρ u hrho γ hγ,
      namedQuotientNerveMultiple_universal1, hmark]
  obtain ⟨y, hy, hdy⟩ := namedAttaching_polygon_multiple_old_boundary ρ q u hrho
    (quotientCorrectedRelativeNerveChain q ρ u hrho β)
    (quotientCorrectedRelativeNerveChain q ρ u hrho γ)
    c d hc hd hcdegree hddegree yC yD hyC hyD hC hD v hreference w hpolygon hboundary
  apply finiteSpine_relative_class_principal q ρ u hrho β γ hβ hγ w hmark
  refine ⟨y, hy, ?_⟩
  rw [hdy, quotientCorrectedRelativeNerveChain, quotientCorrectedRelativeNerveChain,
    namedQuotientNerveMultiple_universal2, map_sub]

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Transport of the explicit pre-substitution degree-one polygon to the
actual named quotient. All chains retain their actual cover sheets. -/

theorem cellularOrderHom_vertex_monotone (f : Hom (orderCx P) (orderCx Q)) :
    Monotone (show P → Q from f.onV) := by
  intro a b hab
  let e : OrdEdge P := ⟨(a, b), hab⟩
  have h := (f.onE e).2
  have hs : (f.onE e).1.1 = f.onV a := f.src_onE e
  have ht : (f.onE e).1.2 = f.onV b := f.tgt_onE e
  simp_all

variable {a : P} in
theorem universalNerveChain2_uOrderHom (c : OrdTri (UOrder P a) →₀ ℤ) :
    universalNerveChain2 (chain2 uOrderHom c) = ordNerveChain2 c := by
  change ordNerveChain2
    (Finsupp.mapDomain uOrderHomInv.onF (Finsupp.mapDomain uOrderHom.onF c)) = _
  rw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv (a := a)).onF ∘ uOrderHom.onF = id := by
    funext t
    exact homInv_onF_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
  rw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb PresModel BlockFamily Nerve Cell
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-- The source old-cover base is the actual spanning-tree root. The same
cylinder path used by the received comparison transports it to the quotient base. -/
def universalOldToNamedQuotient :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (univLift (orderCx (QOld (cmpRel (GenusVertex q))))
      (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q))

def universalOldToNamedOrder (p : universalOldOrder q) :
    UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) :=
  (universalOldToNamedQuotient ρ q u).onV p

theorem universalOldToNamedOrder_monotone : Monotone (universalOldToNamedOrder ρ q u) := by
  have hm := cellularOrderHom_vertex_monotone
    (uOrderHomInv.comp ((universalOldToNamedQuotient ρ q u).comp uOrderHom))
  intro p r hpr
  have h := hm hpr
  change @LE.le (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) inferInstance
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u p))
    (uOrderHomInv.onV (universalOldToNamedOrder ρ q u r)) at h
  simp_all [uOrderHomInv_vertex]

theorem universalOldToNamedOrder_end p :
    uOrderEnd (universalOldToNamedOrder ρ q u p) =
      qOldIncl (uOrderEnd p) := by
  change endV (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)
    (univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u) p)) = _
  rw [endV_pathTransportV, endV_univLiftV]
  rfl

theorem universalOldToNamedOrder_edge e :
    uOrderEdge ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onE e) =
      (universalOldToNamedQuotient ρ q u).onE (uOrderEdge e) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u e.1.1)
      (universalOldToNamedOrder_end ρ q u e.1.2)

theorem universalOldToNamedOrder_face t :
    uOrderFace ((orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)).onF t) =
      (universalOldToNamedQuotient ρ q u).onF (uOrderFace t) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact Prod.ext (universalOldToNamedOrder_end ρ q u t.1.1)
      (Prod.ext (universalOldToNamedOrder_end ρ q u t.1.2.1)
        (universalOldToNamedOrder_end ρ q u t.1.2.2))

theorem universalOldToNamedOrder_square :
    uOrderHom.comp (orderCxMap (universalOldToNamedOrder ρ q u)
      (universalOldToNamedOrder_monotone ρ q u)) =
      (universalOldToNamedQuotient ρ q u).comp uOrderHom := by
  apply Hom.ext'
  · rfl
  · funext e; exact universalOldToNamedOrder_edge ρ q u e
  · funext t; exact universalOldToNamedOrder_face ρ q u t

theorem universalOldToNamedQuotient_nerve_chain2
    c :
    universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
      cmap (universalOldToNamedOrder ρ q u) (universalNerveChain2 c) := by
  have hsource : chain2 uOrderHom (chain2 uOrderHomInv c) = c := by
    change Finsupp.mapDomain uOrderHom.onF (Finsupp.mapDomain uOrderHomInv.onF c) = c
    rw [← Finsupp.mapDomain_comp]
    have hi : uOrderHom.onF ∘ (uOrderHomInv
        (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)).onF = id := by
      funext t
      exact homInv_onF_apply uOrderHom Function.bijective_id
        ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
        ⟨uOrderFace_injective, uOrderFace_surjective⟩ t
    rw [hi, Finsupp.mapDomain_id]
  calc
    _ = universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 uOrderHom (chain2 uOrderHomInv c))) := by simp_all
    _ = universalNerveChain2 (chain2 uOrderHom
        (chain2 (orderCxMap (universalOldToNamedOrder ρ q u)
          (universalOldToNamedOrder_monotone ρ q u)) (chain2 uOrderHomInv c))) := by
      rw [← chain2_comp_apply, ← universalOldToNamedOrder_square, chain2_comp_apply]
    _ = _ := by
      rw [universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
      rfl

theorem universalOldToNamedOrder_nerve_old c
    (hc : c ∈ Inc _) :
    cmap (universalOldToNamedOrder ρ q u) c ∈
      IncOn fun p => InQOld (uOrderEnd p) := by
  apply cmap_mem_incOn_of_maps (universalOldToNamedOrder_monotone ρ q u) _ hc
  intro p
  rw [universalOldToNamedOrder_end]
  trivial

/-- The entire barycentric source cover maps into the genuine attaching
intersection, before applying the last-vertex projection. -/
def universalPolygonAttachingRealization
    (σ : NeSpx (cmpRel (UniversalPolygonCover q))) : namedAttachingCover q ρ u :=
  ⟨universalOldToNamedOrder ρ q u (universalPolygonRealization q σ), by
    rw [universalOldToNamedOrder_end, universalPolygonRealization_end]
    exact ⟨trivial, rfl⟩⟩

theorem universalPolygonAttachingRealization_monotone :
    Monotone (universalPolygonAttachingRealization ρ q u) :=
  (universalOldToNamedOrder_monotone ρ q u).comp (universalPolygonRealization_monotone q)

theorem universalPolygonAttachingRealization_projection
    σ :
    qAttachingCoverEnd (namedQuotientBase ρ q u)
      (universalPolygonAttachingRealization ρ q u σ) =
      barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ := by
  have h := qAttachingCoverEnd_spec (namedQuotientBase ρ q u)
    (universalPolygonAttachingRealization ρ q u σ)
  erw [universalOldToNamedOrder_end, universalPolygonRealization_end] at h
  exact Subtype.ext (congrArg (fun t : QOld (cmpRel (GenusVertex q)) => t.1.spx)
    (Sum.inl.inj h))

def universalPolygonToNamedSurface p :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization ρ q u (spx1 p))

theorem universalPolygonToNamedSurface_projection p :
    namedSurfaceProjection ρ q u (universalPolygonToNamedSurface ρ q u p) =
      universalPolygonProjection q p := by
  change chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
    (universalPolygonAttachingRealization ρ q u (spx1 p))) = _
  rw [universalPolygonAttachingRealization_projection, barycentricMap_spx1, chainMax_spx1]

theorem universalPolygonToNamedSurface_monotone :
    Monotone (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  let T := attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hT := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  let s := universalPolygonAttachingRealization ρ q u (spx2 hpr)
  have hp :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_left hpr))
  have hr : universalPolygonToNamedSurface ρ q u r ≤ T s :=
    hT (universalPolygonAttachingRealization_monotone ρ q u (spx1_le_spx2_right hpr))
  have he : universalPolygonToNamedSurface ρ q u r = T s := by
    apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj hr le_rfl
    rw [universalPolygonToNamedSurface_projection]
    change universalPolygonProjection q r =
      chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
        (universalPolygonAttachingRealization ρ q u (spx2 hpr)))
    rw [universalPolygonAttachingRealization_projection,
      barycentricMap_spx2]
    letI : DecidableEq (GenusVertex q) := Classical.decEq _
    exact (chainMax_spx2 ((universalPolygonProjection_isPosetCover q).mono hpr)).symm
  exact he.symm ▸ hp

theorem universalPolygonToNamedSurface_strictMono :
    StrictMono (universalPolygonToNamedSurface ρ q u) := by
  intro p r hpr
  apply lt_of_le_of_ne (universalPolygonToNamedSurface_monotone ρ q u hpr.le)
  intro he
  have hp := congrArg (namedSurfaceProjection ρ q u) he
  rw [universalPolygonToNamedSurface_projection, universalPolygonToNamedSurface_projection] at hp
  exact hpr.ne ((universalPolygonProjection_isPosetCover q).up_inj le_rfl hpr.le hp)

/-- Singleton lifts and general simplex lifts give the same surface sheet
at the maximal original cell. This is stronger than equality after projection. -/
theorem universalPolygonAttachingRealization_lastVertex
    σ :
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
      (namedQuotientPos_isConnected ρ q u) (universalPolygonAttachingRealization ρ q u σ) =
      universalPolygonToNamedSurface ρ q u (chainMax σ) := by
  have hs : spx1 (chainMax σ) ≤ σ := by
    intro p hp
    have he : p = chainMax σ := by simpa only [spx1, Finset.mem_singleton] using hp
    rw [he]
    exact chainMax_mem σ
  have hm := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
      (universalPolygonAttachingRealization_monotone ρ q u hs)
  apply Eq.symm
  apply (namedSurfaceProjection_isPosetCover ρ q u).down_inj hm le_rfl
  erw [universalPolygonToNamedSurface_projection]
  change universalPolygonProjection q (chainMax σ) =
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (universalPolygonAttachingRealization ρ q u σ))
  rw [universalPolygonAttachingRealization_projection]
  erw [chainMax_barycentricMap]

def transportedUniversalPolygonPole : NamedPolygonPole ρ q u :=
  ⟨universalPolygonToNamedSurface ρ q u (universalPolygonPole q).1,
    (universalPolygonToNamedSurface_projection ρ q u _).trans (universalPolygonPole q).2⟩

theorem universalPolygonToNamedSurface_fundamental :
    chain2 (strictOrderCxMap (universalPolygonToNamedSurface ρ q u)
      (universalPolygonToNamedSurface_strictMono ρ q u)) (universalPolygon q).cellularFundamental =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u) := by
  have hsource : (universalPolygon q).cellularFundamental =
      polygonCoverFilling (gc q) (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q) (universalPolygonPole q) :=
    CoveredPolygon.cellularFundamental_unique (gc q) (universalPolygonProjection q)
      (universalPolygonProjection_isPosetCover q) (universalPolygon q) _
  rw [hsource]
  exact polygonCoverFilling_map (gc q) (universalPolygonProjection q)
    (universalPolygonProjection_isPosetCover q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (universalPolygonToNamedSurface ρ q u)
    (universalPolygonToNamedSurface_strictMono ρ q u)
    (universalPolygonToNamedSurface_projection ρ q u) (universalPolygonPole q)

def transportedUniversalPolygonAttachingChain :=
  ordNerveChain2 (chain2 (orderCxMap (universalPolygonAttachingRealization ρ q u)
    (universalPolygonAttachingRealization_monotone ρ q u))
      (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)))

theorem transportedUniversalPolygonAttachingChain_mem_inc :
    transportedUniversalPolygonAttachingChain ρ q u ∈ Inc _ := ordNerveChain2_mem_inc _

theorem transportedUniversalPolygonAttachingChain_degree :
    lengthProjection 3 (transportedUniversalPolygonAttachingChain ρ q u) =
      transportedUniversalPolygonAttachingChain ρ q u := ordNerveChain2_lengthProjection _

/-- Exact normalization to the actual lifted degree-one filling, at its
transported pole. No arbitrary nullhomotopy enters this identity. -/
theorem transportedUniversalPolygonAttachingChain_normalized :
    namedAttachingNerveSurfaceChain ρ q u (transportedUniversalPolygonAttachingChain ρ q u) =
      namedPolygonFillingAt ρ q u (transportedUniversalPolygonPole ρ q u) := by
  let F : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
    attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)
  have hF := attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
  have hs : (orderCxMap F hF).comp
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u)) =
      (orderCxMap (universalPolygonToNamedSurface ρ q u)
        (universalPolygonToNamedSurface_monotone ρ q u)).comp
          (orderCxMap chainMax chainMax_monotone) := by
    apply Hom.ext'
    · funext σ; exact universalPolygonAttachingRealization_lastVertex ρ q u σ
    · funext e
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (universalPolygonAttachingRealization_lastVertex ρ q u _)
    · funext t
      apply Subtype.ext
      exact Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
        (Prod.ext (universalPolygonAttachingRealization_lastVertex ρ q u _)
          (universalPolygonAttachingRealization_lastVertex ρ q u _))
  change normalizeOrdChain2 (chain2 (orderCxMap F hF)
    (decodeOrdNerve2 (ordNerveChain2 (chain2
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u))
      (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)))))) = _
  rw [decodeOrdNerve2_encode]
  rw [← chain2_comp_apply, hs, chain2_comp_apply,
    normalizeOrdChain2_strict_map,
    barycentricChain2_lastVertex]
  exact universalPolygonToNamedSurface_fundamental ρ q u

theorem universalPolygonAttachingRealization_square :
    (namedAttachingIntoUniversal q ρ u).comp
      (orderCxMap (universalPolygonAttachingRealization ρ q u)
        (universalPolygonAttachingRealization_monotone ρ q u)) =
      (universalOldToNamedQuotient ρ q u).comp (universalPolygonLift q) := by
  apply Hom.ext'
  · rfl
  · funext e
    exact universalOldToNamedOrder_edge ρ q u
      ((orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q)).onE e)
  · funext t
    exact universalOldToNamedOrder_face ρ q u
      ((orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q)).onF t)

/-- The reference in the attaching intersection is the exact image of the
source old-cover polygon, with every sheet and face coefficient unchanged. -/
theorem transportedUniversalPolygonAttachingChain_image :
    cmap Subtype.val
      (transportedUniversalPolygonAttachingChain ρ q u) =
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u)
        (universalOldPolygonChain q)) := by
  let b := barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental)
  have he c :
      universalNerveChain2 (chain2 (namedAttachingIntoUniversal q ρ u) c) =
        cmap Subtype.val (ordNerveChain2 c) := by
    rw [namedAttachingIntoUniversal, chain2_comp_apply,
      universalNerveChain2_uOrderHom, ordNerveChain2_chain2]
  erw [← he, ← chain2_comp_apply, universalPolygonAttachingRealization_square,
    chain2_comp_apply]
  rfl

/-- Any source old-cover chain in the selected polygon class is transported
to the explicit degree-one attaching reference, with an actual old correction. -/
theorem universalOldToNamedQuotient_polygon_reference
    c
    (hgeometry : ∃ y ∈ Inc (universalOldOrder q),
      universalNerveChain2 c = universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y) :
    ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
      universalNerveChain2 (chain2 (universalOldToNamedQuotient ρ q u) c) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y := by
  obtain ⟨y, hy, hcy⟩ := hgeometry
  refine ⟨cmap (universalOldToNamedOrder ρ q u) y,
    universalOldToNamedOrder_nerve_old ρ q u y hy, ?_⟩
  simp_all [universalOldToNamedQuotient_nerve_chain2, cmap_bdry, transportedUniversalPolygonAttachingChain_image]

end

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

/-! Sheetwise marking coefficients survive the actual lower-lift / chainMax
map and order normalization. Written proof terms; no Lean run performed. -/

abbrev namedSurfaceForward :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

theorem namedSurfaceForward_monotone : Monotone (namedSurfaceForward q ρ u) :=
  attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)

abbrev namedAttachingSurfaceChain1 :=
  attachingSurfaceChain1 (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

abbrev namedAttachingDeckHom g :=
  orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone

theorem exists_referenceMarkingFirst i :
    ∃ e : OrdEdge (namedAttachingCover q ρ u),
      ∃ p : List (OrdEdge (namedAttachingCover q ρ u) × Bool),
        namedAttachingMarkingPath q ρ u hrho 1 i = (e, true) :: p ∧
        e.1.1 = namedAttachingReference q ρ u hrho 1 ∧
        (namedAttachingProjection q ρ u).onE e = markingFirstEdge q i ∧
        mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
  have hm := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).2
  rw [gSig_first_edge] at hm
  cases hp : namedAttachingMarkingPath q ρ u hrho 1 i with
  | nil =>
      have hlen := congrArg List.length hm
      simp only [hp, mapPath_nil, List.length_nil, List.length_cons] at hlen
      omega
  | cons a p =>
      have hm' : ((namedAttachingProjection q ρ u).onE a.1, a.2) =
          (markingFirstEdge q i, true) ∧
          mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
        simpa only [hp, mapPath, List.map_cons, List.cons.injEq] using hm
      have hb : a.2 = true := congrArg Prod.snd hm'.1
      have he := congrArg Prod.fst hm'.1
      have hs := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).1
      rw [hp] at hs
      refine ⟨a.1, p, ?_, ?_, he, hm'.2⟩
      · exact congrArg (fun b => (a.1, b) :: p) hb
      · simpa only [hb, germSrc, orderCx, ite_true] using hs.1.symm

def referenceMarkingFirst i :=
  Classical.choose (exists_referenceMarkingFirst q ρ u hrho i)

def referenceMarkingTail i :=
  Classical.choose (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

theorem referenceMarkingFirst_spec i :
    namedAttachingMarkingPath q ρ u hrho 1 i =
        (referenceMarkingFirst q ρ u hrho i, true) :: referenceMarkingTail q ρ u hrho i ∧
      (referenceMarkingFirst q ρ u hrho i).1.1 = namedAttachingReference q ρ u hrho 1 ∧
      (namedAttachingProjection q ρ u).onE (referenceMarkingFirst q ρ u hrho i) =
        markingFirstEdge q i ∧
      mapPath (namedAttachingProjection q ρ u) (referenceMarkingTail q ρ u hrho i) =
        markingTail q i :=
  Classical.choose_spec (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

def allNamedAttachingMarkingPath g i :=
  mapPath (namedAttachingDeckHom q ρ u g) (namedAttachingMarkingPath q ρ u hrho 1 i)

def allNamedAttachingFirst g i :=
  (namedAttachingDeckHom q ρ u g).onE (referenceMarkingFirst q ρ u hrho i)

def allNamedAttachingTail g i :=
  mapPath (namedAttachingDeckHom q ρ u g) (referenceMarkingTail q ρ u hrho i)

theorem allNamedAttachingMarkingPath_cons g
    i :
    allNamedAttachingMarkingPath q ρ u hrho g i =
      (allNamedAttachingFirst q ρ u hrho g i, true) :: allNamedAttachingTail q ρ u hrho g i := congrArg (mapPath (namedAttachingDeckHom q ρ u g)) (referenceMarkingFirst_spec q ρ u hrho i).1

theorem allNamedAttachingFirst_lastEndpoints g
    i :
    (namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1),
      namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2)) =
      (markingBaseCell q, markingBedCell q i false) := by
  have he := (referenceMarkingFirst_spec q ρ u hrho i).2.2.1
  have hs := congrArg (fun e : MarkingSurfaceEdge q => e.1.1) he
  have ht := congrArg (fun e : MarkingSurfaceEdge q => e.1.2) he
  change qAttachingCoverEnd (namedQuotientBase ρ q u)
    (referenceMarkingFirst q ρ u hrho i).1.1 = (markingFirstEdge q i).1.1 at hs
  change qAttachingCoverEnd (namedQuotientBase ρ q u)
    (referenceMarkingFirst q ρ u hrho i).1.2 = (markingFirstEdge q i).1.2 at ht
  change (chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.1)),
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.2))) = _
  rw [namedAttachingDeck_projection, namedAttachingDeck_projection, hs, ht]
  simp only [markingFirstEdge, markingBaseFlag, chainMax_spx1, chainMax_spx2]

theorem allNamedAttachingFirst_surface_strict g
    i :
    namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1 <
      namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2 := by
  apply lt_of_le_of_ne ((namedSurfaceForward_monotone q ρ u)
    (allNamedAttachingFirst q ρ u hrho g i).2)
  intro he
  have hp := allNamedAttachingFirst_lastEndpoints q ρ u hrho g i
  have hs := congrArg Prod.fst hp
  have ht := congrArg Prod.snd hp
  have hh := congrArg (namedSurfaceProjection ρ q u) he
  dsimp only at hs ht
  rw [hs, ht] at hh
  cases hh

def allNamedSurfaceFirst (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    StrictOrdEdge (NamedSurfaceCover ρ q u) :=
  ⟨(namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1,
      namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2),
    allNamedAttachingFirst_surface_strict q ρ u hrho g i⟩

theorem allNamedSurfaceFirst_source g
    i :
    (allNamedSurfaceFirst q ρ u hrho g i).1.1 =
      namedSurfaceDeck ρ q u g
        (namedSurfaceForward q ρ u (namedAttachingReference q ρ u hrho 1)) := by
  change namedSurfaceForward q ρ u
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.1) = _
  rw [(referenceMarkingFirst_spec q ρ u hrho i).2.1]
  exact namedAttachingToSurface_deck ρ q u g _

theorem allNamedSurfaceFirst_target_projection g
    i :
    namedSurfaceProjection ρ q u (allNamedSurfaceFirst q ρ u hrho g i).1.2 =
      markingBedCell q i false :=
  congrArg Prod.snd (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)

theorem allNamedSurfaceFirst_injective :
    Function.Injective fun x : QuotientMarkingGroup q ρ u × (Fin q × Bool) =>
      allNamedSurfaceFirst q ρ u hrho x.1 x.2 := by
  intro x y h
  have hs := congrArg (fun e : StrictOrdEdge (NamedSurfaceCover ρ q u) => e.1.1) h
  dsimp only at hs
  rw [allNamedSurfaceFirst_source, allNamedSurfaceFirst_source] at hs
  have hg := congrArg (fun v : NamedSurfaceCover ρ q u => v.1.1) hs
  have hg' := deckV_injective_in_group _
    (namedSurfaceForward q ρ u (namedAttachingReference q ρ u hrho 1)).1.1 hg
  have ht := congrArg (fun e : StrictOrdEdge (NamedSurfaceCover ρ q u) =>
    namedSurfaceProjection ρ q u e.1.2) h
  dsimp only at ht
  rw [allNamedSurfaceFirst_target_projection, allNamedSurfaceFirst_target_projection] at ht
  have hi := congrArg (fun z : Fin q × Bool × Bool => (z.1, z.2.1)) (Cell.bed.inj ht)
  exact Prod.ext hg' hi

theorem markingTail_lastEndpoints_avoids i j
    a (ha : a ∈ markingTail q j) :
    (chainMax a.1.1.1, chainMax a.1.1.2) ≠
      (markingBaseCell q, markingBedCell q i false) := by
  simp only [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingBedBaseFlag, markingBedMidFlag, markingMidFlag, markingBaseFlag,
      markingBaseCell, markingBedCell, markingMidCell]
  all_goals intro h
  · cases h
  · cases h
  · grind

theorem allNamedAttachingTail_surface_avoids g h
    i j a
    (ha : a ∈ allNamedAttachingTail q ρ u hrho h j) :
    (namedSurfaceForward q ρ u a.1.1.1, namedSurfaceForward q ρ u a.1.1.2) ≠
      (allNamedSurfaceFirst q ρ u hrho g i).1 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hb' : ((namedAttachingProjection q ρ u).onE b.1, b.2) ∈ markingTail q j := by
    rw [← (referenceMarkingFirst_spec q ρ u hrho j).2.2.2]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  intro he
  have hp := (congrArg (fun z : NamedSurfaceCover ρ q u × NamedSurfaceCover ρ q u =>
    (namedSurfaceProjection ρ q u z.1, namedSurfaceProjection ρ q u z.2)) he).trans
      (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)
  change (chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u h b.1.1.1)),
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u h b.1.1.2))) = _ at hp
  rw [namedAttachingDeck_projection, namedAttachingDeck_projection] at hp
  exact markingTail_lastEndpoints_avoids q i j _ hb' hp

def allNamedAttachingMarkingChains :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (allNamedAttachingMarkingPath q ρ u hrho x.1 x.2)

def allNamedSurfaceMarkingChains :=
  (normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
    (allNamedAttachingMarkingChains q ρ u hrho)

theorem allNamedSurfaceMarkingChains_coefficient
    c
    g i :
    allNamedSurfaceMarkingChains q ρ u hrho c (allNamedSurfaceFirst q ρ u hrho g i) = c (g, i) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      change normalizedWeakChain1To _ _
        (allNamedAttachingMarkingChains q ρ u hrho (Finsupp.single x n)) _ = _
      rw [allNamedAttachingMarkingChains, Finsupp.linearCombination_single, map_zsmul,
        Finsupp.smul_apply, allNamedAttachingMarkingPath_cons,
        normalizedWeakChain1To_positive_first_coefficient _ _ _ _
          (allNamedSurfaceFirst q ρ u hrho x.1 x.2) _ rfl
          (allNamedAttachingTail_surface_avoids q ρ u hrho g x.1 i x.2)]
      have hinj := allNamedSurfaceFirst_injective q ρ u hrho
      have heq : allNamedSurfaceFirst q ρ u hrho x.1 x.2 =
          allNamedSurfaceFirst q ρ u hrho g i ↔ x = (g, i) := by
        constructor
        · exact @hinj x (g, i)
        · rintro rfl
          rfl
      simp_all [Finsupp.single_apply, smul_eq_mul, mul_one, mul_zero]

theorem allNamedSurfaceMarkingChains_injective :
    Function.Injective (allNamedSurfaceMarkingChains q ρ u hrho) := by
  intro c d he
  ext x
  have h := congrArg (fun z : StrictOrdEdge (NamedSurfaceCover ρ q u) →₀ ℤ =>
    z (allNamedSurfaceFirst q ρ u hrho x.1 x.2)) he
  simpa only [allNamedSurfaceMarkingChains_coefficient] using h

theorem namedAttachingIntoUniversal_chain1_injective :
    Function.Injective (chain1 (namedAttachingIntoUniversal q ρ u)) := by
  apply Finsupp.mapDomain_injective
  intro e f h
  have he := uOrderEdge_injective h
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg (fun d => d.1.1) he))
    (Subtype.ext (congrArg (fun d => d.1.2) he))

theorem allNamedAttachingMarkingChains_image
    c :
    chain1 (namedAttachingIntoUniversal q ρ u) (allNamedAttachingMarkingChains q ρ u hrho c) =
      allQuotientSurfaceMarkingChains q ρ u c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single x n =>
      simp only [allNamedAttachingMarkingChains, allQuotientSurfaceMarkingChains,
        liftedMarkingChainMap, Finsupp.linearCombination_single, map_smul]
      apply congrArg fun z => n • z
      have hbase : chain1 (namedAttachingIntoUniversal q ρ u)
          (pathChain (namedAttachingMarkingPath q ρ u hrho 1 x.2)) =
          pathChain (uLiftPath
            (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
            (quotientCylinderVertex q ρ u)) := by
        change Finsupp.mapDomain (namedAttachingIntoUniversal q ρ u).onE _ = _
        rw [← pathChain_map]
        change pathChain (mapPath (namedAttachingIntoUniversal q ρ u)
          (namedAttachingMarkingPath q ρ u hrho 1 x.2)) = _
        rw [namedAttachingMarkingPath_image]
        simp only [map_one, deckV_one]
      have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
          (orderCx (namedQuotientPos ρ q u)).tgt
          (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
          (endV (quotientCylinderVertex q ρ u))
          ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
        rw [quotientCylinderVertex_end]
        exact isPath_mapPath _ (surfaceOldMarking_isPath q x.2)
      unfold allNamedAttachingMarkingPath
      rw [mapPath, pathChain_map]
      erw [namedAttachingIntoUniversal_chain1_deck, hbase]
      simpa only [quotientSurfaceMarking_first_edge, allQuotientMarkingVertex] using
        univDeck_pathChain (K := orderCx (namedQuotientPos ρ q u))
          (namedQuotientBase ρ q u) x.1 (quotientCylinderVertex q ρ u) hp

theorem namedAttachingMarkingChains_factor
    c :
    namedAttachingMarkingChains q ρ u hrho c =
      allNamedAttachingMarkingChains q ρ u hrho
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  apply namedAttachingIntoUniversal_chain1_injective q ρ u
  rw [namedAttachingMarkingChains_image, allNamedAttachingMarkingChains_image,
    quotientSurfaceMarkingChains_factor]

theorem namedSurfaceMarkingChains_factor
    c :
    normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
        (namedAttachingMarkingChains q ρ u hrho c) =
      allNamedSurfaceMarkingChains q ρ u hrho
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := congrArg
    (normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u))
    (namedAttachingMarkingChains_factor q ρ u hrho c)

theorem allNamedAttachingMarkingChains_translate g
    c :
    allNamedAttachingMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (namedAttachingDeckHom q ρ u g) (allNamedAttachingMarkingChains q ρ u hrho c) := by
  apply namedAttachingIntoUniversal_chain1_injective q ρ u
  simp [allNamedAttachingMarkingChains_image, namedAttachingIntoUniversal_chain1_deck, allQuotientSurfaceMarkingChains_translate]

theorem namedSurfaceForward_deck_square g :
    (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
        (namedAttachingDeckHom q ρ u g) =
      (orderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).monotone).comp
        (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)) := by
  apply Hom.ext'
  · funext p
    exact namedAttachingToSurface_deck ρ q u g p
  · funext e
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g e.1.1)
      (namedAttachingToSurface_deck ρ q u g e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.1)
      (Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.2.1)
        (namedAttachingToSurface_deck ρ q u g t.1.2.2))

theorem allNamedSurfaceMarkingChains_translate g
    c :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (allNamedSurfaceMarkingChains q ρ u hrho c) := by
  change normalizeOrdChain1
    (chain1 (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u))
      (allNamedAttachingMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c))) = _
  erw [allNamedAttachingMarkingChains_translate, ← chain1_comp_apply,
    namedSurfaceForward_deck_square, chain1_comp_apply,
    normalizeOrdChain1_strict_map]
  rfl

theorem allNamedSurfaceMarkingChains_multiply
    w
    c :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (allNamedSurfaceMarkingChains q ρ u hrho c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [ReceivedTree.multiplyCellChain, allNamedSurfaceMarkingChains_translate]

/-- Exact recovery in the entire quotient group from the normalized surface
boundary. The chain map need only be injective on these genuine markings. -/
theorem namedSurfaceMarking_multiple_reflect
    c d
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (h : namedAttachingSurfaceChain1 q ρ u
        (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho c)) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (namedAttachingSurfaceChain1 q ρ u
            (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho d)))) w.coeff) :
    quotientSurfaceMarkingChains q ρ u hrho c =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          (quotientSurfaceMarkingChains q ρ u hrho d)) w.coeff := by
  change normalizedChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
      (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho c)) =
    Finsupp.linearCombination ℤ (fun g =>
      chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (normalizedChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
          (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho d)))) w.coeff at h
  simp only [← normalizedWeakChain1To_normalize, namedSurfaceMarkingChains_factor] at h
  rw [← allNamedSurfaceMarkingChains_multiply] at h
  have hc := allNamedSurfaceMarkingChains_injective q ρ u hrho h
  simp only [quotientSurfaceMarkingChains_factor]
  rw [hc, allQuotientSurfaceMarkingChains_multiply]

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The boundary of the actual polygon reconstruction recovers the complete
marked boundary before old-chain comparison. No independent marking-scalar
hypothesis remains. -/

open Nerve in
variable {P : Type u} [PartialOrder P] in
theorem decodeOrdNerve2_boundary_of_encoded_boundary
    c (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c)
    b (hb : Nerve.bdry c = ordNerveChain1 b) :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 c) = b := by
  apply ordNerveChain1_injective <;> simp_all [ordNerveChain1_bdry2, ordNerveChain2_decode]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-- Decode and normalize the genuine marked boundary of the attaching chain.
All coefficients and cover sheets are retained. -/
theorem namedAttachingNerveSurfaceChain_marked_boundary
    hrho
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c)
    b
    (hb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b) :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedAttachingNerveSurfaceChain ρ q u c) =
      namedAttachingSurfaceChain1 q ρ u
        (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho b)) := by
  have hdecoded :=
    decodeOrdNerve2_boundary_of_encoded_boundary c hc hd
      (namedAttachingMarkingChains q ρ u hrho b) hb
  erw [bdry2_normalizeOrdChain2, bdry2_chain2, hdecoded]
  exact normalizedWeakChain1To_normalize
    (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
    (namedAttachingMarkingChains q ρ u hrho b)

/-- The old three-chain in the relative comparison does not alter the
actual attaching boundary. This proves the input of the preceding lemma. -/
theorem namedAttaching_marked_boundary_of_relative_class
    hrho
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    c
    y
    (hC : quotientCorrectedRelativeNerveChain q ρ u hrho β =
      cmap Subtype.val c + Nerve.bdry y) :
    Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho
      ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) := by
  apply cmap_val_injective _
    ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
  have h := congrArg Nerve.bdry hC
  simpa [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho β hβ, map_add, Nerve.bdry_bdry, add_zero, cmap_bdry, namedAttachingNerveBoundary_image] using h.symm

theorem namedPolygonMultipleAt_boundary v
    w :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedPolygonMultipleAt ρ q u v w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u)) (namedPolygonFillingAt ρ q u v))) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp only [map_add, MonoidAlgebra.coeff_add, hw, hz]
  | single g n =>
      let f := fun g => chain2
        (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      have hm : namedPolygonMultipleAt ρ q u v (MonoidAlgebra.single g n) = n • f g := by
        change Finsupp.linearCombination ℤ f (Finsupp.single g n) = n • f g
        exact Finsupp.linearCombination_single ℤ n g
      rw [hm, map_zsmul, bdry2_chain2]
      let h := fun g => chain1
        (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u)) (namedPolygonFillingAt ρ q u v))
      change n • h g = Finsupp.linearCombination ℤ h (Finsupp.single g n)
      exact (Finsupp.linearCombination_single ℤ n g).symm

/-- Polygon rigidity itself supplies the previously separate equality of
universal-cover marking chains, for the same full quotient-group scalar. -/
theorem namedPolygon_reconstruction_marking_multiple
    hrho
    c d (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    b e
    (hcb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b)
    (hdb : Nerve.bdry d = namedAttachingNerveBoundary q ρ u hrho e)
    v
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    (hrelative : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c)) :
    quotientSurfaceMarkingChains q ρ u hrho b =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          (quotientSurfaceMarkingChains q ρ u hrho e))
        (namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)).coeff := by
  let w := namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)
  have hp :=
    namedPolygon_reconstruct_at_pole ρ q u v _ hrelative
  have hb := congrArg (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))) hp
  rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hcdegree b hcb,
    namedPolygonMultipleAt_boundary, ← hreference,
    namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho d hd hddegree e hdb] at hb
  exact namedSurfaceMarking_multiple_reflect q ρ u hrho b e w hb

/-- The geometric principal-vector theorem with the marking comparison
derived from reconstruction, rather than supplied as a hypothesis. -/
theorem finiteSpine_polygon_reference_principal_of_geometry
    hrho
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    c d
    (hc : c ∈ Inc _) (hd : d ∈ Inc _)
    (hcdegree : lengthProjection 3 c = c) (hddegree : lengthProjection 3 d = d)
    yC yD
    (hyC : yC ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hyD : yD ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hC : quotientCorrectedRelativeNerveChain q ρ u hrho β =
      cmap Subtype.val c + Nerve.bdry yC)
    (hD : quotientCorrectedRelativeNerveChain q ρ u hrho γ =
      cmap Subtype.val d + Nerve.bdry yD)
    v
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v)
    (hrelative : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c)) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  have hcb := namedAttaching_marked_boundary_of_relative_class ρ q u hrho β hβ c yC hC
  have hdb := namedAttaching_marked_boundary_of_relative_class ρ q u hrho γ hγ d yD hD
  have hmark := namedPolygon_reconstruction_marking_multiple ρ q u hrho c d hc hd
    hcdegree hddegree _ _ hcb hdb v hreference hrelative
  exact finiteSpine_polygon_reference_principal ρ q u hrho β γ hβ hγ
    c d hc hd hcdegree hddegree yC yD hyC hyD hC hD v hreference hrelative hmark

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The actual marking boundary supplies polygon relativity automatically. -/

variable {P Q I : Type u} [PartialOrder P] [PartialOrder Q] in
theorem normalizedWeakChain1To_paths_boundary_support
    f hf (S : Q → Prop)
    (p : I → List (OrdEdge P × Bool))
    (hp : ∀ i a, a ∈ p i → S (f a.1.1.1) ∧ S (f a.1.1.2))
    c :
    ∀ e ∈ (normalizedWeakChain1To f hf (Finsupp.linearCombination ℤ
      (fun i => pathChain (p i)) c)).support, S e.1.1 ∧ S e.1.2 := by
  intro e he
  by_contra hnot
  have hz i : normalizedWeakChain1To f hf (pathChain (p i)) e = 0 := by
    apply normalizedWeakChain1To_path_apply_zero
    intro a ha heq
    apply hnot
    rw [← heq]
    exact hp i a ha
  have hzero : normalizedWeakChain1To f hf
      (Finsupp.linearCombination ℤ (fun i => pathChain (p i)) c) e = 0 := by
    clear he
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd, add_zero]
    | single i n =>
        simp only [Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply,
          hz, smul_zero]
  exact Finsupp.mem_support_iff.mp he hzero

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q]

/-- Every edge of the original marking has both last vertices on the
identified polygon boundary, including the flags that normalize to zero. -/
theorem gSig_lastEndpoints_boundary (i : Fin q × Bool)
    a (ha : a ∈ gSig q (i.1.val, i.2)) :
    InPolygonBoundary (gc q) (chainMax a.1.1.1) ∧
      InPolygonBoundary (gc q) (chainMax a.1.1.2) := by
  rw [gSig_first_edge] at ha
  simp only [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingFirstEdge, markingBaseFlag, markingBedBaseFlag, markingBedMidFlag,
      markingMidFlag, markingBaseCell, markingMidCell, markingBedCell, InPolygonBoundary]

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedAttachingMarkingPath_surface_boundary
    g i
    a
    (ha : a ∈ namedAttachingMarkingPath q ρ u hrho g i) :
    InPolygonBoundary (gc q)
        (namedSurfaceProjection ρ q u (namedSurfaceForward q ρ u a.1.1.1)) ∧
      InPolygonBoundary (gc q)
        (namedSurfaceProjection ρ q u (namedSurfaceForward q ρ u a.1.1.2)) := by
  have hm : ((namedAttachingProjection q ρ u).onE a.1, a.2) ∈ gSig q (i.1.val, i.2) := by
    rw [← (namedAttachingMarkingPath_spec q ρ u hrho g i).2]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact gSig_lastEndpoints_boundary q i _ hm

theorem namedSurfaceMarkingChains_boundary_support
    b :
    ∀ e ∈ (normalizedWeakChain1To (namedSurfaceForward q ρ u)
        (namedSurfaceForward_monotone q ρ u) (namedAttachingMarkingChains q ρ u hrho b)).support,
      InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.1) ∧
        InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.2) := normalizedWeakChain1To_paths_boundary_support
    (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
    (fun p : NamedSurfaceCover ρ q u =>
      InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u p))
    (fun x : PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool) =>
      namedAttachingMarkingPath q ρ u hrho x.1 x.2)
    (fun x a ha => namedAttachingMarkingPath_surface_boundary q ρ u hrho x.1 x.2 a ha) b

/-- The relative condition follows from the actual marking boundary; it is
not an additional geometric assumption on the arbitrary B2 input chain. -/
theorem namedAttachingNerveSurfaceChain_polygonRelative
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c)
    b
    (hb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b) :
    PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c) := by
  intro e he
  rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hd b hb] at he
  erw [← normalizedWeakChain1To_normalize] at he
  exact namedSurfaceMarkingChains_boundary_support q ρ u hrho b e he

/-- Once the actual geometric reference is fixed, the only assumptions on
an arbitrary coefficient vector are the original internal B2 equations.
Its attaching filling and old correction are provided by the proved cover
filling theorem, and polygon relativity is derived from its marked boundary. -/
theorem finiteSpine_polygon_reference_generates
    (γ : NamedSpineRel q → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    d (hd : d ∈ Inc _)
    (hddegree : lengthProjection 3 d = d)
    yD
    (hyD : yD ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hD : quotientCorrectedRelativeNerveChain q ρ u hrho γ =
      cmap Subtype.val d + Nerve.bdry yD)
    v
    (hreference : namedAttachingNerveSurfaceChain ρ q u d = namedPolygonFillingAt ρ q u v) :
    ∀ (β : NamedSpineRel q → MonoidAlgebra ℤ
        (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))),
      (∀ z : SpinePresentationGen q,
        (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
          (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) →
      ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
        ∀ m, β m = a * γ m := by
  intro β hβ
  obtain ⟨c, hc, hcdegree, hcb, yC, hyC, _hyCdegree, hC⟩ :=
    quotientCorrectedRelative_attaching_filling q ρ u hrho β hβ
  have hrelative := namedAttachingNerveSurfaceChain_polygonRelative q ρ u hrho
    c hc hcdegree _ hcb
  exact finiteSpine_polygon_reference_principal_of_geometry ρ q u hrho β γ hβ hγ
    c d hc hd hcdegree hddegree yC yD hyC hyD hC hD v hreference hrelative

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis

open Comb

/-! The literal signed word and literal edge path around the genus polygon.
The equality is before passing to homotopy or to edge-chain augmentation. -/

def commutatorLetterBlock {ι : Type u} (p : ι × ι) :=
  [(p.1, true), (p.2, true), (p.1, false), (p.2, false)]

def commutatorLetters {ι : Type u} (ps : List (ι × ι)) :=
  ps.flatMap commutatorLetterBlock

theorem mk_commutatorLetterBlock {ι : Type u} (p : ι × ι) :
    FreeGroup.mk (commutatorLetterBlock p) =
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹ := rfl

theorem mk_commutatorLetters {ι : Type u} (ps : List (ι × ι)) :
    FreeGroup.mk (commutatorLetters ps) = commWord FreeGroup.of ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change FreeGroup.mk (commutatorLetterBlock p ++ commutatorLetters ps) = _
      erw [← FreeGroup.mul_mk, mk_commutatorLetterBlock, ih, commWord_cons]

theorem wordPath_commutatorLetters {X : Complex2} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) ps :
    wordPath f (commutatorLetters ps) = surfacePath f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change wordPath f (commutatorLetterBlock p ++ commutatorLetters ps) = _
      simp_all [wordPath_append, commutatorLetterBlock, wordPath_cons, wordPath_nil, germLoopPath_pos, germLoopPath_neg, surfacePath]

theorem surfacePath_append {X : Complex2} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) ps rs :
    surfacePath f (ps ++ rs) = surfacePath f ps ++ surfacePath f rs := by
  induction ps <;> simp_all [surfacePath]

theorem surfacePath_eq_flatMap {X : Complex2} {a : X.V} {ι : Type u}
    (f : ι → Loop X a) ps :
    surfacePath f ps = ps.flatMap fun p =>
      (f p.1).1 ++ (f p.2).1 ++ revPath (f p.1).1 ++ revPath (f p.2).1 := by
  induction ps <;> simp_all [surfacePath]

theorem wordPath_map_letters {X : Complex2.{u}} {a : X.V} {ι κ : Type v}
    (f : κ → Loop X a) (j : ι → κ) (l : List (ι × Bool)) :
    wordPath f (l.map (fun x => (j x.1, x.2))) = wordPath (fun i => f (j i)) l := by
  induction l <;> aesop

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open Comb
open RACG Mirror PresModel BlockFamily
variable (q : ℕ)

/-- Exactly the four oriented letters of each handle, in polygon order. -/
def genusSurfaceLetters :=
  (finitePairs q).flatMap fun p =>
    [(p.1, true), (p.2, true), (p.1, false), (p.2, false)]

theorem genusSurfaceLetters_mk :
    FreeGroup.mk (genusSurfaceLetters q) = commWord FreeGroup.of (finitePairs q) :=
  mk_commutatorLetters (finitePairs q)

variable [NeZero q]

def naturalSurfaceLoops (i : ℕ × Bool) : Loop (sdCx (gc q)) (gBase q) :=
  ⟨gSig q i, isPath_gSig q i⟩

theorem naturalSurfaceLoops_block {n : ℕ} (hn : n < q) :
    surfacePath (naturalSurfaceLoops q) [((n, false), (n, true))] = gBlock q n := by
  simp_all [naturalSurfaceLoops, gSig, Nat.mod_eq_of_lt, Bool.false_eq_true, Nat.add_zero, surfacePath, List.append_nil, gPath_rev_a, gPath_rev_b]

/-- Every initial string of complete handle blocks is the actual polygon
boundary prefix, with its original edge order and signs. -/
theorem surfacePath_genPairs_eq_bdPath {n : ℕ} (hn : n ≤ q) :
    surfacePath (naturalSurfaceLoops q) (genPairs n) = bdPath (gc q) (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < q := by omega
      have hpairs : genPairs (n + 1) = genPairs n ++ [((n, false), (n, true))] := by
        simp [genPairs, List.range_succ, List.map_append, List.map_singleton]
      erw [hpairs, surfacePath_append, ih (by omega),
        naturalSurfaceLoops_block q hlt, bdPath_block]

theorem finiteSurfacePath_eq_bdPath :
    surfacePath (finiteMarkedLoops q) (finitePairs q) = bdPath (gc q) (8 * q) := by
  have hreindex : surfacePath (finiteMarkedLoops q) (finitePairs q) =
      surfacePath (naturalSurfaceLoops q) (genPairs q) := by
    simp only [surfacePath_eq_flatMap, finitePairs, genPairs, List.flatMap_map]
    have hrange := List.map_coe_finRange_eq_range (n := q)
    erw [← hrange, List.flatMap_map]
    rfl
  exact hreindex.trans (surfacePath_genPairs_eq_bdPath q (le_refl q))

/-- The marked free-group word traverses the genuine polygon boundary exactly. -/
theorem genusSurfaceLetters_wordPath :
    wordPath (finiteMarkedLoops q) (genusSurfaceLetters q) = bdPath (gc q) (8 * q) := by
  change wordPath (finiteMarkedLoops q) (commutatorLetters (finitePairs q)) = _
  erw [wordPath_commutatorLetters, finiteSurfacePath_eq_bdPath]

variable {I : Type}

/-- The same literal word on the named alphabet; no internal generator occurs. -/
def genusNamedSurfaceLetters : List ((I ⊕ (Fin q × Bool)) × Bool) :=
  (genusSurfaceLetters q).map fun x => (Sum.inr x.1, x.2)

omit [NeZero q] in
theorem genusNamedSurfaceLetters_mk :
    FreeGroup.mk (genusNamedSurfaceLetters q) =
      commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inr (α := I) i)) (finitePairs q) := by
  erw [genusNamedSurfaceLetters, ← FreeGroup.map.mk, genusSurfaceLetters_mk, map_commWord]
  rfl

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The explicit degree-one polygon has exactly the prescribed named Fox
boundary in the original universal old cover. -/

theorem wordPath_map_values {X Y : Complex2.{u}} {a : X.V} {b : Y.V} {I : Type v}
    f (p : I → Loop X a) (r : I → Loop Y b)
    (hr : ∀ i, (r i).1 = mapPath f (p i).1) l :
    wordPath r l = mapPath f (wordPath p l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨i, t⟩ := x
      cases t <;> simp_all [wordPath_cons, germLoopPath_pos, germLoopPath_neg, mapPath_append, mapPath_revPath]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

def universalOldSurfaceLoop (i : Fin q × Bool) :
    Loop (spineOldCx q) (universalSpineOldBase q) :=
  ⟨surfaceOldMarking q i, by
    erw [universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i⟩

theorem universalSpineOldReceiver_marked i :
    universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
      Pi1.mk (universalOldSurfaceLoop q i) := by
  erw [← namedSpinePi1Equiv_marked]
  change pi1Map (universalSpineToOld q) (markedSpineTree q).root
    ((namedSpinePi1Equiv q).symm
      ((namedSpinePi1Equiv q) (Pi1.mk (treeMarkedSpineLoop q i)))) = _
  erw [MulEquiv.symm_apply_apply]
  apply Quotient.sound
  change Htpy (spineOldCx q) (universalSpineOldBase q) (universalSpineOldBase q)
    (mapPath (universalSpineToOld q) (treeMarkedSpineLoop q i).1) (surfaceOldMarking q i)
  erw [universalSpine_marking_path, universalSpineOldBase_eq]
  exact spineMarkedLoop_toOld_htpy q i

/-- Internal generators do not occur in the polygon word. Representatives
are chosen only to apply the general word-chain dictionary on the full named
alphabet; the marked loops remain the original explicit surface paths. -/
def universalOldNamedLoop : NamedSpineGen q → Loop (spineOldCx q) (universalSpineOldBase q)
  | .inl z => Classical.choose (Quotient.exists_rep
      (universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))
  | .inr i => universalOldSurfaceLoop q i

theorem universalOldNamedLoop_class a :
    universalSpineOldReceiver q (qof (relSub (namedSpinePresentation q)) a) =
      Pi1.mk (universalOldNamedLoop q a) := by
  cases a with
  | inl z => exact (Classical.choose_spec (Quotient.exists_rep
      (universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))).symm
  | inr i => exact universalSpineOldReceiver_marked q i

theorem universalOldNamedLoop_polygon_word :
    wordPath (universalOldNamedLoop q)
      (genusNamedSurfaceLetters q) =
    mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)) := by
  erw [genusNamedSurfaceLetters, wordPath_map_letters]
  erw [wordPath_map_values (surfCx (cmpRel (GenusVertex q))) (finiteMarkedLoops q)
    (fun i => universalOldNamedLoop q (Sum.inr i)) fun _ => rfl]
  erw [genusSurfaceLetters_wordPath]

theorem universalPolygonFoxCoordinates :
    (coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).symm
      (fun a => proj (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q))) =
    Finsupp.mapDomain
      (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) => (x.1, Sum.inr x.2))
      (universalReferenceMarkingCoefficients q) := by
  apply (coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).injective
  erw [LinearEquiv.apply_symm_apply]
  funext a
  ext g
  erw [coords_apply]
  cases a with
  | inl z =>
      erw [namedSpineSurfaceWord_fox_internal, map_zero, Finsupp.zero_apply,
        Finsupp.mapDomain_notin_range]
      rintro ⟨⟨h, i⟩, he⟩
      exact Sum.inr_ne_inl (congrArg Prod.snd he)
  | inr i =>
      have hinj : Function.Injective
          fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
            (x.1, Sum.inr (α := SpinePresentationGen q) x.2) := fun x y h => Prod.ext
          (congrArg (fun z : PresGroup (namedSpinePresentation q) × NamedSpineGen q => z.1) h)
          (Sum.inr.inj (congrArg
            (fun z : PresGroup (namedSpinePresentation q) × NamedSpineGen q => z.2) h))
      erw [Finsupp.mapDomain_apply_of_injective hinj (a := (g, i))]
      erw [← ReceivedTree.cellCoordinates_apply (Fin q × Bool)
        (universalReferenceMarkingCoefficients q) i g]

theorem universalOldNamedLoop_chainMap_marked
    c :
    loopCoefficientChainMap (relSub (namedSpinePresentation q))
      (universalOldNamedLoop q) (universalSpineOldReceiver q)
      (Finsupp.mapDomain (fun x => (x.1, Sum.inr x.2)) c) =
    universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear <;> simp_all [loopCoefficientChainMap, universalSurfaceMarkingChains, universalOldNamedLoop, universalOldSurfaceLoop, loopCoefficientVertex]

/-- No degree or boundary hypothesis is left: the explicitly constructed
polygon boundary is exactly the original named surface Fox gradient. -/
theorem universalOldPolygonChain_boundary_marked :
    Comb.bdry2 _ (universalOldPolygonChain q) =
      universalSurfaceMarkingChains q (universalReferenceMarkingCoefficients q) := by
  erw [universalOldPolygonChain_boundary, ← universalOldNamedLoop_polygon_word]
  erw [lifted_wordPath_fox (relSub (namedSpinePresentation q))
    (universalOldNamedLoop q) (universalSpineOldReceiver q) (universalOldNamedLoop_class q)]
  erw [genusNamedSurfaceLetters_mk]
  change loopCoefficientChainMap (relSub (namedSpinePresentation q))
    (universalOldNamedLoop q) (universalSpineOldReceiver q)
    ((coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).symm
      fun a => proj (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q))) = _
  erw [universalPolygonFoxCoordinates, universalOldNamedLoop_chainMap_marked]

/-! The marked filling is selected before substitution with the geometric
class of the explicit degree-one polygon. -/

theorem normalizedSpineReference_exists :
    ∃ d : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 (universalReferenceOldChain q) =
          universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) + Nerve.bdry y := by
  obtain ⟨d, hd⟩ := exists_universalNamedSpine_markedFilling q
  have hz : Comb.bdry2 _ (universalReferenceOldChain q) =
      chain1 (universalNamedSpineComparison q) (Comb.bdry2 (universalNamedSpineCover q) d) := by
    rw [hd]
    exact universalReferenceOldChain_boundary q (universalOldPolygonChain_boundary_marked q)
  obtain ⟨d', hd', y, hy, hzy⟩ := universalSpine_adjust_to_chain q d (universalReferenceOldChain q) hz
  exact ⟨d', hd'.trans hd, y, hy, hzy⟩

/-- Genuine received-spine coordinates of the geometrically normalized
surface filling. This choice uses no core or substituted word. -/
def normalizedSpineReference :=
  Classical.choose (normalizedSpineReference_exists q)

theorem normalizedSpineReference_boundary :
    Comb.bdry2 (universalNamedSpineCover q) (normalizedSpineReference q) =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) :=
  (Classical.choose_spec (normalizedSpineReference_exists q)).1

theorem normalizedSpineReference_geometry :
    ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2 (universalReferenceOldChain q) =
        universalNerveChain2 (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) +
          Nerve.bdry y :=
  (Classical.choose_spec (normalizedSpineReference_exists q)).2

/-- After removing the exact old marking correction, the chosen chain
represents the actual degree-one source polygon modulo an old three-boundary. -/
theorem normalizedSpineReference_corrected_geometry :
    ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
          universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) =
        universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y := by
  obtain ⟨y, hy, hzy⟩ := normalizedSpineReference_geometry q
  refine ⟨-y, (Nerve.Inc _).neg_mem hy, ?_⟩
  rw [universalReferenceOldChain, map_add] at hzy
  rw [map_sub, map_neg]
  have hd : Nerve.bdry y =
      universalNerveChain2 (universalOldPolygonChain q) +
        universalNerveChain2 (universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) -
        universalNerveChain2 (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) := by
    rw [hzy]
    abel
  rw [hd]
  abel

end FiniteChains.Davis.Genus
