module

public import RequestProject.PresPosetGroupEquiv
public import RequestProject.QCubeCanonicalTwoCycles
public import RequestProject.BarycentricTwoChains

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool))

def cylinderRoseSet : Set (CylBase w) := {p | ∃ x : Rose α, p = cylIn _ x}

def cylinderRoseInclusion (x : Rose α) : cylinderRoseSet w :=
  ⟨cylIn _ x, x, rfl⟩

/-- The actual inner end of the cylinder is order isomorphic to the actual rose. -/
def cylinderRoseOrderIso : Rose α ≃o cylinderRoseSet w where
  toEquiv := Equiv.ofBijective (cylinderRoseInclusion w)
    ⟨fun x y h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨p, x, hx⟩
      aesop⟩
  map_rel_iff' := by rfl

variable {P : Type u} [PartialOrder P] (f : P → CylBase w)

/-- The actual projection from the actual rose preimage to the actual rose. -/
def cylinderCoverRoseEnd (p : cylinderCoverRoseSet w f) : Rose α :=
  (cylinderRoseOrderIso w).symm ⟨f p.val, p.property⟩

theorem cylinderCoverRoseEnd_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (cylinderCoverRoseEnd w f) :=
  (hf.restriction f _).postcomp_orderIso (cylinderRoseOrderIso w).symm

omit [PartialOrder P] in
theorem cylinderCoverRoseEnd_projection p :
    cylIn _ (cylinderCoverRoseEnd w f p) = f p.val := congrArg Subtype.val ((cylinderRoseOrderIso w).apply_symm_apply ⟨f p.val, p.property⟩)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w)

/-- The actual rose-preimage fibre is exactly the corresponding presentation-cover fibre. -/
def presCoverRoseFibreEquiv x :
    {p : cylinderCoverRoseSet w _ //
      cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f) p = x} ≃
    {p : P // f p = iRose w x} where
  toFun p := ⟨p.val.val.val, by
    have h := cylinderCoverRoseEnd_projection w _ p.val
    rw [p.property] at h
    exact (coneAdjCoverBaseEnd_spec f p.val.val).symm.trans (congrArg ConeAdj.inc h.symm)⟩
  invFun p := by
    let b : {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
      ⟨p.val, cylIn (aHom w) x, p.property.symm⟩
    have hb : coneAdjCoverBaseEnd f b = cylIn (aHom w) x :=
      Sum.inl.inj ((coneAdjCoverBaseEnd_spec f b).trans p.property)
    let q : cylinderCoverRoseSet w (coneAdjCoverBaseEnd f) := ⟨b, x, hb⟩
    refine ⟨q, ?_⟩
    exact cylIn_injective (aHom w)
      ((cylinderCoverRoseEnd_projection w (coneAdjCoverBaseEnd f) q).trans hb)
  left_inv p := by
    rfl
  right_inv p := by
    rfl

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

/-- The actual attaching map preserves strict comparability on each valid relator circle. -/
theorem relatorCircleAttaching_strictMono :
    StrictMono fun x : RelatorCircle w j => aFun w x.val := fun x y h => (by
    intro e
    obtain ⟨k, he⟩ := relatorCircle_edge_cases w j e
    obtain ⟨a, ha⟩ := exists_get_of_lt w k.isLt
    rcases he with rfl | rfl | rfl | rfl
    · change _ <
        aFun w (TCirc.pt w j k.val CPos.cedgL)
      rw [aFun_pt_cedgL_of_get w ha]
      exact (roseBaseEdge a.1 _).property
    · change aFun w (TCirc.pt w j k.val CPos.cmid) <
        aFun w (TCirc.pt w j k.val CPos.cedgL)
      rw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgL_of_get w ha]
      exact (roseMidEdge a.1 _).property
    · change aFun w (TCirc.pt w j k.val CPos.cmid) <
        aFun w (TCirc.pt w j k.val CPos.cedgR)
      rw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgR_of_get w ha]
      exact (roseMidEdge a.1 a.2).property
    · change _ <
        aFun w (TCirc.pt w j k.val CPos.cedgR)
      rw [aFun_pt_cedgR_of_get w ha]
      exact (roseBaseEdge a.1 a.2).property : ∀ e : StrictOrdEdge _,
      aFun w e.val.1.val < aFun w e.val.2.val) ⟨(x, y), h⟩

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J)
  (f : P → Rose α) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = aFun w x.val)

/-- The actual lifted midpoint belonging to a specified actual attaching letter. -/
def roseCoverLetterMidpoint (k : Fin (w j).length) a
    (ha : (w j)[k.val]? = some a) : roseCoverMidpoints f :=
  ⟨(m (relatorCirclePoint w j k CPos.cmid), a.1),
    (hp _).trans (aFun_pt_cmid_of_get w ha)⟩

/-- The genuine lifted attaching-circle chain is the signed sum of its actual generator chains. -/
theorem roseCoverFundamentalChain_map :
    chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then (1 : ℤ) else -1) •
          roseCoverGeneratorChain f hf
            (roseCoverLetterMidpoint w j f m hp k ((w j)[k.val])
              (List.getElem?_eq_getElem k.isLt)) := by
  classical
  erw [relatorCircleFundamentalChain, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  classical
  let p := roseCoverLetterMidpoint w j f m hp k ((w j)[↑k]) (List.getElem?_eq_getElem k.isLt)
  let M := strictOrderCxMap m hm
  have h1 : M.onE (relatorCircleEdge1 w j k) = roseCoverMidpointEndEdge f hf p (!((w j)[↑k]).2) := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w (List.getElem?_eq_getElem k.isLt)))
        ((hp _).trans (aFun_pt_cedgL_of_get w (List.getElem?_eq_getElem k.isLt)))
    · rfl
  have h2 : M.onE (relatorCircleEdge2 w j k) = roseCoverMidpointEndEdge f hf p ((w j)[↑k]).2 := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w (List.getElem?_eq_getElem k.isLt)))
        ((hp _).trans (aFun_pt_cedgR_of_get w (List.getElem?_eq_getElem k.isLt)))
    · rfl
  erw [map_sub, map_add, map_sub]
  change Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) +
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) = _
  erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, (by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j k.val))
        ((hp _).trans (aFun_pt_cedgL_of_get w (List.getElem?_eq_getElem k.isLt)))
    grind [strictOrderCxMap, relatorCircleEdge0, relatorCircleEdge1] : M.onE _ = roseCoverMidpointBaseEdge f hf p _), h1, h2, (by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j _))
        ((hp _).trans (aFun_pt_cedgR_of_get w (List.getElem?_eq_getElem k.isLt)))
    grind [strictOrderCxMap, relatorCircleEdge2, relatorCircleEdge3] : M.onE _ = roseCoverMidpointBaseEdge f hf p ((w j)[↑k]).2)]
  change _ = _ • roseCoverGeneratorChain f hf p
  cases hb : ((w j)[↑k]).2 <;> simp  [roseCoverGeneratorChain]
  abel

/-- The actual generator coefficients of the attaching circle are the signed sum of its lifted letters. -/
theorem roseCoverFundamentalChain_coordinates :
    roseCoverGeneratorCoordinates f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if (w j)[k.val].2 then 1 else -1) •
          Finsupp.single (roseCoverMidpointEdge f hf
            (roseCoverLetterMidpoint w j f m hp k _[k.val]
              (List.getElem?_eq_getElem k.isLt))) 1 := by
  classical
  erw [roseCoverFundamentalChain_map w j f hf m hm hp, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  erw [map_smul, roseCoverGeneratorChain_coordinates]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
open scoped Classical
/-! The actual normalized attaching-circle fundamental chain reads the
exponent vector in the subdivided rose. The rose coefficient realization
is injective and consists of genuine one-cycles. No genus modules or
topological classification hypotheses are used. Pending Lean verification. -/

variable {A J : Type u}

def roseIntegerBaseEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.base, Rose.edg a b), lt_of_le_of_ne (Rose.base_le_edg a b) (by simp)⟩

def roseIntegerMidEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.mid a, Rose.edg a b), lt_of_le_of_ne (Rose.mid_le_edg a b) (by simp)⟩

def roseIntegerGeneratorChain (a : A) : StrictOrdEdge (Rose A) →₀ ℤ :=
  Finsupp.single (roseIntegerBaseEdge a false) 1 -
    Finsupp.single (roseIntegerMidEdge a false) 1 +
    Finsupp.single (roseIntegerMidEdge a true) 1 -
    Finsupp.single (roseIntegerBaseEdge a true) 1

def roseIntegerRealize : (A →₀ ℤ) →ₗ[ℤ] StrictOrdEdge (Rose A) →₀ ℤ :=
  Finsupp.linearCombination ℤ roseIntegerGeneratorChain

theorem roseIntegerGeneratorChain_selected (a b : A) :
    roseIntegerGeneratorChain a (roseIntegerMidEdge b true) = if a = b then 1 else 0 := by
  classical
  have hb s : roseIntegerBaseEdge a s ≠ roseIntegerMidEdge b true := by
    intro h
    cases congrArg (fun e  => e.val.1) h
  have hm : roseIntegerMidEdge a false ≠ roseIntegerMidEdge b true := by
    intro h
    cases congrArg (fun e  => e.val.2) h
  simp [roseIntegerGeneratorChain, Finsupp.single_apply, hb, hm, (by
    all_goals simp [StrictOrdEdge, roseIntegerMidEdge] : roseIntegerMidEdge a true = roseIntegerMidEdge b true ↔ a = b)]

theorem roseIntegerRealize_selected c (a : A) :
    roseIntegerRealize c (roseIntegerMidEdge a true) = c a := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single b n =>
    simp only [roseIntegerRealize, Finsupp.linearCombination_single, Finsupp.smul_apply,
      roseIntegerGeneratorChain_selected, Finsupp.single_apply]
    simp

theorem roseIntegerRealize_injective : Function.Injective (roseIntegerRealize (A := A)) := by
  intro c d h
  ext a
  have he := congrArg (fun z => z (roseIntegerMidEdge a true)) h
  grind [roseIntegerRealize_selected]

theorem roseIntegerGeneratorChain_cycle a :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerGeneratorChain a) = 0 := by
  simp  [roseIntegerGeneratorChain, Comb.bdry1_single (X := _)]
  change Finsupp.single (Rose.edg a false) 1 - Finsupp.single Rose.base 1 -
      (Finsupp.single (Rose.edg a false) 1 - Finsupp.single (Rose.mid a) 1) +
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single (Rose.mid a) 1) -
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single Rose.base 1) = 0
  abel

theorem roseIntegerRealize_cycle c :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerRealize c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single a n =>
    erw [Finsupp.linearCombination_single, map_smul,
      roseIntegerGeneratorChain_cycle, smul_zero]

theorem mapOne_single_of_endpoints  [PartialOrder P] [PartialOrder Q]
    f hf (e : StrictOrdEdge P) (d : StrictOrdEdge Q)
    (he : (f e.val.1, f e.val.2) = d.val) :
    StrictNormalized.mapOne f hf (Finsupp.single e 1) = Finsupp.single d 1 := by
  erw [StrictNormalized.mapOne_single]
  have hn : f e.val.1 ≠ f e.val.2 := by
    grind
  simp_all [normalizeOrdEdge]

variable (w : J → List (A × Bool)) (j : J)

theorem relatorCircleLetterChain_exponent k :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp fun _ _ h => h) (relatorCircleLetterChain w j k) =
        if (w j)[k.val].2 then roseIntegerGeneratorChain (w j)[k.val].1
          else -roseIntegerGeneratorChain (w j)[k.val].1 := by
  let f := fun x : RelatorCircle w j => aFun w x.val
  let hf : Monotone f := (aFun_monotone w).comp fun _ _ h => h
  have hp : _ = some (w j)[k.val] := List.getElem?_eq_getElem k.isLt
  erw [map_sub, map_add, map_sub, mapOne_single_of_endpoints f hf _
    (roseIntegerBaseEdge _ _) (Prod.ext rfl (aFun_pt_cedgL_of_get w hp)), mapOne_single_of_endpoints f hf _
    (roseIntegerMidEdge _ _) (Prod.ext (aFun_pt_cmid_of_get w hp) (aFun_pt_cedgL_of_get w hp)), mapOne_single_of_endpoints f hf _
    (roseIntegerMidEdge _ _) (Prod.ext (aFun_pt_cmid_of_get w hp) (aFun_pt_cedgR_of_get w hp)), mapOne_single_of_endpoints f hf (relatorCircleEdge3 w j k)
    (roseIntegerBaseEdge _ _) (Prod.ext rfl (aFun_pt_cedgR_of_get w hp))]
  cases (w j)[k.val].2 <;> simp  [roseIntegerGeneratorChain]
  abel

theorem pathChain_eq_sum_get (l : List (A × Bool)) :
    pathChain l = ∑ k : Fin l.length,
      if l[k.val].2 then Finsupp.single l[k.val].1 1 else -Finsupp.single l[k.val].1 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    erw [Fin.sum_univ_succ]
    exact
      congrArg _ ih

theorem expVec_mk_eq_pathChain (l : List (A × Bool)) :
    FiniteChains.expVec (FreeGroup.mk l) = pathChain l := by
  classical
  exact congrArg Multiplicative.toAdd (Comb.expVec_pathChain l)

/-- Exact exponent-vector formula for the normalized image of the genuine
attaching-circle fundamental chain; valid also for the empty circle. -/
theorem relatorCircleFundamentalChain_exponent :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp fun _ _ h => h) (relatorCircleFundamentalChain w j) =
        roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w j))) := by
  erw [map_sum]
  simp_rw [relatorCircleLetterChain_exponent]
  erw [expVec_mk_eq_pathChain, pathChain_eq_sum_get, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases (w j)[k.val].2 <;>
    simp  [roseIntegerRealize]

end FiniteChains.PresModel
section
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

/-- Actual collapse normalization commutes with the edge boundary. -/
theorem bdry1_normalizedStrictChain1 g hg
    c :
    Comb.bdry1 (strictOrderCx P) (normalizedStrictChain1 g hg c) =
      Finsupp.mapDomain g (Comb.bdry1 (strictOrderCx P) c) := by
  erw [bdry1_normalizeOrdChain1, bdry1_chain1, bdry1_chain1]
  change Finsupp.mapDomain g (Finsupp.mapDomain id _) = _
  simp

end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → CylBase w) (hf : IsPosetCover f)

/-- The actual collapsed finite edge chain, linearly pulled back to the actual rose preimage. -/
def cylinderCoverCollapsedRoseChain :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] StrictOrdEdge (cylinderCoverRoseSet w f) →₀ ℤ :=
  (Finsupp.lcomapDomain (strictSubposetIncl _).onE
    (strictSubposetIncl_onE_injective _)).comp
      (normalizedStrictChain1 _ (cylinderCoverCollapse_monotone w hf))

/-- Including the actual rose chain recovers exactly the genuine normalized collapsed chain. -/
theorem cylinderCoverCollapsedRoseChain_inclusion c :
    chain1 (strictSubposetIncl _)
      (cylinderCoverCollapsedRoseChain w f hf c) =
        normalizedStrictChain1 _ (cylinderCoverCollapse_monotone w hf) c := by
  apply Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onE_injective _)
  intro e he
  have hs := cylinderCoverCollapsedChain_support_rose w f hf c e he
  exact ⟨⟨(⟨e.val.1, hs.1⟩, ⟨e.val.2, hs.2⟩), e.property⟩, Subtype.ext rfl⟩

/-- The actual surviving generator-incidence coordinates of a collapsed cylinder chain. -/
def cylinderCoverCollapsedGeneratorCoordinates :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ]
      roseCoverGeneratorEdges _
        (cylinderCoverRoseEnd_isPosetCover w f hf) →₀ ℤ :=
  (roseCoverGeneratorCoordinates _
    _).comp
      (cylinderCoverCollapsedRoseChain w f hf)

/-- For genuine one-cycles the collapsed chain vanishes exactly when its actual generator coordinates vanish. -/
theorem cylinderCoverCollapsedChain_eq_zero_iff_coordinates (c : StrictOrdEdge P →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf) c = 0 ↔
      cylinderCoverCollapsedGeneratorCoordinates w f hf c = 0 := by
  have hi := cylinderCoverCollapsedRoseChain_inclusion w f hf c
  exact (by
    constructor
    · intro h
      apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective _)
      aesop
    aesop : _ ↔ _).trans (roseCover_cycle_eq_zero_iff_coordinates _
    _ _
      (by
        apply Finsupp.mapDomain_injective  Subtype.val_injective
        change chain0 (strictSubposetIncl _)
          _ = _
        erw [← bdry1_chain1, cylinderCoverCollapsedRoseChain_inclusion,
          bdry1_normalizedStrictChain1, hc, Finsupp.mapDomain_zero]))

end FiniteChains.PresModel

end
namespace FiniteChains.PresModel
open Comb
section
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J)
  (f : P → CylBase w) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = cylOuter (aHom w) x.val)

/-- The actual collapsed attaching-circle vertices in the actual rose preimage. -/
def cylinderCoverCollapsedCircle (x : RelatorCircle w j) : cylinderCoverRoseSet w f :=
  ⟨cylinderCoverCollapse w hf _, cylinderCoverCollapse_mem_rose w f hf (m x)⟩

include hp in
/-- Actual collapse projects to the actual letter attaching map. -/
theorem cylinderCoverCollapsedCircle_projection x :
    cylinderCoverRoseEnd w f (cylinderCoverCollapsedCircle w j f hf m x) = aFun w x.val := by
  have h := cylinderCoverRoseEnd_projection w f (cylinderCoverCollapsedCircle w j f hf m x)
  erw [cylinderCoverCollapse_projection w hf _, hp x] at h
  exact Sum.inl.inj h

include hm hp in
/-- The actual collapsed circle map is strict because its actual attaching projection is strict. -/
theorem cylinderCoverCollapsedCircle_strictMono :
    StrictMono (cylinderCoverCollapsedCircle w j f hf m) := by
  intro x y h
  apply lt_of_le_of_ne ((cylinderCoverCollapse_monotone w hf) (hm h).le)
  intro he
  have hp' := congrArg (cylinderCoverRoseEnd w f) (Subtype.ext he : cylinderCoverCollapsedCircle w j f hf m x = cylinderCoverCollapsedCircle w j f hf m y)
  erw [cylinderCoverCollapsedCircle_projection w j f hf m hp,
    cylinderCoverCollapsedCircle_projection w j f hf m hp] at hp'
  exact (relatorCircleAttaching_strictMono w j h).ne hp'

include hm hp in
/-- The actual linear rose pullback equals the actual collapsed circle chain map. -/
theorem cylinderCoverCollapsedCircle_chain
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) :
    cylinderCoverCollapsedRoseChain w f hf (chain1 (strictOrderCxMap m hm) c) =
      chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c := by
  apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective _)
  exact (cylinderCoverCollapsedRoseChain_inclusion w f hf _).trans
    (by
      classical
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp_all
      | single e n =>
        change Finsupp.mapDomain (strictSubposetIncl _).onE
          (Finsupp.mapDomain (strictOrderCxMap _
            _).onE (Finsupp.single e n)) =
          normalizedStrictChain1 _ _ (Finsupp.mapDomain (strictOrderCxMap m hm).onE (Finsupp.single e n))
        erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          normalizedStrictChain1_single]
        change Finsupp.single _ n = n • normalizeOrdEdge
          ⟨(cylinderCoverCollapse w hf (m e.val.1), cylinderCoverCollapse w hf (m e.val.2)), _⟩
        simp  [normalizeOrdEdge, dif_neg (fun he => (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp e.property).ne
            (Subtype.ext he) : cylinderCoverCollapse w hf _ ≠ cylinderCoverCollapse w hf _)]
        rfl : chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
      (chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c) =
      normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
        (chain1 (strictOrderCxMap m hm) c)).symm

end
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J)
  (f : P → CylBase w) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = cylOuter (aHom w) x.val)

/-- The actual collapsed midpoint associated to a valid letter of the lifted attaching circle. -/
def cylinderCoverCollapsedLetterMidpoint k :=
  roseCoverLetterMidpoint w j _
    _
    (cylinderCoverCollapsedCircle_projection w j f hf m hp) k _[k.val]
      (List.getElem?_eq_getElem k.isLt)

/-- Actual collapsed attaching coefficients are the signed sum of actual lifted letter incidences. -/
theorem cylinderCoverCollapsedCircle_coordinates :
    cylinderCoverCollapsedGeneratorCoordinates w f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if (w j)[k.val].2 then 1 else -1) •
          Finsupp.single (roseCoverMidpointEdge _
            _
            (cylinderCoverCollapsedLetterMidpoint w j f hf m hp k)) 1 := by
  classical
  change roseCoverGeneratorCoordinates _
    _
      _ = _
  rw [cylinderCoverCollapsedCircle_chain w j f hf m hm hp]
  apply roseCoverFundamentalChain_coordinates

end FiniteChains.PresModel
namespace FiniteChains.Davis
open RACG Mirror Comb
/-! Explicit cone-edge fans for the actual cut-surface inclusion. -/
variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- The explicit positive-corner fan on a finite surface edge chain. -/
def surfaceCornerFan :
    ((orderCx (NeSpx A)).E →₀ ℤ) →ₗ[ℤ] (orderCx (QCube A)).F →₀ ℤ :=
  coneEdgeChain _ (surfaceFullCube_monotone A)
    _ (positiveCorner_le_surface A)

/-! The actual link poset of the restored positive corner. -/
theorem positiveCorner_le_iff c :
    positiveCorner A ≤ c ↔ c.sgn = 0 := by
  constructor
  · intro h
    funext v
    by_cases hv : v ∈ c.spx
    · exact c.sgn_eq_zero v hv
    · exact (h.2 v hv).symm
  · intro h
    exact ⟨Finset.empty_subset _, fun v _ => by aesop⟩

theorem positiveCorner_lt_iff c :
    positiveCorner A < c ↔ c.spx.Nonempty ∧ c.sgn = 0 := by
  rw [lt_iff_le_and_ne, positiveCorner_le_iff]
  constructor
  · intro hh
    refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_, hh.1⟩
    intro he
    apply hh.2
    symm
    apply QCube.ext' he
    aesop
  grind [positiveCorner]

/-- The strict upper interval of the actual restored corner is precisely the surface
simplex poset, with its actual face order. -/
def positiveCornerLinkEquiv : Set.Ioi (positiveCorner A) ≃o NeSpx A where
  toFun c := ⟨c.1.spx, (positiveCorner_lt_iff A c.1).mp c.2 |>.1, c.1.isSimplex⟩
  invFun σ := ⟨surfaceFullCube A σ, (positiveCorner_lt_iff A _).mpr ⟨σ.2.1, rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    apply QCube.ext' (by rfl)
    intro v _
    exact (congrFun ((positiveCorner_lt_iff A c.1).mp c.2).2 v).symm
  right_inv σ := rfl
  map_rel_iff' := by
    intro c d
    change c.1.spx ⊆ d.1.spx ↔ c.1 ≤ d.1
    constructor
    · intro h
      refine ⟨h, ?_⟩
      grind [positiveCorner_lt_iff]
    · exact fun h => h.1

/-! Actual surface chains extracted from the restored positive corner. -/
def cornerSurfaceMap : Hom (orderCx (Set.Ioi (positiveCorner A)))
    (orderCx (NeSpx A)) :=
  orderCxMap (positiveCornerLinkEquiv A) (positiveCornerLinkEquiv A).monotone

def cornerSurfaceChain2 :
    ((orderCx (QCube A)).F →₀ ℤ) →ₗ[ℤ] (orderCx (NeSpx A)).E →₀ ℤ :=
  (chain1 (cornerSurfaceMap A)).comp (cornerChain2 _)

def cornerSurfaceChain3 :
    (OrdTet (QCube A) →₀ ℤ) →ₗ[ℤ] (orderCx (NeSpx A)).F →₀ ℤ :=
  (chain2 (cornerSurfaceMap A)).comp (cornerChain3 _)

/-- The extracted corner of a full-cube three-boundary is an actual surface boundary. -/
theorem cornerSurfaceChain2_ordBoundary3 (c : OrdTet (QCube A) →₀ ℤ) :
    cornerSurfaceChain2 A (ordBoundary3 c) =
      -Comb.bdry2 (orderCx (NeSpx A)) (cornerSurfaceChain3 A c) := by
  change chain1 _ (cornerChain2 _ _) = _
  rw [cornerChain2_ordBoundary3 _ (fun v hv => (by
    constructor
    · intro h
      apply QCube.ext'
      · exact Finset.Subset.antisymm h.1 (Finset.empty_subset _)
      · exact h.2
    grind : v ≤ positiveCorner A ↔ v = positiveCorner A).mp hv), map_neg, cornerSurfaceChain3, LinearMap.comp_apply, bdry2_chain2]

/-- Extracting the explicit cone fan recovers exactly its input surface edge chain. -/
theorem cornerSurfaceChain2_surfaceCornerFan c :
    cornerSurfaceChain2 A (surfaceCornerFan A c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single e n =>
      have hlt : positiveCorner A < surfaceFullCube A e.1.1 :=
        (positiveCorner_lt_iff A _).mpr ⟨e.1.1.2.1, rfl⟩
      rw [surfaceCornerFan, coneEdgeChain, Finsupp.linearCombination_single, map_smul]
      change n • chain1 _
        (cornerChain2 _
          _) = _
      simp_all [cornerChain2, surfaceFullCube, coneEdgeTriangle, cornerTriangleEdge, chain1, cornerSurfaceMap, orderCxMap, positiveCornerLinkEquiv, posQCube]

end FiniteChains.Davis
section
end
