module

public import RequestProject.PresUniversalReadingPrefix
public import RequestProject.OrderNerveCellularSingularChains
public import RequestProject.OrderNerveFiniteCoordinates
public import RequestProject.UniversalOrderChainBridge
public import RequestProject.PresPosetConnected
public import RequestProject.SurfaceFullCubeConeChains

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)

/-- Actual lifted relators are indexed by their apex reading and actual relator label. -/
def presUniversalRelatorGroupEquiv :
    PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) ≃ PresGroup ρ × J where
  toFun p := ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1, p.val.2)
  invFun q :=
    let p := (presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w q.2)).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((presUniversalFibreGroupEquiv ρ w hw hpos _).symm_apply_apply
          ⟨p.val.1, p.property⟩)
    · rfl
  right_inv q := by
    apply Prod.ext
    · exact (presUniversalFibreGroupEquiv ρ w hw hpos _).apply_symm_apply q.1
    · rfl

/-- Finite actual relator coefficients expressed in actual presentation-group coordinates. -/
def presUniversalRelatorGroupChainEquiv :
    (PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) ≃ₗ[ℤ]
      (PresGroup ρ × J →₀ ℤ) :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalRelatorGroupEquiv ρ w hw hpos)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)

def presCoverCircleInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : P :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).val

theorem presCoverCircleInclusion_strictMono (p : PresCoverRelator w f) :
    StrictMono (presCoverCircleInclusion w f hf p) :=
  fun _ _ h => (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.strictMono h

theorem presCoverCircleInclusion_injective (p : PresCoverRelator w f) :
    Function.Injective (presCoverCircleInclusion w f hf p) := fun x y h => (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.injective (Subtype.ext h)

theorem presCoverCircleInclusion_lt_apex (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : presCoverCircleInclusion w f hf p x < p.1.1 :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).property

/-- The genuine finite triangle fan at an actual lifted relator apex. -/
def presCoverRelatorFan (p : PresCoverRelator w f) : StrictOrdTri P →₀ ℤ :=
  strictTopConeEdgeChain (presCoverCircleInclusion w f hf p)
    (presCoverCircleInclusion_strictMono w f hf p) p.1.1
    (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverRelatorFan_boundary (p : PresCoverRelator w f) :
    Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) =
      chain1 (strictOrderCxMap (presCoverCircleInclusion w f hf p)
        (presCoverCircleInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2) :=
  strictTopConeEdgeChain_cycle_boundary _ _ _ _ _
    (relatorCircleFundamentalChain_cycle w p.1.2)

theorem presCoverRelatorFan_first (hpos : ∀ j, 0 < (w j).length)
    (p : PresCoverRelator w f) :
    presCoverRelatorFan w f hf p (presCoverRelatorTriangle w f hf hpos p) = 1 := by
  erw [presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  exact (Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective _
      _ p.1.1
      _ (presCoverCircleInclusion_injective w f hf p))
    _
    _).trans (relatorCircleFundamentalChain_edge0 w p.1.2 _)

/-- A genuine lifted fan has precisely the corresponding single relator coordinate. -/
theorem presCoverRelatorChain_fan (hpos : ∀ j, 0 < (w j).length)
    (p : PresCoverRelator w f) :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFan w f hf p) = Finsupp.single p 1 := by
  classical
  ext q
  by_cases h : q = p
  · subst q
    erw [presCoverRelatorFan_first]
    simp
  · have hz := strictTopConeEdgeChain_eq_zero_off_top _
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)
      (presCoverRelatorTriangle w f hf hpos q) (by
      intro he
      apply h
      apply Subtype.ext
      apply Prod.ext he
      apply Sum.inr_injective
      exact q.2.symm.trans ((congrArg f he).trans p.2))
    aesop

/-- A genuine integer-linear realization of finite lifted-relator chains by actual cone fans. -/
def presCoverRelatorFanChain :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ] (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (presCoverRelatorFan w f hf)

/-- Actual finite cone-fan realization is a section of actual relator coordinates. -/
theorem presCoverRelatorChain_fanChain (hpos : ∀ j, 0 < (w j).length)
    (c : PresCoverRelator w f →₀ ℤ) :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFanChain w f hf c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single p n =>
    erw [Finsupp.linearCombination_single, map_smul,
      presCoverRelatorChain_fan]
    simp

theorem presCoverRelatorFan_circle (p : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 (presCoverRelatorFan w f hf p) =
      relatorCircleFundamentalChain w p.1.2 := by
  classical
  ext e
  let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he : (presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE (E.symm e) = e :=
    E.apply_symm_apply e
  have hc := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2
    (presCoverRelatorFan w f hf p) (E.symm e)
  erw [he] at hc
  erw [hc]
  erw [presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective _
      _ p.1.1
      _ (presCoverCircleInclusion_injective w f hf p))
    _ e

/-- Every finite sum of genuine relator fans has its prescribed actual circle link. -/
theorem presCoverRelatorFanChain_circle (c : PresCoverRelator w f →₀ ℤ)
    (q : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf c) =
      c q • relatorCircleFundamentalChain w q.1.2 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => aesop
  | add c d hc hd =>
    erw [(by
      simp  [presCoverConeCircleChain] : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2
        _ =
        presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf c) +
        presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf d)), hc, hd, add_smul]
  | single p n =>
    erw [Finsupp.linearCombination_single]
    erw [(by
      simp  [presCoverConeCircleChain] : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2
        _ =
        n • presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p))]
    by_cases h : p = q
    · simp_all [presCoverRelatorFan_circle]
    · erw [(by
      ext e
      let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf q.1.1 q.1.2 q.2)
      have he : (presCoverConeCircleHom w f hf q.1.1 q.1.2 q.2).onE (E.symm e) = e :=
        E.apply_symm_apply e
      have hc := presCoverConeCircleChain_apply w f hf q.1.1 q.1.2 q.2
        (presCoverRelatorFan w f hf p) (E.symm e)
      erw [he] at hc
      erw [hc]
      exact strictTopConeEdgeChain_eq_zero_off_top _
        _ p.1.1
        _ _
        _ (by
        intro he
        apply (Ne.symm h)
        apply Subtype.ext
        apply Prod.ext he
        apply Sum.inr_injective
        exact q.2.symm.trans ((congrArg f he).trans p.2)) : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p) = 0)]
      simp_all

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- Subtracting the explicit fan realization of its coordinates leaves a genuine
finite chain entirely in the cylinder preimage. -/
theorem presCover_cycle_minus_fans_cylinder_support (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∀ t ∈ (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)).support,
      f t.1.2.2 ∈ coneAdjBaseSet (S := circSet w) := by
  intro t ht
  by_contra hn
  cases hft : f t.1.2.2 with
  | inl x => exact hn ⟨x, hft.symm⟩
  | inr j =>
    let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    have he := congrArg
      (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
      (by
        rw [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle]
        exact relatorCircle_cycle_eq_smul_fundamental w p.1.2 _
          (presCoverConeCircleChain_cycle w f hf p.1.1 p.1.2 p.2 c hc) _ : presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
        (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)))
    erw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
    have hz : (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) t = 0 := sub_eq_zero.mpr he
    grind

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

/-- The actual cylinder collapse kills the boundary of every genuine finite triangle chain. -/
theorem cylinderCover_collapse_boundary_zero {f : P → CylBase w}
    (hf : IsPosetCover f) (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
      (Comb.bdry2 (strictOrderCx P) c) = 0 := by
  erw [← bdry2_normalizedStrictChain2, cylinderCover_normalized_collapse_zero, map_zero]

variable (f : P → PresPos w) (hf : IsPosetCover f)

/-- The genuine collapse on the actual cylinder preimage in a presentation cover. -/
def presCoverCylinderCollapse :
    {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →
      {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
  cylinderCoverCollapse w (coneAdjCoverBaseEnd_isPosetCover f hf)

theorem presCoverCylinderCollapse_monotone : Monotone (presCoverCylinderCollapse w f hf) :=
  cylinderCoverCollapse_monotone w _

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)

/-- Each actual lifted attaching circle lies in the actual cylinder preimage. -/
def presCoverCircleCylinderInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
  ⟨presCoverCircleInclusion w f hf p x,
    ⟨Sum.inr x.val, (presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2 x).symm⟩⟩

theorem presCoverCircleCylinderInclusion_strictMono (p : PresCoverRelator w f) :
    StrictMono (presCoverCircleCylinderInclusion w f hf p) :=
  fun _ _ h => presCoverCircleInclusion_strictMono w f hf p h

/-- The actual attaching-circle boundary as a genuine chain in the cylinder preimage. -/
def presCoverCylinderRelatorBoundary (p : PresCoverRelator w f) :
    StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ :=
  chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverCylinderRelatorBoundary_inclusion (p : PresCoverRelator w f) :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundary w f hf p) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) := by
  erw [presCoverRelatorFan_boundary]
  change Finsupp.mapDomain _
    _ = _
  erw [← Finsupp.mapDomain_comp]
  rfl

/-- The actual attaching-boundary map on genuine finite lifted-relator chains. -/
def presCoverCylinderRelatorBoundaryChain :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :=
  Finsupp.linearCombination ℤ (presCoverCylinderRelatorBoundary w f hf)

theorem presCoverCylinderRelatorBoundaryChain_inclusion (c : PresCoverRelator w f →₀ ℤ) :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundaryChain w f hf c) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFanChain w f hf c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single p n =>
    erw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single,
      map_smul, presCoverCylinderRelatorBoundary_inclusion, presCoverRelatorFanChain,
      Finsupp.linearCombination_single, map_smul]

/-- Actual cover two-cycle coordinates satisfy the actual collapsed attaching-boundary equation. -/
theorem presCover_cycle_collapsed_relator_boundary_zero
    (hpos : ∀ j, 0 < (w j).length) (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) = 0 := by
  obtain ⟨b, hb, hz⟩ := (by
    obtain ⟨d, _, hb⟩ := (by
      obtain ⟨d, hd⟩ := (by
        let S  := {p | f p ∈ coneAdjBaseSet }
        let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
        let d := Finsupp.comapDomain _ r
          (strictSubposetIncl_onF_injective S).injOn
        exact ⟨d, Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
          (fun t ht => (strictSubposetIncl_onF_range S t).mpr ((by
          intro t ht
          have hlast := presCover_cycle_minus_fans_cylinder_support w f hf hpos c hc t ht
          exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
            coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩ : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S) t ht))⟩ : ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
          Finsupp.mapDomain
            (fun t : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} =>
              ((strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF t :
                StrictOrdTri P)) d =
          c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c))
      exact ⟨d, hd, (bdry2_chain2
        (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet }) d).symm.trans (by
          simp_all)⟩ : ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
        chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d =
          c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) ∧
        chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
          (Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d) =
            -Comb.bdry2 (strictOrderCx P)
              (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)))
    refine ⟨-Comb.bdry2 (strictOrderCx _) d,
      ?_, ?_⟩
    · simp_all
    · have hz := cylinderCover_collapse_boundary_zero w
        (coneAdjCoverBaseEnd_isPosetCover f hf) d
      aesop : ∃ b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b =
        Comb.bdry2 (strictOrderCx P)
          (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) ∧
      normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
        (presCoverCylinderCollapse_monotone w f hf) b = 0)
  have he  :=
    Finsupp.mapDomain_injective
      (strictSubposetIncl_onE_injective {p : P | _})
      ((presCoverCylinderRelatorBoundaryChain_inclusion w f hf _).trans hb.symm)
  grind

theorem presCoverCylinderRelatorBoundary_cycle (p : PresCoverRelator w f) :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundary w f hf p) = 0 := by
  erw [bdry1_chain1, relatorCircleFundamentalChain_cycle, map_zero]

theorem presCoverCylinderRelatorBoundaryChain_cycle (c : PresCoverRelator w f →₀ ℤ) :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single p n =>
    erw [Finsupp.linearCombination_single,
      map_smul, presCoverCylinderRelatorBoundary_cycle, smul_zero]

/-- Actual cylinder triangle chains have zero genuine relator coordinates. -/
theorem presCoverRelatorChain_cylinder_zero (hpos : ∀ j, 0 < (w j).length)
    (c : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :
    presCoverRelatorChain w f hf hpos
      (chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => erw [map_add, map_add, hc, hd, add_zero]
  | single t n =>
    ext p
    erw [presCoverRelatorChain_apply]
    have hn : (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet }).onF t ≠
        presCoverRelatorTriangle w f hf hpos p := by
      intro he
      have hp := t.1.2.2.property
      erw [(congrArg (fun r  => f r.1.2.2) he), p.2] at hp
      simp_all [coneAdjBaseSet, ConeAdj.inc, apexOf, ConeAdj.apex]
    simp_all

/-- Actual collapsed-boundary cycles are realized by genuine finite cover two-cycles. -/
theorem exists_presCover_cycle_of_collapsed_relator_boundary
    (hpos : ∀ j, 0 < (w j).length) (c : PresCoverRelator w f →₀ ℤ)
    (hc : normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0) :
    ∃ z : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) z = 0 ∧
      presCoverRelatorChain w f hf hpos z = c := by
  obtain ⟨d, hd⟩ := (by
    obtain ⟨d, hd⟩ := strict_oneCycle_comparable_boundary id (presCoverCylinderCollapse w f hf)
      monotone_id (presCoverCylinderCollapse_monotone w f hf)
      ((coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
        (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)))
      (presCoverCylinderRelatorBoundaryChain w f hf c)
      (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)
    erw [hc, normalizedStrictChain1_id, zero_sub] at hd
    exact ⟨-d, by erw [map_neg, hd, neg_neg]⟩ : ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d =
        presCoverCylinderRelatorBoundaryChain w f hf c)
  let I := strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet }
  let L : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet } → StrictOrdTri P :=
    fun t => ⟨(t.1.1.val, t.1.2.1.val, t.1.2.2.val), t.2⟩
  let u : StrictOrdTri P →₀ ℤ := Finsupp.mapDomain L d
  have hb : Comb.bdry2 _ u =
      Comb.bdry2 (strictOrderCx P) _ :=
    (bdry2_chain2 I d).trans ((congrArg _ hd).trans
      (presCoverCylinderRelatorBoundaryChain_inclusion w f hf c))
  refine ⟨presCoverRelatorFanChain w f hf c - u, ?_, ?_⟩
  · simp_all
  · erw [map_sub, presCoverRelatorChain_fanChain, (presCoverRelatorChain_cylinder_zero w f hf hpos d), sub_zero]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- The genuine collapsed attaching-boundary linear map on actual finite lifted relators. -/
def presCoverCollapsedRelatorBoundary :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :=
  (normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
    (presCoverCylinderCollapse_monotone w f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Actual genuine two-cycle coordinates take values in the proved collapsed-boundary kernel. -/
def presCoverCycleRelatorKernelMap :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) →ₗ[ℤ]
      LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf) :=
  (presCoverCycleRelatorLinear w f hf hpos).codRestrict
    (LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf))
    (fun c => LinearMap.mem_ker.mpr
      (presCover_cycle_collapsed_relator_boundary_zero w f hf hpos c.val
        (LinearMap.mem_ker.mp c.property)))

/-- Genuine presentation-cover two-cycles are linearly equivalent to the kernel of
its actual collapsed attaching-boundary map, with no assumed comparison premise. -/
def presCoverCycleRelatorKernelEquiv :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) ≃ₗ[ℤ]
      LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf) :=
  LinearEquiv.ofBijective (presCoverCycleRelatorKernelMap w f hf hpos)
    ⟨by
      intro c d he
      apply presCoverCycleRelatorLinear_injective w f hf hpos
      exact congrArg Subtype.val he,
      by
        intro c
        obtain ⟨z, hz, he⟩ := exists_presCover_cycle_of_collapsed_relator_boundary w f hf hpos c.val     (LinearMap.mem_ker.mp c.property) <;> aesop⟩

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)

/-- Actual generator-incidence coefficients of the genuine collapsed attaching-boundary map. -/
def presCoverRelatorGeneratorBoundary :=
  (cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Vanishing of the genuine collapsed relator boundary is equivalent to its actual generator equation. -/
theorem presCoverCollapsedRelatorBoundary_eq_zero_iff_generator
    (c : PresCoverRelator w f →₀ ℤ) :
    presCoverCollapsedRelatorBoundary w f hf c = 0 ↔
      presCoverRelatorGeneratorBoundary w f hf c = 0 :=
  cylinderCoverCollapsedChain_eq_zero_iff_coordinates w _
    _ _
      (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)

/-- Genuine presentation-cover two-cycles are equivalent to the actual generator-boundary kernel. -/
def presCoverCycleRelatorGeneratorKernelEquiv (hpos : ∀ j, 0 < (w j).length) :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) ≃ₗ[ℤ]
      LinearMap.ker (presCoverRelatorGeneratorBoundary w f hf) :=
  (presCoverCycleRelatorKernelEquiv w f hf hpos).trans
    (LinearEquiv.ofEq _ _ (by
      ext c
      exact presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w f hf c))

/-- The genuine cylinder projection of a lifted attaching circle is the actual outer circle. -/
theorem presCoverCircleCylinderInclusion_projection (p : PresCoverRelator w f)
    (x : RelatorCircle w p.val.2) :
    coneAdjCoverBaseEnd f (presCoverCircleCylinderInclusion w f hf p x) =
      cylOuter (aHom w) x.val := by
  apply Sum.inl.inj
  exact (coneAdjCoverBaseEnd_spec f _).trans
    (presCoverConeCircleOrderIso_symm_projection w f hf p.val.1 p.val.2 p.property x)

/-- Actual collapsed lifted-letter midpoints for a genuine lifted relator. -/
def presCoverRelatorLetterMidpoint (p : PresCoverRelator w f)
    (k : Fin (w p.val.2).length) :=
  cylinderCoverCollapsedLetterMidpoint w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
      (presCoverCircleCylinderInclusion_projection w f hf p) k

/-- The actual relator generator-boundary column is its signed actual lifted-letter sum. -/
theorem presCoverRelatorGeneratorBoundary_single (p : PresCoverRelator w f) :
    presCoverRelatorGeneratorBoundary w f hf (Finsupp.single p 1) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single (roseCoverMidpointEdge
            (cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f))
            (cylinderCoverRoseEnd_isPosetCover w (coneAdjCoverBaseEnd f)
              (coneAdjCoverBaseEnd_isPosetCover f hf))
            (presCoverRelatorLetterMidpoint w f hf p k)) 1 := by
  classical
  change cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (Finsupp.single p 1)) = _
  rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single, one_smul]
  exact cylinderCoverCollapsedCircle_coordinates w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)
    (presCoverCircleCylinderInclusion_projection w f hf p)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
/-! Cone-coordinate reduction for chains whose boundary lies in the cylinder.
This is a relative statement: the chain itself need not be a cycle. -/
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- Relative fillings recover exactly the collapsed attaching boundary of their
actual relator coefficients. -/
theorem presCover_relative_collapsed_boundary
    (c : StrictOrdTri P →₀ ℤ)
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf) b =
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  obtain ⟨d, hd⟩ := (by
    let S  := {p | f p ∈ coneAdjBaseSet }
    let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
    exact ⟨_, Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
      (fun t ht => (strictSubposetIncl_onF_range S t).mpr ((by
      intro t ht
      have hlast : t.1.2.2 ∈ S := by
        by_contra hn
        cases hft : f t.1.2.2 with
        | inl x => exact hn ⟨x, hft.symm⟩
        | inr j =>
          let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
          let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
            ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
          have he := congrArg
            (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
            (by
              rw [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle]
              exact relatorCircle_cycle_eq_smul_fundamental w p.1.2 _
                (by
                  have hr : strictRayChain p.1.1
                      (chain1 (strictSubposetIncl {q : P | _}) b) = 0 := by
                    classical
                    clear hb
                    induction b using Finsupp.induction_linear with
                    | zero => simp
                    | add b d hb hd => simp_all
                    | single e n =>
                      have hn : e.1.2.val ≠ p.1.1 := by
                        intro he
                        have hm := e.1.2.property
                        erw [he, p.2] at hm
                        rcases hm with ⟨a, ha⟩
                        cases ha
                      simp_all [chain1, strictSubposetIncl, strictOrderCxMap, strictRayChain, strictRayEdge]
                  erw [bdry1_chain1, ← strictTopLink_boundary p.1.1
                    (presCover_apex_maximal w f hf p.1.1 p.1.2 p.2), hb, hr, map_zero]) _ : presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
        presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
          (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)))
          erw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
          exact (Finsupp.mem_support_iff.mp ht) (sub_eq_zero.mpr he)
      exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
        coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩ : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S) t ht))⟩ : ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d =
        c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c))
  have hz := cylinderCover_collapse_boundary_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) d
  rw [(by
    apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective
      {p : P | f p ∈ coneAdjBaseSet })
    change _ =
      chain1 _ _
    calc
      _ = _ :=
        (bdry2_chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet }) d).symm
      _ = _ := by
        rw [hd, map_sub, hb, map_sub, presCoverCylinderRelatorBoundaryChain_inclusion] : Comb.bdry2 (strictOrderCx _) d =
      b - presCoverCylinderRelatorBoundaryChain w f hf _), map_sub] at hz
  exact sub_eq_zero.mp hz

end FiniteChains.PresModel
namespace FiniteChains.PresModel.PresCocycleCover
open Comb
variable {α J G : Type u} [Group G] (w : J → List (α × Bool))
  (gen : α → G) (hrel : ∀ j, wordVal gen (w j) = 1)

abbrev Coc := presCoc w gen hrel
abbrev Space := (Coc w gen hrel).Cover
abbrev projection : Space w gen hrel → PresPos w := OrdCocycle.Cover.point
abbrev covering : IsPosetCover (projection w gen hrel) :=
  (Coc w gen hrel).coverProjection_isPosetCover
abbrev Cylinder := {p : Space w gen hrel //
  projection w gen hrel p ∈ coneAdjBaseSet (S := circSet w)}
abbrev cylinderProjection := coneAdjCoverBaseEnd (projection w gen hrel)
abbrev cylinderCovering := coneAdjCoverBaseEnd_isPosetCover
  (projection w gen hrel) (covering w gen hrel)
abbrev RoseSpace := cylinderCoverRoseSet w (cylinderProjection w gen hrel)
abbrev roseProjection := cylinderCoverRoseEnd w (cylinderProjection w gen hrel)
abbrev roseCovering := cylinderCoverRoseEnd_isPosetCover w
  (cylinderProjection w gen hrel) (cylinderCovering w gen hrel)

/-- An actual lifted relator is exactly an apex sheet together with a relator label. -/
def relatorEquiv : PresCoverRelator w (projection w gen hrel) ≃ G × J where
  toFun p := (p.val.1.sheet, p.val.2)
  invFun p := ⟨(⟨apexOf w p.2, p.1⟩, p.2), rfl⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    cases p with
    | mk p hp => cases p with
      | mk v j => cases v <;> grind
  right_inv _ := rfl

def roseFibreEquiv (x : Rose α) :
    {p : RoseSpace w gen hrel // roseProjection w gen hrel p = x} ≃ G :=
  (presCoverRoseFibreEquiv w (projection w gen hrel) x).trans
    ((Coc w gen hrel).coverFibreEquiv (iRose w x))

/-- The sheet of an actual lifted midpoint is the initial sheet of its positive generator. -/
def midpointEquiv : roseCoverMidpoints (roseProjection w gen hrel) ≃ G × α where
  toFun p := (roseFibreEquiv w gen hrel (Rose.mid p.val.2) ⟨p.val.1, p.property⟩, p.val.2)
  invFun p := ⟨(((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).val, p.2),
    ((roseFibreEquiv w gen hrel (Rose.mid p.2)).symm p.1).property⟩
  left_inv p := by
    aesop
  right_inv p := by
    rfl

def generatorEquiv :
    roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel) ≃ G × α :=
  (roseCoverMidpointEdgeEquiv (roseProjection w gen hrel)
    (roseCovering w gen hrel)).symm.trans (midpointEquiv w gen hrel)

theorem generatorEquiv_midpoint (p : roseCoverMidpoints (roseProjection w gen hrel)) :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel) p) =
        (p.val.1.val.val.sheet, p.val.2) := by
  change midpointEquiv w gen hrel
    ((roseCoverMidpointEdgeEquiv _ _).symm ((roseCoverMidpointEdgeEquiv _ _) p)) = _
  aesop

/-- The genuine lifted cylinder collapse preserves the cocycle sheet. -/
theorem cylinderCollapse_sheet (p : Cylinder w gen hrel) :
    (cylinderCoverCollapse w (cylinderCovering w gen hrel) p).val.sheet = p.val.sheet := by
  let r := cylinderCoverCollapse w (cylinderCovering w gen hrel) p
  have hle : p ≤ r := (cylinderCovering w gen hrel).le_upTransform
    _ _ p
  have he := hle.2
  have hp := coneAdjCoverBaseEnd_spec _ p
  have hr := coneAdjCoverBaseEnd_spec _ r
  change ConeAdj.inc (cylinderProjection w gen hrel p) = p.val.point at hp
  change ConeAdj.inc (cylinderProjection w gen hrel r) = r.val.point at hr
  have hr2 : cylinderProjection w gen hrel r =
      cylCollapse _ (cylinderProjection w gen hrel p) :=
    cylinderCoverCollapse_projection w _ p
  rw [← hp, ← hr, hr2] at he
  change p.val.sheet * roseVal gen
    _
    _ =
      r.val.sheet at he
  simpa  [cylCollapse, cylRetr, cylIn] using he.symm

/-- The actual cone trivialisation determines every lifted circle sheet. -/
theorem circleInclusion_sheet (p : PresCoverRelator w (projection w gen hrel))
    (x : RelatorCircle w p.val.2) :
    (presCoverCircleInclusion w (projection w gen hrel) (covering w gen hrel) p x).sheet =
      p.val.1.sheet * (trivFun w gen p.val.2 (cylOuter (aHom w) x.val))⁻¹ := by
  have he := ((presCoverCircleInclusion_lt_apex w _
    (covering w gen hrel) p x).le).2
  have hx := presCoverConeCircleOrderIso_symm_projection w _
    (covering w gen hrel) p.val.1 p.val.2 p.property x
  change (presCoverCircleInclusion w _ _ p x).point =
    iCirc w x.val at hx
  have hp : p.val.1.point = apexOf w p.val.2 := p.property
  rw [hx, hp] at he
  change _ * trivFun w gen p.val.2 (cylOuter _ x.val) = p.val.1.sheet at he
  rw [← he]
  simp

/-- Actual midpoint sheet equals the signed-letter Fox prefix, including inverse letters. -/
theorem relatorLetterMidpoint_sheet (p : PresCoverRelator w (projection w gen hrel))
    (k : Fin (w p.val.2).length) :
    generatorEquiv w gen hrel
      (roseCoverMidpointEdge (roseProjection w gen hrel) (roseCovering w gen hrel)
        (presCoverRelatorLetterMidpoint w (projection w gen hrel) (covering w gen hrel) p k)) =
      (p.val.1.sheet * prefixVal w gen p.val.2 k.val *
        (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹),
        ((w p.val.2)[k.val]).1) := by
  rw [generatorEquiv_midpoint]
  refine Prod.ext ?_ rfl
  change (cylinderCoverCollapse w (cylinderCovering w gen hrel)
    _).val.sheet = _
  rw [cylinderCollapse_sheet]
  change (presCoverCircleInclusion w _ (covering w gen hrel) p
    _).sheet = _
  rw [circleInclusion_sheet]
  have ha := aFun_pt_cedgL_of_get w (List.getElem?_eq_getElem k.isLt)
  change p.val.1.sheet *
    ((roseVal gen Rose.base (aFun w (TCirc.pt w p.val.2 k.val CPos.cedgL)))⁻¹ *
      (prefixVal w gen p.val.2 k.val)⁻¹)⁻¹ = _
  rw [ha]
  cases hb : ((w p.val.2)[k.val]).2 <;>
    simp [roseVal, mul_inv_rev, mul_assoc]

/-- All coordinate changes are linear equivalences of finitely supported chains. -/
def relatorCoordinates :
    (PresCoverRelator w (projection w gen hrel) →₀ ℤ) ≃ₗ[ℤ] ((G × J) →₀ ℤ) :=
  Finsupp.domLCongr (relatorEquiv w gen hrel)

def generatorCoordinates :
    (roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel) →₀ ℤ)
      ≃ₗ[ℤ] ((G × α) →₀ ℤ) := Finsupp.domLCongr (generatorEquiv w gen hrel)

theorem relatorCoordinates_single (p : PresCoverRelator w (projection w gen hrel)) (n : ℤ) :
    relatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (p.val.1.sheet, p.val.2) n :=
  Finsupp.domLCongr_single _ _ _

theorem generatorCoordinates_single
    (p : roseCoverGeneratorEdges (roseProjection w gen hrel) (roseCovering w gen hrel)) (n : ℤ) :
    generatorCoordinates w gen hrel (Finsupp.single p n) =
      Finsupp.single (generatorEquiv w gen hrel p) n :=
  Finsupp.domLCongr_single _ _ _

end FiniteChains.PresModel.PresCocycleCover
namespace FiniteChains.Davis
open RACG Mirror Comb
open scoped Classical
/-! The actual barycentric realization of a descended surface cover in the
original universal order cover. Pending final Lean verification. -/

variable {P Q G : Type u} [PartialOrder P] [PartialOrder Q] [Group G]
  (f : NeSpx (cmpRel P) → Q) (hf : Monotone f)
  (c : OrdCocycle Q G) (a : Q) (hc : IsConnected (orderCx Q))
  (hm : Function.Bijective (c.monodromy a))

def descendedSurfaceCocycle : OrdCocycle P G :=
  barycentricCocycle (c.comap f hf)

abbrev DescendedSurfaceCover := (descendedSurfaceCocycle f hf c).Cover

def descendedSurfaceProjection : DescendedSurfaceCover f hf c → P :=
  OrdCocycle.Cover.point

theorem descendedSurfaceProjection_isPosetCover :
    IsPosetCover (descendedSurfaceProjection f hf c) :=
  (descendedSurfaceCocycle f hf c).coverProjection_isPosetCover

def descendedSurfaceSimplex
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : NeSpx (cmpRel P) :=
  barycentricMap (descendedSurfaceProjection f hf c)
    (descendedSurfaceProjection_isPosetCover f hf c).mono σ

theorem descendedSurfaceSimplex_monotone : Monotone (descendedSurfaceSimplex f hf c) :=
  barycentricMap_monotone _ (descendedSurfaceProjection_isPosetCover f hf c).mono

theorem descendedSurfaceSimplex_top
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    (chainMax σ).point ∈ (descendedSurfaceSimplex f hf c σ).1 :=
  Finset.mem_image.mpr ⟨chainMax σ, chainMax_mem σ, rfl⟩

def barycentricCoverReading
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : G :=
  (chainMax σ).sheet * c.val (f (spx1 (chainMax σ).point))
    (f (descendedSurfaceSimplex f hf c σ))

/-- The top of each lifted simplex fixes the sheet of the whole flag. -/
def barycentricCoverRealization
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) : UOrder Q a :=
  c.pointReading a hc hm (f (descendedSurfaceSimplex f hf c σ))
    (barycentricCoverReading f hf c σ)

theorem barycentricCoverRealization_end
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    uOrderEnd (barycentricCoverRealization f hf c a hc hm σ) =
      f (descendedSurfaceSimplex f hf c σ) :=
  c.pointReading_end a hc hm _ _

theorem barycentricCoverRealization_read
    (σ : NeSpx (cmpRel (DescendedSurfaceCover f hf c))) :
    c.readVertex a (barycentricCoverRealization f hf c a hc hm σ) =
      barycentricCoverReading f hf c σ :=
  c.pointReading_read a hc hm _ _

theorem barycentricCoverRealization_monotone :
    Monotone (barycentricCoverRealization f hf c a hc hm) := by
  intro σ τ hστ
  have htop := chainMax_monotone hστ
  have hτ : _ ≤ descendedSurfaceSimplex f hf c τ :=
    descendedSurfaceSimplex_monotone f hf c hστ
  apply c.pointReading_le a hc hm (hf hτ)
  change (_ * _) *
      _ =
    _ * _
  calc
    _ = _ := by rw [mul_assoc, c.comp (hf (by
    intro p hp
    simp   at hp
    grind [descendedSurfaceSimplex_top])) (hf hτ)]
    _ = ((chainMax σ).sheet *
        (descendedSurfaceCocycle f hf c).val _ _) *
        c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)) := by
      rw [(by
    exact (barycentricCocycle_val _ htop.1).trans (edgeHop_read_via _ htop.1
    _ (hτ (descendedSurfaceSimplex_top f hf c σ)) (descendedSurfaceSimplex_top f hf c τ)) : (descendedSurfaceCocycle f hf c).val (chainMax σ).point (chainMax τ).point =
      c.val (f (spx1 (chainMax σ).point)) (f (descendedSurfaceSimplex f hf c τ)) *
        (c.val (f (spx1 (chainMax τ).point)) (f (descendedSurfaceSimplex f hf c τ)))⁻¹)]
      group
    _ = _ := by rw [htop.2]

end FiniteChains.Davis
namespace FiniteChains.Comb
section
/-! The actual upper link of a minimal vertex, including relative boundaries.

This is the bottom-vertex counterpart of `StrictTopLinkChains`.  In particular,
the two-chain need not be a cycle: its boundary only has to vanish on edges
starting at the selected vertex.
-/
variable {P : Type u} [PartialOrder P]

def StrictAbove (v : P) := {p : P // v < p}

instance (v : P) : PartialOrder (StrictAbove v) := Subtype.partialOrder _

def strictSourceRayEdge (v : P) (e : StrictOrdEdge P) :
    StrictAbove v →₀ ℤ := by
  classical
  exact if h : e.1.1 = v then Finsupp.single ⟨e.1.2, h ▸ e.2⟩ 1 else 0

def strictSourceRayChain (v : P) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictAbove v →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictSourceRayEdge v)

def strictBottomLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictAbove v) →₀ ℤ := by
  classical
  exact if h : t.1.1 = v then Finsupp.single
    ⟨(⟨t.1.2.1, h ▸ t.2.1⟩, ⟨t.1.2.2, h ▸ t.2.1.trans t.2.2⟩), t.2.2⟩ 1 else 0

def strictBottomLinkChain (v : P) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (StrictAbove v) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictBottomLinkTriangle v)

def strictBottomConeTriangle (v : P) (e : StrictOrdEdge (StrictAbove v)) :
    StrictOrdTri P :=
  ⟨(v, e.1.1.val, e.1.2.val), e.1.1.property, e.2⟩

theorem strictSourceRayChain_apply (v : P) (c : StrictOrdEdge P →₀ ℤ)
    (x : StrictAbove v) :
    strictSourceRayChain v c x = c ⟨(v, x.val), x.property⟩ := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    rcases x with ⟨x, hx⟩
    by_cases ha : a = v
    · subst a
      simp [strictSourceRayChain, strictSourceRayEdge, Finsupp.single_apply,
        StrictOrdEdge, StrictAbove, Subtype.mk.injEq, Prod.mk.injEq]
    · simp [strictSourceRayChain, strictSourceRayEdge, ha, StrictOrdEdge, StrictAbove]

/-- At a minimal vertex the extracted upper link has the negative source-ray
boundary.  This identity applies to every finite chain, including relative chains. -/
theorem strictBottomLink_boundary (v : P) (hm : ∀ p, p ≤ v → p = v)
    (c : StrictOrdTri P →₀ ℤ) :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) =
      -strictSourceRayChain v (bdry2 (strictOrderCx P) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, neg_add]
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.1 (he ▸ t.2.1.le)
      grind
    erw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.1 = v
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht, bdry1, strictOrderCx, smul_sub]
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht]

/-- Only source-edge boundary vanishing is used; no absolute cycle premise is
introduced when extracting the link of a relative two-chain. -/
theorem strictBottomLink_relative_cycle (v : P) (hm : ∀ p, p ≤ v → p = v)
    (c : StrictOrdTri P →₀ ℤ)
    (hc : ∀ e : StrictOrdEdge P, e.1.1 = v → bdry2 (strictOrderCx P) c e = 0) :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) = 0 := by
  erw [strictBottomLink_boundary v hm]
  have hz : strictSourceRayChain v (bdry2 (strictOrderCx P) c) = 0 := by
    ext x
    erw [strictSourceRayChain_apply]
    aesop
  simp_all

namespace IsPosetCover
variable {Q : Type u} [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

include hf in
theorem upperInterval_le_reflect {a b v : P} (ha : v ≤ a) (hb : v ≤ b)
    (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a _ h
  have hc  := hf.up_inj (ha.trans hac) hb hfc
  grind

def upperIntervalLift (v : P) (q : StrictAbove (f v)) :
    StrictAbove v := by
  let a := Classical.choose (hf.up v q.1 q.2.le)
  have hs : v ≤ a ∧ f a = q.1 := (Classical.choose_spec (hf.up v q.1 q.2.le)).1
  exact ⟨a, lt_of_le_of_ne hs.1 (by
    grind)⟩

theorem upperIntervalLift_projection (v : P) (q : StrictAbove (f v)) :
    f (hf.upperIntervalLift v q).1 = q.1 :=
  (Classical.choose_spec (hf.up v q.1 q.2.le)).1.2

/-- An actual cover identifies each upper link with the actual upper link in
the base.  Distinct pole lifts are not identified by this construction. -/
def upperIntervalOrderIso (v : P) :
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
  cases h
  exact OrderIso.refl _

theorem strictAboveCongr_val {a b : P} (h : a = b) (x : StrictAbove a) :
    (strictAboveCongr h x).val = x.val := by
  cases h
  rfl

end
end FiniteChains.Comb
namespace FiniteChains.Davis
open Comb Cell
section
/-! Pole coefficients in genuine covers of the polygon surface.

The coefficients here are indexed by actual lifts of the polygon centre.  No
augmentation, connected-cover premise, or faithfulness of a group receiver is
used.  The input is a relative two-chain: its boundary vanishes on edges over
the polygon centre, as it does when supported on the marked boundary graph.

This file extracts and reconstructs the part incident to the centre.  Extension
of this rigidity through the six flags of each inner triangle and through the
collar, and its transport from the attaching barycentric cover, remain separate
dependencies of the full B2 proof.
-/
variable {κ ι : Type u} {M : ℕ} [NeZero M]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)

abbrev PolygonPoleLink := StrictAbove (cC hc)

def polygonPoleRadius (p : Fin M) : PolygonPoleLink hc :=
  ⟨cR hc p, ctr_lt_rad hc p⟩

def polygonPoleTriangle (p : Fin M) : PolygonPoleLink hc :=
  ⟨cI hc p, ctr_lt_inn hc p⟩

def polygonPoleEdgePlus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc p, polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inl rfl))⟩

def polygonPoleEdgeMinus (p : Fin M) : StrictOrdEdge (PolygonPoleLink hc) :=
  ⟨(polygonPoleRadius hc (p + 1), polygonPoleTriangle hc p),
    (lt_inn_iff hc).2 (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- All edges of the actual upper link are the two radial incidences of an
actual inner triangle; no presentation of the link is assumed. -/
theorem polygonPoleLink_edge_cases (e : StrictOrdEdge (PolygonPoleLink hc)) :
    ∃ p : Fin M, e = polygonPoleEdgePlus hc p ∨ e = polygonPoleEdgeMinus hc p := by
  rcases e with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
  change toS vc ec hc a < toS vc ec hc b at hab
  obtain ⟨p, hp | hp⟩ := (ctr_lt_iff hc).mp ha
  · subst a
    rcases (rad_lt_iff hc).mp hab with hb' | hb'
    · aesop
    · subst b
      refine ⟨fpred p, Or.inr ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        simp  [polygonPoleEdgeMinus, polygonPoleRadius, cR, toS, fpred_add_one]
      · rfl
  · have hh := (lt_iff_plt hc).mp hab
    simp_all [plt]

@[simp] theorem polygonPoleRadius_eq_iff (p r : Fin M) :
    polygonPoleRadius hc p = polygonPoleRadius hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.rad.inj (congrArg (fun x  => x.val) h)
  grind

@[simp] theorem polygonPoleTriangle_eq_iff (p r : Fin M) :
    polygonPoleTriangle hc p = polygonPoleTriangle hc r ↔ p = r := by
  constructor
  · intro h
    exact Cell.inn.inj (congrArg (fun x  => x.val) h)
  grind

@[simp] theorem polygonPoleRadius_ne_triangle (p r : Fin M) :
    polygonPoleRadius hc p ≠ polygonPoleTriangle hc r := by
  intro he
  cases (congrArg Subtype.val he)

@[simp] theorem polygonPoleTriangle_ne_radius (p r : Fin M) :
    polygonPoleTriangle hc p ≠ polygonPoleRadius hc r :=
  (polygonPoleRadius_ne_triangle hc r p).symm

@[simp] theorem polygonPoleEdgePlus_eq_iff (p r : Fin M) :
    polygonPoleEdgePlus hc p = polygonPoleEdgePlus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e  => e.1.2) he)
  grind

@[simp] theorem polygonPoleEdgeMinus_eq_iff (p r : Fin M) :
    polygonPoleEdgeMinus hc p = polygonPoleEdgeMinus hc r ↔ p = r := by
  constructor
  · intro he
    exact (polygonPoleTriangle_eq_iff hc p r).mp
      (congrArg (fun e  => e.1.2) he)
  grind

theorem polygonPoleEdgePlus_ne_minus (hM : 2 ≤ M) (p r : Fin M) :
    polygonPoleEdgePlus hc p ≠ polygonPoleEdgeMinus hc r := by
  intro he
  have hpr  := (polygonPoleTriangle_eq_iff hc p r).mp
    (congrArg (fun e  => e.1.2) he)
  subst r
  exact fin_succ_ne_self hM p ((polygonPoleRadius_eq_iff hc p _).mp
    (congrArg (fun e  => e.1.1) he)).symm

/-- The two actual incidences at an inner-triangle vertex have their genuine
positive boundary signs. -/
theorem polygonPole_boundary_triangle (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) (p : Fin M) :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleTriangle hc p) =
      d (polygonPoleEdgePlus hc p) + d (polygonPoleEdgeMinus hc p) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- At a radius, the two actual incidences have their genuine negative signs. -/
theorem polygonPole_boundary_radius (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ) (p : Fin M) :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d (polygonPoleRadius hc (p + 1)) =
      -d (polygonPoleEdgePlus hc (p + 1)) - d (polygonPoleEdgeMinus hc p) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, Finsupp.add_apply, hd, he]; ring
  | single e n =>
    obtain ⟨r, hr | hr⟩ := polygonPoleLink_edge_cases hc e
    · subst e
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc r) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, polygonPoleEdgePlus_ne_minus hc hM]
    · subst e
      have hne := fun r p => (polygonPoleEdgePlus_ne_minus hc hM p r).symm
      erw [Comb.bdry1_single]
      change (n • (Finsupp.single (polygonPoleTriangle hc r) (1 : ℤ) -
        Finsupp.single (polygonPoleRadius hc (r + 1)) 1) : PolygonPoleLink hc →₀ ℤ) _ = _
      simp [Finsupp.single_apply, hne]

/-- Every integral one-cycle of the actual polygon-centre link has a single
coefficient.  This is the local coefficient rigidity used at each cover pole. -/
theorem polygonPole_cycle_coefficients (hM : 2 ≤ M)
    (d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ)
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0) (p : Fin M) :
    d (polygonPoleEdgePlus hc p) = d (polygonPoleEdgePlus hc 0) ∧
      d (polygonPoleEdgeMinus hc p) = -d (polygonPoleEdgePlus hc 0) := by
  have hlocal r :
      d (polygonPoleEdgeMinus hc r) = -d (polygonPoleEdgePlus hc r) ∧
      d (polygonPoleEdgePlus hc (r + 1)) = d (polygonPoleEdgePlus hc r) := by
    have ht := polygonPole_boundary_triangle hc hM d r
    have hr := polygonPole_boundary_radius hc hM d r
    grind
  have hall : ∀ n hn,
      d (polygonPoleEdgePlus hc ⟨n, hn⟩) = d (polygonPoleEdgePlus hc 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hs : (⟨n, (by omega)⟩ : Fin M) + 1 = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        erw [fin_succ_val]
        exact Nat.mod_eq_of_lt hn
      grind
  simp_all

/-- Agreement at one actual radial incidence determines the entire pole link. -/
theorem polygonPole_cycle_ext (hM : 2 ≤ M)
    (c d : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ)
    (hc' : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (PolygonPoleLink hc)) d = 0)
    (he : c (polygonPoleEdgePlus hc 0) = d (polygonPoleEdgePlus hc 0)) : c = d := by
  ext e
  obtain ⟨p, hp | hp⟩ := polygonPoleLink_edge_cases hc e
  · grind [polygonPole_cycle_coefficients]
  · subst e
    exact (polygonPole_cycle_coefficients hc hM c hc' p).2.trans
      ((congrArg Neg.neg he).trans (polygonPole_cycle_coefficients hc hM d hd p).2.symm)

section Cover
variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc)
  (hf : IsPosetCover f)

/-- The actual upper link at each genuine lifted polygon centre. -/
def polygonCoverPoleOrderIso (v : P) (hv : f v = cC hc) :
    StrictAbove v ≃o PolygonPoleLink hc :=
  (hf.upperIntervalOrderIso v).trans (strictAboveCongr hv)

theorem polygonCoverPoleOrderIso_apply_val (v : P) (hv : f v = cC hc)
    (x : StrictAbove v) :
    (polygonCoverPoleOrderIso hc f hf v hv x).val = f x.val := by
  erw [strictAboveCongr_val]
  rfl

def polygonCoverPoleHom (v : P) (hv : f v = cC hc) :
    Hom (strictOrderCx (StrictAbove v)) (strictOrderCx (PolygonPoleLink hc)) :=
  strictOrderCxMap (polygonCoverPoleOrderIso hc f hf v hv)
    (polygonCoverPoleOrderIso hc f hf v hv).strictMono

def polygonCoverPoleLink (v : P) (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) : StrictOrdEdge (PolygonPoleLink hc) →₀ ℤ :=
  chain1 (polygonCoverPoleHom hc f hf v hv) (strictBottomLinkChain v c)

/-- A relative chain with boundary on the marked boundary graph gives a cycle
at each lifted pole.  The two-chain itself is not assumed closed. -/
theorem polygonCoverPoleLink_cycle (v : P) (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ)
    (hrel : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0) :
    Comb.bdry1 (strictOrderCx (PolygonPoleLink hc))
      (polygonCoverPoleLink hc f hf v hv c) = 0 := by
  erw [bdry1_chain1]
  have hlink := strictBottomLink_relative_cycle v
    (by
      intro a ha
      have hfa := hf.mono ha
      erw [hv] at hfa
      exact hf.down_inj ha (le_refl v) ((by
        change (f a) = cC hc ∨ plt vc ec (f a) ctr at hfa
        all_goals simp_all [plt] : (f a) = cC hc).trans hv.symm)) c (fun e he => hrel e (he.symm ▸ hv))
  grind

/-- Projection within one lifted upper interval keeps every actual coefficient. -/
theorem polygonCoverPoleLink_apply (v : P) (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) (e : StrictOrdEdge (StrictAbove v)) :
    polygonCoverPoleLink hc f hf v hv c
      ((polygonCoverPoleHom hc f hf v hv).onE e) =
        c (strictBottomConeTriangle v e) :=
  (strictOrderCxMap_chain1_apply
    _
    _
    (polygonCoverPoleOrderIso hc f hf v hv).injective
    _ e).trans (by
      classical
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
      | single t n =>
        rcases t with ⟨⟨z, a, b⟩, hza, hab⟩
        rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
        by_cases ht : z = v
        · subst z
          simp [strictBottomLinkChain, strictBottomLinkTriangle, strictBottomConeTriangle,
            Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictAbove,
            Subtype.mk.injEq, Prod.mk.injEq]
        · simp [strictBottomLinkChain, strictBottomLinkTriangle, ht, strictBottomConeTriangle,
            StrictOrdTri, StrictOrdEdge, StrictAbove])

def polygonCoverPoleFlagPlus (v : P) (hv : f v = cC hc)
    (p : Fin M) : StrictOrdTri P :=
  strictBottomConeTriangle v
    ((strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)).symm
      (polygonPoleEdgePlus hc p))

theorem polygonCoverPoleLink_plus (v : P) (hv : f v = cC hc)
    (c : StrictOrdTri P →₀ ℤ) (p : Fin M) :
    polygonCoverPoleLink hc f hf v hv c (polygonPoleEdgePlus hc p) =
      c (polygonCoverPoleFlagPlus hc f hf v hv p) := by
  let e := strictOrderEdgeEquiv (polygonCoverPoleOrderIso hc f hf v hv)
  have hh := polygonCoverPoleLink_apply hc f hf v hv c
    (e.symm (polygonPoleEdgePlus hc p))
  change polygonCoverPoleLink hc f hf v hv c
    (e _) = _ at hh
  aesop

/-- The actual finite set of nonzero coefficients is indexed by actual pole
lifts, even for disconnected covers with arbitrarily many sheets. -/
abbrev PolygonCoverPole := {v : P // f v = cC hc}

def polygonCoverPoleFlag (v : PolygonCoverPole hc f) : StrictOrdTri P :=
  polygonCoverPoleFlagPlus hc f hf v.1 v.2 0

def polygonCoverPoleCoefficients :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PolygonCoverPole hc f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom (by
    intro v w h
    apply Subtype.ext
    exact congrArg (fun t  => t.1.1) h : Function.Injective (polygonCoverPoleFlag hc f hf))).toIntLinearMap

/-- Equality of the finitely supported pole coefficients forces equality on
every actual triangle incident to a pole.  This is relative coefficient
rigidity in a genuine cover, rather than an augmented statement on the base. -/
theorem polygonCoverPole_relative_ext (hM : 2 ≤ M)
    (c d : StrictOrdTri P →₀ ℤ)
    (hc' : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0)
    (hd : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) d e = 0)
    (he : polygonCoverPoleCoefficients hc f hf c = polygonCoverPoleCoefficients hc f hf d)
    (t : StrictOrdTri P) (ht : f t.1.1 = cC hc) : c t = d t := by
  let v : PolygonCoverPole hc f := ⟨t.1.1, ht⟩
  have hp : c _ = d _ :=
    congrArg (fun z => z v) he
  let e : StrictOrdEdge (StrictAbove v.1) :=
    ⟨(⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.1.trans t.2.2⟩), t.2.2⟩
  convert (congrArg (fun z => z ((polygonCoverPoleHom hc f hf v.1 v.2).onE e)) (polygonPole_cycle_ext hc hM
    _
    _
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 c hc')
    (polygonCoverPoleLink_cycle hc f hf v.1 v.2 d hd)
    (by grind [polygonCoverPoleLink_plus, polygonCoverPoleFlag]))) using 1 <;> simp  [polygonCoverPoleLink_apply] <;> rfl

/-- Reindexing the genuine pole lifts by a group gives a full group-ring
coefficient.  The next formula shows explicitly that no sheet is summed away. -/
def polygonCoverGroupCoefficient {G : Type u} [Group G]
    (e : PolygonCoverPole hc f ≃ G) (c : StrictOrdTri P →₀ ℤ) : MonoidAlgebra ℤ G :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain e (polygonCoverPoleCoefficients hc f hf c))

end Cover

/-- The one-dimensional identified boundary of the polygon. -/
def InPolygonBoundary : SCell vc ec hc → Prop
  | .vtx _ => True
  | .bed _ => True
  | _ => False

section BoundarySupport
variable {P : Type u} [PartialOrder P] (f : P → SCell vc ec hc)
  (hf : IsPosetCover f)

end BoundarySupport

namespace Genus
variable (q : ℕ) [NeZero q]

variable {P : Type} [PartialOrder P]
  (f : P → SCell (gvc q) (gec q) (gc q)) (hf : IsPosetCover f)

end Genus
end
end FiniteChains.Davis
section
/-! Relative coefficient propagation in actual covers of the polygon surface. -/
namespace FiniteChains.Comb
open ASC
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
  {f : P → Q} (hf : IsPosetCover f)

theorem cover_lt_of_image {a b : P} (hab : a ≤ b) (h : f a < f b) : a < b :=
  lt_of_le_of_ne hab (fun he => h.ne (congrArg f he))

/-- Exact pairs lift along maps that are bijective on the relevant elements. -/
theorem ExactlyTwo.lift {R : Q → Prop} {T : P → Prop} (h : ExactlyTwo R)
    (hT : ∀ x, T x → R (f x)) (hi : ∀ x y, T x → T y → f x = f y → x = y)
    (hs : ∀ y, R y → ∃ x, T x ∧ f x = y) : ExactlyTwo T := by
  obtain ⟨a, b, hab, ha, hb, hall⟩ := h
  obtain ⟨x, hx, rfl⟩ := hs a ha
  obtain ⟨y, hy, rfl⟩ := hs b hb
  exact ⟨x, y, fun h => hab (h ▸ rfl), hx, hy, fun z hz => (hall _ (hT z hz)).imp
    (hi z x hz hx) (hi z y hz hy)⟩

/-- All local surface incidences lift through a genuine poset cover. -/
def coveredSurfaceRank (S : SurfaceRank Q) : SurfaceRank P where
  rk a := S.rk (f a)
  rk_lt_of_lt h := S.rk_lt_of_lt (hf.strictMono h)
  rk_le_two a := S.rk_le_two (f a)
  two_vertices e he := ExactlyTwo.lift (f := f) (S.two_vertices (f e) he) (fun _ h => hf.strictMono h)
    (fun _ _ hx hy => hf.down_inj hx.le hy.le) fun y hy =>
      let ⟨x, ⟨h, hx⟩, _⟩ := hf.down e y hy.le
      ⟨x, cover_lt_of_image h (hx ▸ hy), hx⟩
  two_faces e he := ExactlyTwo.lift (f := f) (S.two_faces (f e) he) (fun _ h => hf.strictMono h)
    (fun _ _ hx hy => hf.up_inj hx.le hy.le) fun y hy =>
      let ⟨x, ⟨h, hx⟩, _⟩ := hf.up e y hy.le
      ⟨x, cover_lt_of_image h (hx ▸ hy), hx⟩
  two_edges v t hv ht hvt := ExactlyTwo.lift (f := f) (S.two_edges (f v) (f t) hv ht (hf.strictMono hvt))
    (fun _ h => ⟨hf.strictMono h.1, hf.strictMono h.2⟩)
    (fun _ _ hx hy => hf.up_inj hx.1.le hy.1.le) fun y hy =>
      let ⟨x, h1, h2, hx⟩ := hf.exists_interval_lift hvt.le y hy.1.le hy.2.le
      ⟨x, ⟨cover_lt_of_image h1 (hx ▸ hy.1), cover_lt_of_image h2 (hx ▸ hy.2)⟩, hx⟩
  exists_face x := by
    obtain ⟨t, ht, hxt⟩ := S.exists_face _
    obtain ⟨t', ⟨hxt', hft⟩, _⟩ := hf.up x t hxt <;> grind
  exists_vertex t ht := by
    obtain ⟨v, hv, hvt⟩ := S.exists_vertex _ ht
    obtain ⟨v', ⟨hv't, hfv⟩, _⟩ := hf.down t v hvt.le
    exact ⟨v', hfv.symm ▸ hv, cover_lt_of_image hv't (hfv.symm ▸ hvt)⟩

theorem exactlyTwo_exhaust {X : Type} {R : X → Prop} (h : ExactlyTwo R)
    {a b : X} (ha : R a) (hb : R b) (hab : a ≠ b) :
    ∀ x, R x → x = a ∨ x = b := by
  obtain ⟨x, y, _, _, _, hall⟩ := h <;> grind

section Propagation
variable (S : SurfaceRank P) (c : StrictOrdTri P →₀ ℤ)
include S

/-- `e` is one of the three sides of `r`. -/
def IsSide (e : StrictOrdEdge P) (r : StrictOrdTri P) : Prop :=
  strictTriangleEdge01 r = e ∨ strictTriangleEdge12 r = e ∨ strictTriangleEdge02 r = e

/-- A vanishing coefficient passes across every side at which the boundary vanishes. -/
theorem surface_zero_change {a b : StrictOrdTri P} {e : StrictOrdEdge P} (ha : IsSide e a)
    (hb : IsSide e b) (hd : Comb.bdry2 (strictOrderCx P) c e = 0) (hz : c a = 0) : c b = 0 := by
  classical
  by_cases hab : a = b
  · exact hab ▸ hz
  have hs {r} (h : IsSide e r) :
      S.rk e.1.1 = 0 ∧ S.rk e.1.2 = 1 ∧ r.1.1 = e.1.1 ∧ r.1.2.1 = e.1.2 ∨
      S.rk e.1.1 = 1 ∧ S.rk e.1.2 = 2 ∧ r.1.2.1 = e.1.1 ∧ r.1.2.2 = e.1.2 ∨
      S.rk e.1.1 = 0 ∧ S.rk e.1.2 = 2 ∧ r.1.1 = e.1.1 ∧ r.1.2.2 = e.1.2 := by
    obtain ⟨h0, h1, h2⟩ := S.rk_flag r.2.1 r.2.2
    obtain rfl | rfl | rfl := h
    exacts [.inl ⟨h0, h1, rfl, rfl⟩, .inr (.inl ⟨h1, h2, rfl, rfl⟩), .inr (.inr ⟨h0, h2, rfl, rfl⟩)]
  have ext {x y : StrictOrdTri P} (h1 : x.1.1 = y.1.1) (h2 : x.1.2.1 = y.1.2.1)
      (h3 : x.1.2.2 = y.1.2.2) : x = y := Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have hall r (hr : IsSide e r) : r = a ∨ r = b := by
    obtain ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ := hs ha <;>
      obtain ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩ | ⟨q0, q1, q2, q3⟩ := hs hb <;>
      obtain ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ := hs hr <;> try omega
    · exact (exactlyTwo_exhaust (S.two_faces _ p1) (p3 ▸ a.2.2) (q3 ▸ b.2.2)
        (fun h => hab (ext (p2.trans q2.symm) (p3.trans q3.symm) h)) _ (r3 ▸ r.2.2)).imp
        (ext (r2.trans p2.symm) (r3.trans p3.symm)) (ext (r2.trans q2.symm) (r3.trans q3.symm))
    · exact (exactlyTwo_exhaust (S.two_vertices _ p0) (p2 ▸ a.2.1) (q2 ▸ b.2.1)
        (fun h => hab (ext h (p2.trans q2.symm) (p3.trans q3.symm))) _ (r2 ▸ r.2.1)).imp
        (ext · (r2.trans p2.symm) (r3.trans p3.symm)) (ext · (r2.trans q2.symm) (r3.trans q3.symm))
    · exact (exactlyTwo_exhaust (S.two_edges _ _ p0 p1 e.2) ⟨p2 ▸ a.2.1, p3 ▸ a.2.2⟩
        ⟨q2 ▸ b.2.1, q3 ▸ b.2.2⟩ (fun h => hab (ext (p2.trans q2.symm) h (p3.trans q3.symm))) _
        ⟨r2 ▸ r.2.1, r3 ▸ r.2.2⟩).imp (ext (r2.trans p2.symm) · (r3.trans p3.symm))
        (ext (r2.trans q2.symm) · (r3.trans q3.symm))
  have key : ∀ c : StrictOrdTri P →₀ ℤ, Comb.bdry2 (strictOrderCx P) c e =
      (if S.rk e.1.1 = 0 ∧ S.rk e.1.2 = 2 then -1 else 1) * (c a + c b) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
    | single r n =>
      rw [strictTriangle_bdry2_single, Finsupp.sub_apply, Finsupp.add_apply]
      simp only [Finsupp.single_apply]
      have h1 := S.rk_flag r.2.1 r.2.2
      have h2 := hall r
      have h3 : r = a → IsSide e r := (· ▸ ha)
      have h4 : r = b → IsSide e r := (· ▸ hb)
      grind [IsSide, strictTriangleEdge01, strictTriangleEdge12, strictTriangleEdge02]
  have := key c
  rw [hd, hz] at this
  split_ifs at this <;> omega

/-- One zero flag coefficient determines all flags of its actual triangular
face.  Only the internal vertex/face and edge/face boundary entries are used. -/
theorem surface_zero_in_face (hfe : FaceEdges S)
    (hrel : ∀ e : StrictOrdEdge P, S.rk e.1.2 = 2 →
      Comb.bdry2 (strictOrderCx P) c e = 0)
    (a b : StrictOrdTri P) (htop : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 := by
  rcases a with ⟨⟨v, e, t⟩, hve, het⟩
  rcases b with ⟨⟨w, d, t'⟩, hwd, hdt⟩
  dsimp only at htop
  subst t'
  have hrk := S.rk_flag hve het
  have hrk' := S.rk_flag hwd hdt
  by_cases hvw : v = w
  · subst w
    exact surface_zero_change S c (e := ⟨(v, t), hve.trans het⟩) (.inr (.inr rfl)) (.inr (.inr rfl)) (hrel _ hrk.2.2) ha
  · obtain ⟨r, hvr, hwr, hrt⟩ := hfe v w t hrk.1 hrk'.1 hrk.2.2
      (hve.trans het) (hwd.trans hdt) hvw
    have h₁ : c ⟨(v, r, t), hvr, hrt⟩ = 0 :=
      surface_zero_change S c (e := ⟨(v, t), hve.trans het⟩) (.inr (.inr rfl)) (.inr (.inr rfl)) (hrel _ hrk.2.2) ha
    have h₂ : c ⟨(w, r, t), hwr, hrt⟩ = 0 :=
      surface_zero_change S c (e := ⟨(r, t), hrt⟩) (.inr (.inl rfl)) (.inr (.inl rfl)) (hrel _ hrk.2.2) h₁
    exact surface_zero_change S c (e := ⟨(w, t), hwr.trans hrt⟩) (.inr (.inr rfl)) (.inr (.inr rfl)) (hrel _ hrk.2.2) h₂

end Propagation
end FiniteChains.Comb

namespace FiniteChains.Davis
open Comb ASC Cell
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (hd : PolygonData vc ec) (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-- The surface chains whose boundary is supported on the actual identified polygon boundary, in
both endpoints of each edge. -/
def PolygonRelativeChain (c : StrictOrdTri P →₀ ℤ) : Prop :=
  c ∈ (Finsupp.supported ℤ ℤ {e | InPolygonBoundary hc (f e.1.1) ∧ InPolygonBoundary hc (f e.1.2)}).comap
    (Comb.bdry2 (strictOrderCx P))

theorem polygonBoundary_rank_le_one {a : SCell vc ec hc}
    (ha : InPolygonBoundary hc a) : Cell.rk a ≤ 1 := by
  cases a <;> simp_all [InPolygonBoundary, Cell.rk]

theorem polygonRelative_boundary_zero_of_target
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (e : StrictOrdEdge P) (he : ¬ InPolygonBoundary hc (f e.1.2)) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by
  by_contra hn
  exact he (hrel (Finsupp.mem_support_iff.mpr hn)).2

theorem polygonRelative_boundary_zero_at_face
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (e : StrictOrdEdge P) (he : Cell.rk (f e.1.2) = 2) :
    Comb.bdry2 (strictOrderCx P) c e = 0 := by
  grind [polygonRelative_boundary_zero_of_target, polygonBoundary_rank_le_one]

include hd hf in
theorem polygonRelative_zero_in_face
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (a b : StrictOrdTri P) (ht : a.1.2.2 = b.1.2.2) (ha : c a = 0) : c b = 0 :=
  surface_zero_in_face _ c
    (by
      intro v w t hv hw ht hvt hwt hvw
      have hne : f v ≠ f w := fun he => hvw (hf.down_inj hvt.le hwt.le he)
      obtain ⟨e, hve, hwe, het⟩ := (faceEdges_SCell hc hd) (f v) (f w) (f t) hv hw ht
        (hf.strictMono hvt) (hf.strictMono hwt) hne
      obtain ⟨e', hve', he't, hfe'⟩ := hf.exists_interval_lift hvt.le e hve.le het.le
      have hwe' : w ≤ e' := hf.le_of_le_below hwt.le he't (hfe'.symm ▸ hwe.le)
      exact ⟨e', cover_lt_of_image hve' (hfe'.symm ▸ hve),
        cover_lt_of_image hwe' (hfe'.symm ▸ hwe),
        cover_lt_of_image he't (hfe'.symm ▸ het)⟩ : FaceEdges (coveredSurfaceRank hf (surfaceRank_SCell hc hd)))
    (polygonRelative_boundary_zero_at_face hc f c hrel) a b ht ha

include hd in
/-- Every flag of every actual lifted inner triangle is forced by the pole
coefficients.  This propagates across all six flags, not only the two centre flags. -/
theorem polygonRelative_zero_inner
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    (p : Fin M) (t : StrictOrdTri P) (ht : f t.1.2.2 = cI hc p) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  have hM : 2 ≤ M := by have := hd.three_le; omega
  have hsource : ∀ e : StrictOrdEdge P,
      f e.1.1 = cC hc → Comb.bdry2 (strictOrderCx P) c e = 0 :=
    by
      intro e he
      by_contra hn
      have hh := (fun e he => (hrel he).1) e (Finsupp.mem_support_iff.mpr hn)
      aesop
  have hpole : ∀ a : StrictOrdTri P, f a.1.1 = cC hc → c a = 0 := by
    intro a ha
    have he : polygonCoverPoleCoefficients hc f hf c =
        polygonCoverPoleCoefficients hc f hf 0 := by erw [map_zero]; exact hpoles
    have hh := polygonCoverPole_relative_ext hc f hf hM c 0 hsource
      (by intro e _; simp) he a ha
    exact hh
  obtain ⟨v, ⟨hvt, hfv⟩, _⟩ := hf.down t.1.2.2 (cC hc)
    (by erw [ht]; exact (ctr_lt_inn hc p).le)
  have hvT : v < t.1.2.2 := lt_of_le_of_ne hvt (by
    intro he
    have hh := hfv.symm.trans ((congrArg f he).trans ht)
    exact (ctr_lt_inn hc p).ne hh)
  have hvrk : S.rk v = 0 := by change Cell.rk (f v) = 0; erw [hfv]; rfl
  have hTrk : S.rk t.1.2.2 = 2 := (S.rk_flag t.2.1 t.2.2).2.2
  obtain ⟨e, _, _, ⟨hve, heT⟩, _, _⟩ := S.two_edges v t.1.2.2 hvrk hTrk hvT
  let a : StrictOrdTri P := ⟨(v, e, t.1.2.2), hve, heT⟩
  exact polygonRelative_zero_in_face hc hd f hf c hrel a t rfl (hpole a hfv)

include hd hf in
/-- Move a zero coefficient from all flags over one actual face across an
internal edge to all flags over its adjacent actual face. -/
theorem polygonRelative_zero_across
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (t : StrictOrdTri P) (e a : SCell vc ec hc)
    (herk : Cell.rk e = 1) (het : e < f t.1.2.2) (hea : e < a)
    (heboundary : ¬ InPolygonBoundary hc e)
    (ha : ∀ z : StrictOrdTri P, f z.1.2.2 = a → c z = 0) : c t = 0 := by
  let S := coveredSurfaceRank hf (surfaceRank_SCell hc hd)
  obtain ⟨d, ⟨hdT, hfd⟩, _⟩ := hf.down t.1.2.2 e het.le
  have hdT' : d < t.1.2.2 := lt_of_le_of_ne hdT (by
    grind)
  obtain ⟨a', ⟨hda, hfa⟩, _⟩ := hf.up d a (by grind)
  have hda' : d < a' := lt_of_le_of_ne hda (by
    grind)
  have hdrk : S.rk d = 1 := by change Cell.rk _ = 1
                               grind
  obtain ⟨v, _, _, hvd, _, _⟩ := S.two_vertices d hdrk
  let z : StrictOrdTri P := ⟨(v, d, a'), hvd, hda'⟩
  let w : StrictOrdTri P := ⟨(v, d, t.1.2.2), hvd, hdT'⟩
  exact polygonRelative_zero_in_face hc hd f hf c hrel w t rfl (surface_zero_change S c (e := ⟨(v, d), hvd⟩) (.inl rfl) (.inl rfl)
    (polygonRelative_boundary_zero_of_target hc f c hrel _ (hfd.symm ▸ heboundary)) (ha z hfa))

include hd in
/-- The genuine `ced` incidence carries rigidity from the fan into every
lifted inner collar triangle. -/
theorem polygonRelative_zero_inner_collar
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0)
    (p : Fin M) (t : StrictOrdTri P) (ht : f t.1.2.2 = cT2 hc p) : c t = 0 := by
  apply polygonRelative_zero_across hc hd f hf c hrel t (cF hc p) (cI hc p) rfl
  · erw [ht]
    exact lt_of_le_of_ne (.inr rfl) (by intro h; cases h)
  · exact lt_of_le_of_ne (.inr rfl) (by intro h; cases h)
  · aesop
  grind [polygonRelative_zero_inner]

include hd in
/-- The complete relative two-chain in an actual surface cover is detected by
its actual pole coefficients, after propagation through every fan and collar
flag.  No global connectedness or group faithfulness premise is used. -/
theorem polygonRelative_zero_of_pole_coefficients
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c)
    (hpoles : polygonCoverPoleCoefficients hc f hf c = 0) : c = 0 := by
  ext t
  have ht : Cell.rk _ = 2 := ((surfaceRank_SCell hc hd).rk_flag (hf.strictMono t.2.1) (hf.strictMono t.2.2)).2.2
  generalize he : f t.1.2.2 = a 
  cases a with
  | inn p => exact polygonRelative_zero_inner hc hd f hf c hrel hpoles p t he
  | tr2 p => exact polygonRelative_zero_inner_collar hc hd f hf c hrel hpoles p t he
  | tr1 p => apply polygonRelative_zero_across hc hd f hf c hrel t (cG hc p) (cT2 hc p) rfl
             · erw [he]
               exact lt_of_le_of_ne (.inr rfl) (by intro h; cases h)
             · exact lt_of_le_of_ne (.inr rfl) (by intro h; cases h)
             · aesop
             grind [polygonRelative_zero_inner_collar]
  | _ => simp_all [Cell.rk]

include hd in
/-- Full relative surface-chain reconstruction is unique for its finite family
of pole coefficients, including all six flags and both collar triangles. -/
theorem polygonRelative_ext
    (c d : StrictOrdTri P →₀ ℤ)
    (hc' : PolygonRelativeChain hc f c) (hd' : PolygonRelativeChain hc f d)
    (hpoles : polygonCoverPoleCoefficients hc f hf c =
      polygonCoverPoleCoefficients hc f hf d) : c = d := by
  apply sub_eq_zero.mp
  apply polygonRelative_zero_of_pole_coefficients hc hd f hf _
    (Submodule.sub_mem _ hc' hd')
  simp_all

end FiniteChains.Davis

end
namespace FiniteChains.Davis
open Comb Cell
open scoped Classical
section
/-! The actual polygon disk lifted from each centre of a surface poset cover. -/
theorem compat_id {M : ℕ} [NeZero M] : Compat (id : Fin M → Fin M) (id : Fin M → Fin M) := by
  rintro i _ rfl
  exact .inl ⟨rfl, rfl⟩

/-- The polygon before the identification of its boundary. -/
abbrev Disc (M : ℕ) [NeZero M] := SCell id id (compat_id (M := M))

section Chain
variable {M : ℕ} [NeZero M]

/-- The sum of the oriented flags of the polygon. -/
def discChain : Nerve.Ch (Disc M) := ∑ p : Fin M,
  (triangleFlagChain (P := Disc M) (vtx p) (vtx (p + 1)) (cvx (p + 1)) (bed p) (dia (p + 1)) (gdi p)
    (tr1 p) +
  triangleFlagChain (P := Disc M) (vtx p) (cvx (p + 1)) (cvx p) (gdi p) (ced p) (dia p) (tr2 p) +
  triangleFlagChain (P := Disc M) ctr (cvx p) (cvx (p + 1)) (rad p) (ced p) (rad (p + 1)) (inn p))

end Chain

variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)

/-- The identification of the boundary. -/
def glue : Disc M → SCell vc ec hc
  | vtx p => vtx (vc p)
  | bed p => bed (ec p)
  | cvx p => cvx p
  | ced p => ced p
  | dia p => dia p
  | gdi p => gdi p
  | tr1 p => tr1 p
  | tr2 p => tr2 p
  | ctr => ctr
  | rad p => rad p
  | inn p => inn p

theorem glue_monotone : Monotone (glue hc) := by
  rintro a b (rfl | h)
  · rfl
  right
  cases a <;> cases b <;> first | exact h | skip
  all_goals simp only [plt, id] at h
  all_goals simp only [glue, plt]
  all_goals grind

/-- A lifted copy of the polygon before its boundary sides are identified.
Different boundary positions may represent different points of the cover. -/
structure CoveredPolygon (v : PolygonCoverPole hc f) where
  L : Disc M → P
  mono : Monotone L
  proj : ∀ x, f (L x) = glue hc x
  centre : L ctr = v.1

def coveredPolygon (v : PolygonCoverPole hc f) : CoveredPolygon hc f v :=
  Classical.choice (by
    classical
    have up {a : P} {b c : SCell vc ec hc} (h : f a = b) (i : b ≤ c) : ∃ x, a ≤ x ∧ f x = c :=
      (hf.up a c (h ▸ i)).exists
    have down {a : P} {b c : SCell vc ec hc} (h : f a = b) (i : c ≤ b) : ∃ x, x ≤ a ∧ f x = c :=
      (hf.down a c (h ▸ i)).exists
    have above {a x y : P} {b c : SCell vc ec hc} (hx : a ≤ x ∧ f x = b) (hy : a ≤ y ∧ f y = c)
        (h : b ≤ c) : x ≤ y := hf.le_of_le_above hx.1 hy.1 (hx.2.trans_le (h.trans_eq hy.2.symm))
    have below {a x y : P} {b c : SCell vc ec hc} (hx : x ≤ a ∧ f x = b) (hy : y ≤ a ∧ f y = c)
        (h : b ≤ c) : x ≤ y := hf.le_of_le_below hx.1 hy.1 (hx.2.trans_le (h.trans_eq hy.2.symm))
    have h (x : SCell vc ec hc) : ∃ a b l, Interior x → (v.1 ≤ a ∧ f a = high (low x)) ∧
        (b ≤ a ∧ f b = low x) ∧ b ≤ l ∧ f l = x := by
      by_cases hx : Interior x
      · obtain ⟨h1, h2, h3⟩ := low_spec hx
        obtain ⟨a, ha⟩ := up v.2 h3
        obtain ⟨b, hb⟩ := down ha.2 h2
        obtain ⟨l, hl⟩ := up hb.2 h1
        exact ⟨a, b, l, fun _ => ⟨ha, hb, hl⟩⟩
      · exact ⟨v.1, v.1, v.1, fun h => (hx h).elim⟩
    choose A B L h using h
    have hL {x y : SCell vc ec hc} (i : x ≤ y) (hx : Interior x) : L x ≤ L y := by
      obtain ⟨hy, j, k⟩ := low_mono i hx
      have a := above (h x hx).1 (h y hy).1 k
      have b := below ⟨(h x hx).2.1.1.trans a, (h x hx).2.1.2⟩ (h y hy).2.1 j
      exact above (h x hx).2.2 ⟨b.trans (h y hy).2.2.1, (h y hy).2.2.2⟩ i
    choose V hV using fun p => down (h (dia p) trivial).2.2.2 (.inr rfl : cV hc p ≤ dia p)
    choose E hE using fun p => down (h (tr1 p) trivial).2.2.2 (.inr rfl : cE hc p ≤ tr1 p)
    have hT p : V p ≤ L (tr2 p) := (hV p).1.trans (hL (.inr rfl) trivial)
    have hG p : V p ≤ L (gdi p) := below ⟨hT p, (hV p).2⟩
      ⟨hL (.inr rfl) trivial, (h (gdi p) trivial).2.2.2⟩ (.inr rfl)
    have h1 p : V p ≤ L (tr1 p) := (hG p).trans (hL (.inr rfl) trivial)
    have h2 p : V (p + 1) ≤ L (tr1 p) := (hV _).1.trans (hL (.inr rfl) trivial)
    refine ⟨fun | vtx p => V p | bed p => E p | x => L (glue hc x), fun a b i => ?_, ?_, ?_⟩
    · have j := glue_monotone hc i
      obtain rfl | i := i
      · rfl
      cases a <;> cases b <;> first | exact hL j trivial | exact i.elim | skip
      all_goals simp only [plt, id] at i
      case vtx.bed =>
        obtain ⟨_, rfl, rfl | rfl⟩ := i
        exacts [below ⟨h1 _, (hV _).2⟩ (hE _) j, below ⟨h2 _, (hV _).2⟩ (hE _) j]
      case vtx.tr1 =>
        obtain rfl | rfl := i
        exacts [h1 _, h2 _]
      all_goals subst i
      exacts [(hV _).1, hG _, hT _, (hE _).1]
    · rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
      · exact (hV _).2
      · exact (hE _).2
      all_goals
        refine (h _ ?_).2.2.2
        trivial
    · obtain ⟨a, b, c⟩ := h ctr trivial
      exact ((hf.up_inj c.1 le_rfl (c.2.trans b.2.symm)).trans
        (hf.down_inj b.1 le_rfl (b.2.trans a.2.symm))).trans
        (hf.up_inj le_rfl a.1 (v.2.trans a.2.symm)).symm)

namespace CoveredPolygon
variable {hc f}
variable {v : PolygonCoverPole hc f} (D : CoveredPolygon hc f v)

/-- The lifted sum of the oriented flags of the polygon. -/
def fundamental : Nerve.Ch P := Nerve.cmap D.L discChain

theorem fundamental_mem_inc : D.fundamental ∈ Nerve.Inc P :=
  Nerve.cmap_mem_inc_of_monotone D.mono (sum_mem fun p _ => by
    unfold triangleFlagChain
    repeat' first | apply add_mem | apply sub_mem | apply Nerve.of_mem_inc
    all_goals simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    all_goals exact ⟨.inr (by simp [plt]), .inr (by simp [plt])⟩)

theorem fundamental_degree : Nerve.lengthProjection 3 D.fundamental = D.fundamental := by
  simp [fundamental, discChain, triangleFlagChain]

abbrev V (p : Fin M) : P := D.L (vtx p)
abbrev E (p : Fin M) : P := D.L (bed p)

theorem projV (p : Fin M) : f (D.V p) = cV hc p := D.proj _
theorem projE (p : Fin M) : f (D.E p) = cE hc p := D.proj _
theorem ve (p : Fin M) : D.V p ≤ D.E p := D.mono (cV_le_cE _ p)
theorem v1e (p : Fin M) : D.V (p + 1) ≤ D.E p := D.mono (cV1_le_cE _ p)

def cellularFundamental : StrictOrdTri P →₀ ℤ :=
  normalizeOrdChain2 (decodeOrdNerve2 D.fundamental)

theorem cellularFundamental_coefficient (t : StrictOrdTri P) :
    D.cellularFundamental t = ordTriangleCoefficient ((strictOrderIncl P).onF t)
      D.fundamental := by
  erw [normalizeOrdChain2_apply, ← ordTriangleCoefficient_encode,
    ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree]

def boundaryEdges : OrdEdge P →₀ ℤ :=
  ∑ p : Fin M,
    (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
      Finsupp.single ⟨(D.V (p + 1), D.E p), D.v1e p⟩ 1)

theorem decodedFundamental_boundary :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 D.fundamental) = D.boundaryEdges := by
  apply ordNerveChain1_injective
  erw [ordNerveChain1_bdry2, ordNerveChain2_decode D.fundamental_mem_inc,
    D.fundamental_degree, (by
      rw [fundamental, ← Nerve.cmap_bdry, (by
        have h (g : Fin M → Nerve.Ch (Disc M)) : (∑ p, g (p + 1)) = ∑ p, g p :=
          Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
        simp only [discChain, map_sum, map_add, bdry_triangleFlagChain, flagEdge,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 := h fun p => FreeAbelianGroup.of [cvx p, dia p]
        have h2 := h fun p => FreeAbelianGroup.of [vtx p, dia p]
        have h3 := h fun p => FreeAbelianGroup.of [cvx p, rad p]
        have h4 := h fun p => FreeAbelianGroup.of [ctr, rad p]
        rw [h1, h2, h3, h4]
        abel : Nerve.bdry (discChain (M := M)) =
        ∑ p : Fin M, flagEdge (P := Disc M) (vtx p) (vtx (p + 1)) (bed p))]
      simp [flagEdge] : Nerve.bdry D.fundamental =
      ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p)), (by
      simp [boundaryEdges, ordNerveChain1, flagEdge] : ordNerveChain1 D.boundaryEdges =
    ∑ p : Fin M, flagEdge (D.V p) (D.V (p + 1)) (D.E p))]

theorem V_ne_E (p : Fin M) : D.V p ≠ D.E p := by
  intro h
  have hh := congrArg f h
  erw [D.projV, D.projE] at hh
  cases hh

theorem V1_ne_E (p : Fin M) : D.V (p + 1) ≠ D.E p := by
  intro h
  have hh := congrArg f h
  erw [D.projV, D.projE] at hh
  cases hh

def boundaryEdgeLeft (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V p, D.E p), lt_of_le_of_ne (D.ve p) (D.V_ne_E p)⟩

def boundaryEdgeRight (p : Fin M) : StrictOrdEdge P :=
  ⟨(D.V (p + 1), D.E p), lt_of_le_of_ne (D.v1e p) (D.V1_ne_E p)⟩

theorem cellularFundamental_relative : PolygonRelativeChain hc f D.cellularFundamental := by
  intro e he
  have hleft p :
      InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeLeft p).1.2) := by
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  have hright p :
      InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.1) ∧
        InPolygonBoundary hc (f (D.boundaryEdgeRight p).1.2) := by
    erw [D.projV, D.projE]
    exact ⟨trivial, trivial⟩
  by_contra hb
  have hneL p : D.boundaryEdgeLeft p ≠ e := by
    grind
  have hneR p : D.boundaryEdgeRight p ≠ e := by
    grind
  apply (Finsupp.mem_support_iff.mp he)
  erw [(by
    erw [bdry2_normalizeOrdChain2, D.decodedFundamental_boundary]
    simp [boundaryEdges, normalizeOrdEdge, D.V_ne_E, D.V1_ne_E,
      boundaryEdgeLeft, boundaryEdgeRight] : Comb.bdry2 (strictOrderCx P) D.cellularFundamental =
    ∑ p : Fin M, (Finsupp.single (D.boundaryEdgeLeft p) 1 -
      Finsupp.single (D.boundaryEdgeRight p) 1))]
  simp_all

variable (hc f)

theorem cellularFundamental_pole_coefficients (hM : 2 ≤ M) :
    polygonCoverPoleCoefficients hc f hf D.cellularFundamental = Finsupp.single v 1 := by
  classical
  ext u
  erw [(by
    classical
    let t := polygonCoverPoleFlag hc f hf u
    have ht := (by
      let iso := polygonCoverPoleOrderIso hc f hf u.1 u.2
      let eqv := strictOrderEdgeEquiv iso
      let e := eqv.symm (polygonPoleEdgePlus hc 0)
      have he : eqv e = polygonPoleEdgePlus hc 0 := eqv.apply_symm_apply _
      have h₁ := congrArg (fun z  => z.1.1.val) he
      have h₂ := congrArg (fun z  => z.1.2.val) he
      erw [polygonCoverPoleOrderIso_apply_val] at h₁ h₂
      aesop : f (polygonCoverPoleFlagPlus hc f hf u.1 u.2 0).1.1 = cC hc ∧
      f (polygonCoverPoleFlagPlus hc f hf u.1 u.2 0).1.2.1 = cR hc 0 ∧
      f (polygonCoverPoleFlagPlus hc f hf u.1 u.2 0).1.2.2 = cI hc 0)
    change f t.1.1 = cC hc ∧ f t.1.2.1 = cR hc 0 ∧ f t.1.2.2 = cI hc 0 at ht
    have hL {x} (h : D.L x = t.1.1) : glue hc x = ctr :=
      (D.proj x).symm.trans ((congrArg f h).trans ht.1)
    have hv p : D.L (vtx p) ≠ t.1.1 := fun h => nomatch hL h
    have hw p : D.L (cvx p) ≠ t.1.1 := fun h => nomatch hL h
    have hI {p} (h : D.L (inn p) = t.1.2.2) : p = 0 :=
      Cell.inn.inj ((D.proj (inn p)).symm.trans ((congrArg f h).trans ht.2.2))
    have hR {p} (h : D.L (rad p) = t.1.2.1) : p = 0 :=
      Cell.rad.inj ((D.proj (rad p)).symm.trans ((congrArg f h).trans ht.2.1))
    have hplus (p : Fin M) :
        [v.1, D.L (rad p), D.L (inn p)] = [t.1.1, t.1.2.1, t.1.2.2] ↔ v = u ∧ p = 0 := by
      constructor
      · intro h
        simp at h
        have := hI h.2.2
        aesop
      · rintro ⟨rfl, rfl⟩
        have h0 {x} (hx : sle _ _ compat_id ctr x) : v.1 ≤ D.L x := D.centre ▸ D.mono hx
        have hr := hf.up_inj (h0 (x := rad 0) (.inr trivial)) t.2.1.le ((D.proj (rad 0)).trans ht.2.1.symm)
        have hi := hf.up_inj (h0 (x := inn 0) (.inr trivial)) (t.2.1.trans t.2.2).le
          ((D.proj (inn 0)).trans ht.2.2.symm)
        aesop
    have hminus (p : Fin M) :
        [v.1, D.L (rad (p + 1)), D.L (inn p)] ≠ [t.1.1, t.1.2.1, t.1.2.2] := by
      intro h
      simp at h
      have h1 := hI h.2.2
      have h2 := hR h.2.1
      clear hR
      simp_all
    change D.cellularFundamental t = _
    rw [D.cellularFundamental_coefficient]
    simp only [fundamental, discChain, triangleFlagChain, map_sum, map_add, map_sub, Nerve.cmap_of,
      List.map_cons, List.map_nil, D.centre, ordTriangleCoefficient,
      FreeAbelianGroup.lift_apply_of, strictOrderIncl]
    simp [hplus, hminus]
    simp only [hv, hw]
    by_cases h : v = u <;> simp [h] : D.cellularFundamental (polygonCoverPoleFlag hc f hf u) = if v = u then 1 else 0)]
  grind

end CoveredPolygon

/-- The actual oriented polygon filling attached to one actual pole lift. -/
def polygonCoverFilling (v : PolygonCoverPole hc f) : StrictOrdTri P →₀ ℤ :=
  (coveredPolygon hc f hf v).cellularFundamental

/-- Reconstruct a finite relative two-chain from its actual polygon coefficients. -/
def polygonCoverReconstruct :
    (PolygonCoverPole hc f →₀ ℤ) →ₗ[ℤ] (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (polygonCoverFilling hc f hf)

theorem polygonCoverReconstruct_relative (a : PolygonCoverPole hc f →₀ ℤ) :
    PolygonRelativeChain hc f (polygonCoverReconstruct hc f hf a) := by
  induction a using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb =>
    erw [map_add]
    exact Submodule.add_mem _ ha hb
  | single v n =>
    erw [Finsupp.linearCombination_single]
    exact Submodule.smul_mem _ n (coveredPolygon hc f hf v).cellularFundamental_relative

theorem polygonCoverReconstruct_coefficients (hM : 2 ≤ M)
    (a : PolygonCoverPole hc f →₀ ℤ) :
    polygonCoverPoleCoefficients hc f hf (polygonCoverReconstruct hc f hf a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => grind
  | single v n =>
    erw [Finsupp.linearCombination_single, map_smul,
      fun v => CoveredPolygon.cellularFundamental_pole_coefficients hc f hf
          _ hM]
    simp

end
section
/-! Naturality and deck reconstruction of the actual lifted polygon filling. -/
variable {κ ι P Q : Type} {M : ℕ} [NeZero M] [PartialOrder P] [PartialOrder Q]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)

namespace CoveredPolygon
variable {v : PolygonCoverPole hc f} (D E : CoveredPolygon hc f v)

include hf in
/-- All positions in a lifted polygon are forced by its centre, since the disk is connected. -/
theorem cellularFundamental_unique : D.cellularFundamental = E.cellularFundamental := by
  suffices D.L = E.L by rw [cellularFundamental, fundamental, this]; rfl
  have up {a b : Disc M} (h : a ≤ b) (i : D.L a = E.L a) : D.L b = E.L b :=
    hf.up_inj (D.mono h) (i ▸ E.mono h) ((D.proj b).trans (E.proj b).symm)
  have down {a b : Disc M} (h : a ≤ b) (i : D.L b = E.L b) : D.L a = E.L a :=
    hf.down_inj (D.mono h) (i ▸ E.mono h) ((D.proj a).trans (E.proj a).symm)
  have h1 {x : Disc M} (hx : Interior x) : D.L x = E.L x := by
    obtain ⟨a, b, c⟩ := low_spec hx
    exact up a (down b (up c (D.centre.trans E.centre.symm)))
  funext x
  by_cases hx : Interior x
  · exact h1 hx
  cases x with
  | vtx p => exact down (b := dia p) (.inr rfl) (h1 trivial)
  | bed p => exact down (b := tr1 p) (.inr rfl) (h1 trivial)
  | _ => exact (hx trivial).elim

variable (g : Q → SCell vc ec hc) (h : P → Q) (hm : Monotone h)
  (hp : ∀ p, g (h p) = f p)

def mapPole : PolygonCoverPole hc g := ⟨h v.1, (hp v.1).trans v.2⟩

/-- Mapping every actual polygon position through a map of covers preserves
the complete disk diagram. -/
def map : CoveredPolygon hc g (mapPole hc f g h hp (v := v)) :=
  ⟨h ∘ D.L, hm.comp D.mono, fun x => (hp _).trans (D.proj x), congrArg h D.centre⟩

theorem map_cellularFundamental (hs : StrictMono h) :
    (D.map hc f g h hm hp).cellularFundamental =
      chain2 (strictOrderCxMap h hs) D.cellularFundamental := by
  erw [cellularFundamental, (by
    apply ordNerveChain2_injective
    erw [ordNerveChain2_decode (D.map hc f g h hm hp).fundamental_mem_inc,
      (D.map hc f g h hm hp).fundamental_degree, ordNerveChain2_chain2,
      ordNerveChain2_decode D.fundamental_mem_inc, D.fundamental_degree,
      (by
        rw [fundamental, fundamental, Nerve.cmap_comp]
        rfl : (D.map hc f g h hm hp).fundamental = Nerve.cmap h D.fundamental)] : decodeOrdNerve2 _ =
      chain2 (orderCxMap h hs.monotone) (decodeOrdNerve2 D.fundamental)), normalizeOrdChain2_strict_map]
  rfl

end CoveredPolygon

/-- Canonical lifted polygon fillings are natural under genuine strict maps of
surface covers. No equivariant choice is imposed on interval lifts. -/
theorem polygonCoverFilling_map
    (g : Q → SCell vc ec hc) (hg : IsPosetCover g)
    (h : P → Q) (hs : StrictMono h) (hp : ∀ p, g (h p) = f p)
    (v : PolygonCoverPole hc f) :
    chain2 (strictOrderCxMap h hs) (polygonCoverFilling hc f hf v) =
      polygonCoverFilling hc g hg ⟨h v.1, (hp v.1).trans v.2⟩ := by
  let D := coveredPolygon hc f hf v
  erw [← CoveredPolygon.map_cellularFundamental hc f D g h hs.monotone hp hs]
  exact CoveredPolygon.cellularFundamental_unique hc g hg _ _

/-- With an actual transitive deck parametrization of the pole fibre, the
finite sheet coefficient is precisely a group-ring multiple of one canonical
polygon filling. -/
theorem polygonRelative_eq_deck_sum (hd : PolygonData vc ec)
    {G : Type} [Group G] (deck : G → P ≃o P)
    (hdeck : ∀ g p, f (deck g p) = f p)
    (v : PolygonCoverPole hc f) (e : G ≃ PolygonCoverPole hc f)
    (he : ∀ g, (e g).1 = deck g v.1)
    (c : StrictOrdTri P →₀ ℤ) (hrel : PolygonRelativeChain hc f c) :
    c = Finsupp.linearCombination ℤ
      (fun g : G => chain2 (strictOrderCxMap (deck g) (deck g).strictMono)
        (polygonCoverFilling hc f hf v))
      (polygonCoverGroupCoefficient hc f hf e.symm c).coeff := by
  have hsum a :
      polygonCoverReconstruct hc f hf a = Finsupp.linearCombination ℤ
        (fun g  => chain2 (strictOrderCxMap _ (deck g).strictMono)
          (polygonCoverFilling hc f hf v)) (Finsupp.mapDomain e.symm a) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp_all
    | single w n =>
      erw [Finsupp.linearCombination_single,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        polygonCoverFilling_map hc f hf f hf _
          _ (hdeck _) v]
      grind [strictOrderCx]
  exact (by
    apply polygonRelative_ext hc hd f hf c _ hrel (polygonCoverReconstruct_relative hc f hf _)
    symm
    apply polygonCoverReconstruct_coefficients hc f hf
    have := hd.three_le
    omega : c = polygonCoverReconstruct hc f hf (polygonCoverPoleCoefficients hc f hf c)).trans
    (hsum _)

end
end FiniteChains.Davis
namespace FiniteChains.Davis.CoveredPolygon
open RACG Mirror Comb Cell
open scoped Classical
/-! The boundary of the explicit subdivided polygon is its actual lifted
boundary path, with all sheets retained. Pending final Lean verification. -/
variable {κ ι P : Type} {M : ℕ} [NeZero M] [PartialOrder P]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  (f : P → SCell vc ec hc) (hf : IsPosetCover f)
  {v : PolygonCoverPole hc f} (D : CoveredPolygon hc f v)

def subdivisionBoundaryEdge (p : Fin M) :
    List ((orderCx (NeSpx (cmpRel P))).E × Bool) :=
  edgeHop (D.ve p) ++ revPath (edgeHop (D.v1e p))

theorem subdivisionBoundaryEdge_isPath (p : Fin M) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryEdge hc f p) (spx1 (D.V p)) (spx1 (D.V (p + 1))) :=
  (isPath_edgeHop _).append (isPath_revPath (isPath_edgeHop _))

def subdivisionBoundaryPath : ℕ → List ((orderCx (NeSpx (cmpRel P))).E × Bool)
  | 0 => []
  | n + 1 => subdivisionBoundaryPath n ++ D.subdivisionBoundaryEdge hc f (cyc M n)

theorem subdivisionBoundaryPath_isPath (n : ℕ) :
    IsPath (orderCx (NeSpx (cmpRel P))).src (orderCx (NeSpx (cmpRel P))).tgt
      (D.subdivisionBoundaryPath hc f n) (spx1 (D.V (cyc M 0))) (spx1 (D.V (cyc M n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih.append (D.subdivisionBoundaryEdge_isPath hc f _)
    rw [← cyc_succ] at h
    exact h

theorem subdivisionBoundaryEdge_projection (p : Fin M) :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryEdge hc f p) = bdEdge hc p := by
  simp  [subdivisionBoundaryEdge, edgeHop, edgeHopRev, hop, bdEdge, mapPath]
  simp  [ordPos, ordNeg, orderCxMap,
    D.projV, D.projE]
  grind

theorem subdivisionBoundaryPath_projection (n : ℕ) :
    mapPath (orderCxMap (barycentricMap f hf.mono) (barycentricMap_monotone f hf.mono))
      (D.subdivisionBoundaryPath hc f n) = bdPath hc n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [subdivisionBoundaryPath, mapPath_append, ih,
      D.subdivisionBoundaryEdge_projection hc f hf, bdPath]

theorem subdivisionFundamental_boundary :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 (decodeOrdNerve2 D.fundamental)) =
      pathChain (D.subdivisionBoundaryPath hc f M) := by
  rw [barycentricChain2_boundary, D.decodedFundamental_boundary,
    (by
      have hstep p :
          pathChain (D.subdivisionBoundaryEdge hc f p) =
            barycentricChain1 (Finsupp.single ⟨(D.V p, D.E p), D.ve p⟩ 1 -
              Finsupp.single ⟨(D.V _, D.E p), D.v1e p⟩ 1) := by
        rw [subdivisionBoundaryEdge, pathChain_append, pathChain_revPath]
        simp [edgeHop, hop, pathChain, ordPos, ordNeg, barycentricChain1,
          barycentricEdge, sub_eq_add_neg]
      have hpath n : pathChain (D.subdivisionBoundaryPath hc f n) =
          ∑ k ∈ Finset.range n, pathChain (D.subdivisionBoundaryEdge hc f (cyc M k)) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [subdivisionBoundaryPath, pathChain_append, ih, Finset.sum_range_succ]
      have hcyc i : cyc M i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hpath, ← Fin.sum_univ_eq_sum_range, boundaryEdges]
      simp_all : barycentricChain1 D.boundaryEdges =
      pathChain (D.subdivisionBoundaryPath hc f M))]

end FiniteChains.Davis.CoveredPolygon
section
end
