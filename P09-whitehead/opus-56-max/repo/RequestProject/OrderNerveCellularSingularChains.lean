module

public import RequestProject.OrderNerveTwoComplex
public import RequestProject.PresPosetGroupEquiv

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
namespace FiniteChains.Comb.IsPosetCover
open CategoryTheory Simplicial Topology
open scoped Classical
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A poset cover reflects order in every common upper interval. -/
theorem le_of_le_above (hf : IsPosetCover f) {a b v : P}
    (ha : v ≤ a) (hb : v ≤ b) (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a _ h
  have hc  := hf.up_inj (ha.trans hac) hb hfc
  grind

/-- The actual realized map of a poset cover is surjective. -/
theorem realizationMap_surjective (hf : IsPosetCover f) :
    Function.Surjective (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨n, s, z, hx⟩ := orderNerveRealizationSimplex_jointly_surjective Q x
  obtain ⟨t, ht⟩ := (by
    obtain ⟨a, ha⟩ := hf.surj (s.obj 0)
    choose b hb hfb using (by
      intro i
      obtain ⟨b, hb, _⟩ := hf.up a (s.obj i) (by
        rw [ha]
        exact leOfHom (s.map (homOfLE (Fin.zero_le i)))) <;> grind : ∀ i, ∃ b, a ≤ b ∧ f b = s.obj i)
    let t : (nerve P).obj _ :=
      { obj := b
        map := fun h => homOfLE (hf.le_of_le_above (hb _) (hb _) (by
          rw [hfb, hfb]
          exact leOfHom (s.map h))) }
    exact ⟨t, CategoryTheory.Functor.ext hfb⟩ : ∃ t : (nerve P).obj (Opposite.op n), (nerveMap hf.mono.functor).app _ t = s)
  refine ⟨orderNerveRealizationSimplex P t z, ?_⟩
  have he := congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf.mono t)
  simp_all

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (v : P) (j : J) (hv : f v = apexOf w j)

/-- The actual attaching circle is the lower interval of each lifted relator apex. -/
def presCoverConeCircleOrderIso : StrictBelow v ≃o RelatorCircle w j :=
  (hf.lowerIntervalOrderIso v).trans
    ((strictBelowCongr hv).trans (relatorCircleOrderIso w j).symm)

def presCoverConeCircleHom :
    Hom (strictOrderCx (StrictBelow v)) (strictOrderCx (RelatorCircle w j)) :=
  strictOrderCxMap (presCoverConeCircleOrderIso w f hf v j hv)
    (presCoverConeCircleOrderIso w f hf v j hv).strictMono

def presCoverConeCircleChain (c : StrictOrdTri P →₀ ℤ) :
    StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  chain1 (presCoverConeCircleHom w f hf v j hv) (strictTopLinkChain v c)

/-- Actual presentation-cover two-cycles yield actual finite attaching-circle one-cycles. -/
theorem presCoverConeCircleChain_cycle (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j))
      (presCoverConeCircleChain w f hf v j hv c) = 0 := by
  change Comb.bdry1 _
    (chain1 _ _) = 0
  rw [bdry1_chain1, presCover_cone_link_cycle w f hf v j hv c hc, map_zero]

/-- The transported circle coefficient is the coefficient of the genuine lifted triangle. -/
theorem presCoverConeCircleChain_apply (c : StrictOrdTri P →₀ ℤ)
    (e : StrictOrdEdge (StrictBelow v)) :
    presCoverConeCircleChain w f hf v j hv c
      ((presCoverConeCircleHom w f hf v j hv).onE e) =
        c (strictConeTriangle v e) := (strictOrderCxMap_chain1_apply
    _
    _
    (presCoverConeCircleOrderIso w f hf v j hv).injective
    _ e).trans (strictTopLinkChain_apply v c e)

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)

/-- Actual two-cycles are detected by one genuine coefficient at each lifted relator apex. -/
theorem presCover_cycles_eq_of_first_coefficients
    (hpos : ∀ j, 0 < (w j).length) (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ (v : P) (j : J) (hv : f v = apexOf w j),
      presCoverConeCircleChain w f hf v j hv c
        (relatorCircleEdge0 w j ⟨0, hpos j⟩) =
      presCoverConeCircleChain w f hf v j hv d
        (relatorCircleEdge0 w j ⟨0, hpos j⟩)) : c = d := by
  apply presCover_cycles_eq_of_cone_coefficients w f hf c d hc hd
  intro t ht
  cases hft : f t.1.2.2 with
  | inl x =>
    exfalso
    apply ht
    exact ⟨x, hft.symm⟩
  | inr j =>
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    exact (by
      have heq := congrArg
        (fun z => z ((presCoverConeCircleHom w f hf t.1.2.2 j hft).onE e)) (relatorCircle_cycle_ext w j
        _
        _
        (presCoverConeCircleChain_cycle w f hf t.1.2.2 j hft c hc)
        (presCoverConeCircleChain_cycle w f hf t.1.2.2 j hft d hd) (hpos j) (he _ j hft))
      grind [presCoverConeCircleChain_apply] : c (strictConeTriangle t.1.2.2 e) = d (strictConeTriangle t.1.2.2 e))

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)

/-- Actual lifted relator apices, with their actual relator label. -/
def PresCoverRelator := {p : P × J // f p.1 = apexOf w p.2}

/-- The distinguished actual cone triangle over the first left attaching-circle incidence. -/
def presCoverRelatorTriangle (p : PresCoverRelator w f) : StrictOrdTri P :=
  strictConeTriangle p.1.1
    ((strictOrderEdgeEquiv
      (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)).symm
      (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))

theorem presCoverRelatorTriangle_injective :
    Function.Injective (presCoverRelatorTriangle w f hf hpos) := by
  intro p q he
  have hv : p.1.1 = q.1.1 := congrArg (fun t  => t.1.2.2) he
  have hj  := by
    apply Sum.inr_injective
    exact p.2.symm.trans ((congrArg f hv).trans q.2)
  apply Subtype.ext
  grind

/-- A genuine finite triangle chain yields a genuine finitely supported relator chain. -/
def presCoverRelatorChain :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PresCoverRelator w f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom
    (presCoverRelatorTriangle_injective w f hf hpos)).toIntLinearMap

theorem presCoverRelatorChain_apply (c : StrictOrdTri P →₀ ℤ)
    (p : PresCoverRelator w f) :
    presCoverRelatorChain w f hf hpos c p = c (presCoverRelatorTriangle w f hf hpos p) := rfl

theorem presCoverRelatorChain_circle (c : StrictOrdTri P →₀ ℤ)
    (p : PresCoverRelator w f) :
    presCoverRelatorChain w f hf hpos c p =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
        (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩) := by
  let e := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2 c
    (e.symm (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))
  change _ = c (presCoverRelatorTriangle w f hf hpos p) at he
  rw [presCoverRelatorChain_apply, ← he]
  change presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
    (e _) = _
  simp

/-- The actual relator coordinates detect genuine two-cycles. -/
theorem presCoverRelatorChain_cycle_injective (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : presCoverRelatorChain w f hf hpos c = presCoverRelatorChain w f hf hpos d) :
    c = d := by
  apply presCover_cycles_eq_of_first_coefficients w f hf hpos c d hc hd
  intro v j hv
  have h := congrArg (fun z => z ⟨(v, j), hv⟩) he
  grind [presCoverRelatorChain_circle]

/-- The genuine strict two-cycle module embeds linearly in actual lifted-relator chains. -/
def presCoverCycleRelatorLinear :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) →ₗ[ℤ] (PresCoverRelator w f →₀ ℤ) :=
  (presCoverRelatorChain w f hf hpos).comp
    (LinearMap.ker (Comb.bdry2 (strictOrderCx P))).subtype

theorem presCoverCycleRelatorLinear_injective :
    Function.Injective (presCoverCycleRelatorLinear w f hf hpos) := by
  intro c d he
  apply Subtype.ext
  exact presCoverRelatorChain_cycle_injective w f hf hpos c.val d.val
    (LinearMap.mem_ker.mp c.property) (LinearMap.mem_ker.mp d.property) he

end FiniteChains.PresModel
section
namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

theorem strictBelowCongr_val {a b : P} (h : a = b) (p : StrictBelow a) :
    (strictBelowCongr h p).val = p.val := by
  cases h
  rfl
end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (v : P) (j : J) (hv : f v = apexOf w j)

/-- The actual inverse circle coordinates project to the actual attaching-circle vertex. -/
theorem presCoverConeCircleOrderIso_symm_projection (x : RelatorCircle w j) :
    f ((presCoverConeCircleOrderIso w f hf v j hv).symm x).val = iCirc w x.val := by
  have hx := congrArg (fun y => (relatorCircleOrderIso w j y).val)
    ((presCoverConeCircleOrderIso w f hf v j hv).apply_symm_apply x)
  change (relatorCircleOrderIso w j
    ((relatorCircleOrderIso w j).symm
      (strictBelowCongr hv _))).val =
    _ at hx
  rw [OrderIso.apply_symm_apply, strictBelowCongr_val] at hx
  exact hx

/-- The actual first incidence triangle of a nonempty presentation relator. -/
def presRelatorFirstTriangle (hpos : ∀ j, 0 < (w j).length) (j : J) :
    StrictOrdTri (PresPos w) :=
  strictConeTriangle (apexOf w j)
    ((strictOrderEdgeEquiv (relatorCircleOrderIso w j))
      (relatorCircleEdge0 w j ⟨0, hpos j⟩))

/-- The coordinate triangle lies over the genuine first relator incidence triangle. -/
theorem presCoverRelatorTriangle_projection (hpos : ∀ j, 0 < (w j).length)
    (p : PresCoverRelator w f) :
    (strictOrderCxMap f hf.strictMono).onF (presCoverRelatorTriangle w f hf hpos p) =
      presRelatorFirstTriangle w hpos p.1.2 := by
  apply Subtype.ext
  apply Prod.ext
  · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
      _
  · apply Prod.ext
    · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
        _
    · exact p.2

end FiniteChains.PresModel

end
section
namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem strictOrderCxMap_onF_injective (k : P → Q) (hm : StrictMono k)
    (hi : Function.Injective k) : Function.Injective (strictOrderCxMap k hm).onF := by
  intro t s he
  apply Subtype.ext
  apply Prod.ext
  · exact hi (congrArg (fun r  => r.1.1) he)
  · apply Prod.ext
    · exact hi (congrArg (fun r  => r.1.2.1) he)
    · exact hi (congrArg (fun r  => r.1.2.2) he)
end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (w : J → List (α × Bool)) (f : P → PresPos w) (hf : IsPosetCover f)
  (hpos : ∀ j, 0 < (w j).length)

/-- The distinguished coordinate triangle is the unique triangle over its actual
first incidence with its actual apex. -/
theorem presCoverRelatorTriangle_unique (p : PresCoverRelator w f) (t : StrictOrdTri P)
    (ht : (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hpos p.1.2)
    (hv : t.1.2.2 = p.1.1) : t = presCoverRelatorTriangle w f hf hpos p := by
  let r := presCoverRelatorTriangle w f hf hpos p
  have he  :=
    ht.trans (presCoverRelatorTriangle_projection w f hf hpos p).symm
  exact Subtype.ext (Prod.ext (hf.down_inj (a := p.1.1)
    (hv ▸ (t.2.1.le.trans t.2.2.le)) (r.2.1.le.trans r.2.2.le) (congrArg (fun s  => s.1.1) he)) (Prod.ext (hf.down_inj (a := p.1.1) (hv ▸ t.2.2.le) r.2.2.le (congrArg (fun s  => s.1.2.1) he)) hv))

end FiniteChains.PresModel

end
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

end FiniteChains.PresModel
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular

end FiniteChains.Comb
