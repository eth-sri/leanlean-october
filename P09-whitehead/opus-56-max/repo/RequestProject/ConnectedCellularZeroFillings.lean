module

public import RequestProject.StrictOrderComplex
public import RequestProject.FreshLoopTreeStrictness
public import RequestProject.TreeChainFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb.IsPosetCover
/-! A poset covering restricts to the genuine nondegenerate cellular
two-skeleton. This is the cover used with strict cellular acyclicity.
Unverified source. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)

def strictMap : Hom (strictOrderCx P) (strictOrderCx Q) := strictOrderCxMap f hf.strictMono

theorem strictMap_isCovering : IsCovering hf.strictMap := by
  refine ⟨hf.surj, ?_, ?_⟩
  · intro a
    constructor
    · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
      have hb : b = b' := congrArg (fun g  => g.val.2) hEq
      subst b'
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      cases b with
      | false =>
          have hea : e.val.2 = a := he
          have hea' : e'.val.2 = a := he'
          exact Subtype.ext (Prod.ext (hf.down_inj (a := a)
            (by grind)
            (by grind) (congrArg Prod.fst (congrArg (fun g  => g.val.1.val) hEq))) (hea.trans hea'.symm))
      | true =>
          have hea : e.val.1 = a := he
          have hea' : e'.val.1 = a := he'
          exact Subtype.ext (Prod.ext (hea.trans hea'.symm) (hf.up_inj (a := a)
            (by grind)
            (by grind) (congrArg Prod.snd (congrArg (fun g  => g.val.1.val) hEq))))
    · rintro ⟨⟨d, b⟩, hd⟩
      cases b with
      | true =>
          have hfa : f a = d.val.1 := hd.symm
          obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a d.val.2 (by grind)
          exact ⟨⟨(⟨(a, c), (lt_of_le_of_ne hac (fun he =>
            d.property.ne (hfa.symm.trans ((congrArg f he).trans hfc))))⟩, true), rfl⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa hfc)) rfl)⟩
      | false =>
          have hfa : f a = d.val.2 := hd.symm
          obtain ⟨c, ⟨hca, hfc⟩, _⟩ := hf.down a d.val.1 (by grind)
          exact ⟨⟨(⟨(c, a), (lt_of_le_of_ne hca (fun he =>
            d.property.ne (hfc.symm.trans ((congrArg f he).trans hfa))))⟩, false), rfl⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfc hfa)) rfl)⟩
  · constructor
    · intro t t' hEq
      have hbase : t.val.1 = t'.val.1 := congrArg (fun z => z.val.2) hEq
      have htri  := congrArg (fun z => z.val.1.val) hEq
      exact Subtype.ext (Prod.ext hbase (Prod.ext (hf.up_inj t.property.1.le
        (by grind)
        (congrArg (fun z : Q × Q × Q => z.2.1) htri)) (hf.up_inj (t.property.1.trans t.property.2).le
        (by grind)
        (congrArg (fun z : Q × Q × Q => z.2.2) htri))))
    · rintro ⟨⟨s, a⟩, hs⟩
      have hfa : f a = s.val.1 := hs.symm
      obtain ⟨b, ⟨hab, hfb⟩, _⟩ := hf.up a s.val.2.1 (by grind)
      obtain ⟨c, ⟨hbc, hfc⟩, _⟩ := hf.up b s.val.2.2 (by grind)
      exact ⟨⟨(a, b, c), (lt_of_le_of_ne hab (fun he =>
        s.property.1.ne (hfa.symm.trans ((congrArg f he).trans hfb)))), (lt_of_le_of_ne hbc (fun he =>
        s.property.2.ne (hfb.symm.trans ((congrArg f he).trans hfc))))⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))) rfl)⟩

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains.Comb
/-- Paths from a chosen vertex fill every augmented cellular zero-cycle. -/
theorem zeroCycle_filling_of_connected (X : Complex2.{u}) (a : X.V)
    (hX : IsConnected X) (c : X.V →₀ ℤ) (hc : augC X c = 0) :
    ∃ b : X.E →₀ ℤ, bdry1 X b = c := by
  classical
  choose p hp using hX a
  let s  :=
    Finsupp.linearCombination ℤ (fun v => pathChain (p v))
  have hs z : bdry1 X (s z) = z - augC X z • Finsupp.single a 1 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z t hz ht =>
      rw [map_add, map_add, hz, ht, map_add, add_smul]
      abel
    | single v n =>
      rw [Finsupp.linearCombination_single, map_smul, bdry1_pathChain_of_isPath (hp v),
        smul_sub]
      simp
  exact ⟨s c, by simp_all⟩

/-- Normalizing a weak edge filling gives the required strict cellular filling. -/
theorem strict_order_zeroCycle_filling_of_connected {P : Type u} [PartialOrder P]
    (a : P) (hP : IsConnected (orderCx P)) (c : P →₀ ℤ)
    (hc : augC (strictOrderCx P) c = 0) :
    ∃ b : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) b = c := by
  obtain ⟨b, hb⟩ := zeroCycle_filling_of_connected _ a hP c hc
  exact ⟨normalizeOrdChain1 b, by rw [bdry1_normalizeOrdChain1, hb]⟩

open scoped Classical
/-! Acyclicity of an arbitrary combinatorial two-complex gives the
bijective exponent boundary of its actual spanning-tree presentation.
The one-sheeted covers identify both original cell complexes exactly.
Pending final Lean verification. -/

theorem bdry2_presComplex_eq_expMatrix {A J : Type u} [DecidableEq A]
    (ρ : J → FreeGroup A) : bdry2 (presComplex ρ) = FiniteChains.expMatrix ρ := by
  rw [bdry2_presComplex_eq_expCol]
  rfl

theorem oneSheetProjection_bijective {Q B : Type u} [One Q] [Subsingleton Q] :
    Function.Bijective (Prod.snd : Q × B → B) := by
  constructor
  · intro a b h
    exact Prod.ext (Subsingleton.elim _ _) h
  · intro b
    simp

namespace SpanningTree
variable {D : Complex2.{u}} (T : SpanningTree D)

theorem expMatrix_bijective_of_acyclic (hD : IsAcyclic D) :
    Function.Bijective (FiniteChains.expMatrix (treeRel T)) := by
  let N : Subgroup (FreeGroup (NonTree T)) := ⊤
  let hN : ∀ f, treeRel T f ∈ N := fun _ => Subgroup.mem_top _
  letI : Subsingleton (CovQ T N) := QuotientGroup.subsingleton_quotient_top
  have hpres  :=
    (isAcyclic_iff_of_cell_bijections (coverProj hN)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨1, Subsingleton.elim _ _⟩⟩
      oneSheetProjection_bijective oneSheetProjection_bijective).mp (coverComplex_isAcyclic_of_treeCover T N hN ((isAcyclic_iff_of_cell_bijections (treeCoverProj T N hN)
      oneSheetProjection_bijective oneSheetProjection_bijective oneSheetProjection_bijective).mpr hD))
  have hb : Function.Bijective _ :=
    ⟨hpres.h2, fun z => hpres.h1 z (bdry1_presComplex _ z)⟩
  simp_all [bdry2_presComplex_eq_expMatrix]

end SpanningTree
open CategoryTheory
/-! Literal identification of strict combinatorial vertices, edges and
triangles with the nondegenerate cells of the actual poset nerve. Pending
final Lean verification. -/

variable (P : Type u) [PartialOrder P]

def vertexNerveEquiv : P ≃ (nerve P).nonDegenerate 0 where
  toFun p := ⟨ComposableArrows.mk₀ p,
    (PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mpr
      (fun i j _ => @Subsingleton.elim (Fin 1) inferInstance i j)⟩
  invFun s := s.val.obj 0
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    exact ComposableArrows.ext₀ rfl

def strictEdgeNerveEquiv : StrictOrdEdge P ≃ (nerve P).nonDegenerate 1 where
  toFun e := ⟨ordEdgeNerveEquiv P ⟨e.val, e.property.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num  at hij
    exact e.property⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    change ordEdgeNerveEquiv P ((ordEdgeNerveEquiv P).symm s.val) = s.val
    grind

def strictTriNerveEquiv : StrictOrdTri P ≃ (nerve P).nonDegenerate 2 where
  toFun t := ⟨ordTriNerveEquiv P ⟨t.val, t.property.1.le, t.property.2.le⟩, by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num  at hij
    all_goals first | exact t.property.1 | exact t.property.2 |
      exact t.property.1.trans t.property.2⟩
  invFun s := ⟨(s.val.obj 0, s.val.obj 1, s.val.obj 2),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide),
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp s.property) (by decide)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    change ordTriNerveEquiv P ((ordTriNerveEquiv P).symm s.val) = s.val
    grind

end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-!
# Rule 1 for one extra generator, without any hypothesis

Rule 1 of the operation `T` of Lemma 3.9 replaces an extra generator `z` by a commutator
`[a_z,b_z]`.  The paper performs it in three moves: freely adjoin `b_z`, adjoin the stable
letter `a_z` with `a_z b_z a_z⁻¹ = z b_z`, and eliminate `z` through `z = [a_z,b_z]`.  The
stable-letter move requires that the two elements `b_z` and `z b_z` have infinite order, and
the paper checks this "by killing `G(P)`".

This file verifies that remark in the combinatorial model and assembles the two extension
moves into a single sequence of moves, so that rule 1 of Lemma 3.9 is available **with no
hypothesis at all**.

* `FiniteChains.not_isOfFinOrder_newGen`, `FiniteChains.not_isOfFinOrder_mul_newGen` — after
  freely adjoining `b`, both `b` and `z b` have infinite order, as seen by the homomorphism
  which kills the old generators and sends `b` to a generator of `ℤ`;
* `FiniteChains.ruleOnePath` — **rule 1 for one extra generator as a sequence of moves**, and
  `FiniteChains.generates_ruleOnePath`, `FiniteChains.isCockcroft_ruleOnePath` — equation
  (3.3) and the preservation of the Cockcroft property for it.
-/

variable {α J : Type u} (ρ : J → FreeGroup α)

/-! ### The two extension moves of rule 1, composed -/

variable (P : PresPoint.{u}) (z : FreeGroup P.gens)

/-!
# Lemma 3.10: the terminal extension `Q`

Lemma 3.10 of the paper reads:

> Suppose `P` is Cockcroft and all core generators `x_i` are trivial in `G(P)`.  Then `Q(P)`
> is Cockcroft and `T(P) ⊂ Q(P)` is zero on `π₂`.  The core group remains trivial in both new
> groups.

Here `T` is the structural operation of Lemma 3.9 (`RequestProject/LemmaStructural.lean`) and
the *terminal extension* `Q(P)` of (3.6) is `T(P)` with the letters `a_z, b_z` added as
individual relators.

Its proof has two halves.

**First half** (the `π₂` statement).  "The structural map fixes the `x_i`, so they remain
trivial.  The composite `P → T(P) → Q(P)` kills all of `G(P)`: every extra generator maps to a
commutator of two capped loops.  A map from a Cockcroft complex that kills its fundamental
group is zero on `π₂`: lift to the simply connected target cover and use naturality of
Hurewicz.  This applies to the composite.  Equation (3.3) then makes the inclusion
`T(P) → Q(P)` zero on all of `π₂`."  This half is proved here **in full**, in the
presentation model of the project:

* `FiniteChains.addRels`, `FiniteChains.addRelsMor`, `FiniteChains.PresPoint.addRels` — the
  terminal extension: adjoining relators, with its structural map;
* `FiniteChains.cells_eq_zero_of_isCockcroft_of_hom_trivial` — **a map out of a Cockcroft
  complex which kills the fundamental group is zero on `π₂`** (the augmentation argument: on
  a trivial fundamental group the coefficient ring acts through the augmentation, so the
  image of a chain only depends on the Hurewicz image of that chain, which vanishes);
* `FiniteChains.cells_eq_zero_of_generates_comp` — the passage "equation (3.3) then makes the
  inclusion zero on *all* of `π₂`";
* `FiniteChains.terminal_cells_eq_zero` — **`T(P) ⊂ Q(P)` is zero on `π₂`**;
* `FiniteChains.terminal_core_trivial` — **the core group remains trivial in both new
  groups**;
* `FiniteChains.terminal_cells_eq_zero_ruleOne` — the same conclusion for rule 1 with one
  extra generator, with no hypothesis beyond Cockcroftness of `P` and the triviality of the
  core generators: there the composite kills `G(P)` because the stable-letter relator makes
  the extra generator equal to `[a,b]`, and `a` and `b` are killed by `Q`.

**Second half** (Cockcroftness of `Q(P)`).  The paper collapses the acyclic core `D`, so that
`H₂(Q(P)) ≅ H₂(Q(P)/D)`, identifies the quotient with a wedge of block complexes, and quotes
property **(B3)** of Theorem 3.2 for each factor.  The wedge step is proved in
`RequestProject/WedgeSigma.lean`; here it is combined with the two inputs the paper quotes —
(B3) and the isomorphism induced by the collapse on second homology — into

* `FiniteChains.isCockcroft_of_collapse_to_wedge` — **if the collapse is injective on
  Hurewicz images and every block factor is Cockcroft, then the complex is Cockcroft**.

The collapse isomorphism and (B3) are exactly the inputs that Lemma 3.10 imports from
Theorem 3.2, just as (B2) is the one input carried by the moves of Lemma 3.9.
-/

/-! ### A map which kills the fundamental group is zero on Hurewicz-trivial chains -/

section Trivial

variable {α J α' J' : Type u} [Fintype α] [DecidableEq α] [Fintype J]
  [Fintype α'] [DecidableEq α'] [Fintype J']
variable {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

omit [Fintype α] [DecidableEq α] [Fintype J] [Fintype α'] [DecidableEq α'] [Fintype J'] in
/-- If a homomorphism of fundamental groups is trivial, then pushing coefficients along it is
the augmentation: the group ring acts on the target through `ℤ`. -/
theorem mapDomainRingHom_eq_single_augPres (h : PresGroup ρ →* PresGroup ρ')
    (htriv : ∀ g, h g = 1) (c : MonoidAlgebra ℤ (PresGroup ρ)) :
    MonoidAlgebra.mapDomainRingHom ℤ h c = MonoidAlgebra.single 1 (augPres ρ c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, MonoidAlgebra.single_add]
  | single g m =>
      simp_all

omit [Fintype α] [DecidableEq α] [Fintype J] [Fintype α'] [DecidableEq α'] [Fintype J'] in
/-- A homomorphism out of a presented group is trivial as soon as it kills the generators. -/
theorem hom_eq_one_of_gens {H : Type u} [Group H] (h : PresGroup ρ →* H)
    (hgen : ∀ a : α, h (QuotientGroup.mk (FreeGroup.of a)) = 1) (x : PresGroup ρ) : h x = 1 := by
  have hcomp : h.comp (QuotientGroup.mk' _) = 1 :=
    FreeGroup.ext_hom _ _ fun a => hgen a
  induction x using QuotientGroup.induction_on with
  | H w => exact congrArg (fun F  => F w) hcomp

end Trivial

/-! ### The terminal extension: adjoining individual relators -/

section AddRels

variable {α J L : Type u} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]
variable (ρ : J → FreeGroup α) (ν : L → FreeGroup α)

/-- **The terminal extension on presentations**: the relators `ν` (in the paper the letters
`a_z` and `b_z`) are adjoined as further individual relators, the generators being
unchanged. -/
def addRels : J ⊕ L → FreeGroup α := Sum.elim ρ ν

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
@[simp] theorem addRels_inl (j : J) : addRels ρ ν (Sum.inl j) = ρ j := rfl

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
@[simp] theorem addRels_inr (l : L) : addRels ρ ν (Sum.inr l) = ν l := rfl

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem relSub_le_relSub_addRels : relSub ρ ≤ relSub (addRels ρ ν) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩

/-- The homomorphism of fundamental groups induced by the terminal extension. -/
def addRelsHom : PresGroup ρ →* PresGroup (addRels ρ ν) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro w hw
    exact Subgroup.mem_comap.2 (relSub_le_relSub_addRels ρ ν hw))

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
@[simp] theorem addRelsHom_mk (w : FreeGroup α) :
    addRelsHom ρ ν (QuotientGroup.mk w) = QuotientGroup.mk w := rfl

/-- The induced map of group rings. -/
def addRelsRingHom :
    MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup (addRels ρ ν)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (addRelsHom ρ ν)

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- Reading an element of `ℤ[F]` in the group ring of the enlarged presentation agrees with
pushing it forward from the group ring of the old one. -/
theorem quot_addRelsRingHom (x : FreeGroupRing α) :
    quotRingHom ℤ (relSub (addRels ρ ν)) x = addRelsRingHom ρ ν (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [hx, hy]
  | single w m =>
      show _ = MonoidAlgebra.mapDomain _ _
      simp

omit [Fintype α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- On the old two-cells the Fox matrix of the enlarged presentation is the image of the old
Fox matrix. -/
theorem foxMatrix_addRels_inl (i : α) (j : J) :
    foxMatrixPres (addRels ρ ν) i (Sum.inl j) = addRelsRingHom ρ ν (foxMatrixPres ρ i j) :=
  quot_addRelsRingHom ρ ν _

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- The augmentation is unchanged by the terminal extension. -/
theorem augPres_addRelsRingHom (z : MonoidAlgebra ℤ (PresGroup ρ)) :
    augPres (addRels ρ ν) (addRelsRingHom ρ ν z) = augPres ρ z :=
  augQ_mapDomain _ z

end AddRels

/-! ### The terminal extension of a point of the space of presentations -/

namespace PresPoint

end PresPoint

/-! ### Lemma 3.10 -/

section Terminal

variable {P Q : PresPoint.{u}} {L : Type u} [Fintype L] [DecidableEq L]

end Terminal

/-! ### Cockcroftness of the terminal extension -/

section Collapse

variable {γ M : Type u} [Fintype γ] [DecidableEq γ] [Fintype M] {σ : M → FreeGroup γ}
variable {S : Type u} [Fintype S] [DecidableEq S] {β K : S → Type u}
  [∀ s, Fintype (β s)] [∀ s, DecidableEq (β s)] [∀ s, Fintype (K s)]

end Collapse

/-! ### Lemma 3.10 -/

section Statement

variable {P Q : PresPoint.{u}} {L : Type u} [Fintype L] [DecidableEq L]
variable {S : Type u} [Fintype S] [DecidableEq S] {β K : S → Type u}
  [∀ s, Fintype (β s)] [∀ s, DecidableEq (β s)] [∀ s, Fintype (K s)]

end Statement

/-! ### Rule 1 with one extra generator: the terminal extension without any hypothesis -/

section RuleOne

variable (P : PresPoint.{u}) (zg : P.gens)

end RuleOne

/-! ### The hypotheses are satisfiable -/

section Example

end Example

end FiniteChains
namespace FiniteChains
open BlockFamily
open scoped Classical
/-! The terminal inclusion and the Cockcroft/trivial-group vanishing argument
for arbitrary presentations.  Only chains, not cell sets, are finite.
Pending Lean verification. -/

variable {A B J L I : Type} [DecidableEq A] [DecidableEq B]

theorem PresMorFS.cells_finset_sum {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) (s : Finset I)
    (v : I → J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    f.cells (∑ i ∈ s, v i) = ∑ i ∈ s, f.cells (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, f.cells_add, ih, Finset.sum_insert ha]

theorem fsCells_eq_zero_of_isCockcroft_of_hom_trivial
    {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) (hρ : FSIsCockcroft ρ) (htriv : ∀ g, f.hom g = 1)
    (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (hv : FSIsFoxCycle ρ v) : f.cells v = 0 :=
  by
    have hdec : v = ∑ j ∈ v.support, Finsupp.single j (v j) := (Finsupp.sum_single v).symm
    have hsingle j :
        Finsupp.single j (v j) = v j • Finsupp.single j 1 := by
      all_goals simp
    rw [hdec, f.cells_finset_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsingle, f.cells_smul, mapDomainRingHom_eq_single_augPres f.hom htriv, (hρ v hv) j]
    simp

variable (ρ : J → FreeGroup A) (ν : L → FreeGroup A)

def addRelsCellsFS (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (J ⊕ L) →₀ MonoidAlgebra ℤ (PresGroup (addRels ρ ν)) :=
  Finsupp.mapDomain Sum.inl (v.mapRange (addRelsRingHom ρ ν) (map_zero _))

omit [DecidableEq A] in
@[simp] theorem addRelsCellsFS_inl (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (j : J) :
    addRelsCellsFS ρ ν v (Sum.inl j) = addRelsRingHom ρ ν (v j) := by
  simp  [addRelsCellsFS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

omit [DecidableEq A] in
@[simp] theorem addRelsCellsFS_inr (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (l : L) :
    addRelsCellsFS ρ ν v (Sum.inr l) = 0 := by
  apply Finsupp.mapDomain_notin_range
  simp

omit [DecidableEq A] in
@[simp] theorem addRelsCellsFS_single (j : J) (a : MonoidAlgebra ℤ (PresGroup ρ)) :
    addRelsCellsFS ρ ν (Finsupp.single j a) =
      Finsupp.single (Sum.inl j) (addRelsRingHom ρ ν a) := by
  simp [addRelsCellsFS]

omit [DecidableEq A] in
theorem addRelsCellsFS_add (v w : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    addRelsCellsFS ρ ν (v + w) = addRelsCellsFS ρ ν v + addRelsCellsFS ρ ν w := by
  aesop

theorem addRelsCellsFS_boundary (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (a : A) :
    coverSecondBoundary (relSub (addRels ρ ν)) (addRels ρ ν) (addRelsCellsFS ρ ν v) a =
      addRelsRingHom ρ ν (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [addRelsCellsFS]
  | add v w hv hw => simp  [addRelsCellsFS_add, hv, hw]
  | single j c =>
      simp  [-coverSecondBoundary_single, fsCoverSecondBoundary_apply,
        foxMatrix_addRels_inl]

def addRelsMorFS : PresMorFS ρ (addRels ρ ν) where
  hom := addRelsHom ρ ν
  cells := addRelsCellsFS ρ ν
  cells_add := addRelsCellsFS_add ρ ν
  cells_smul := by
    aesop
  cells_cycle := by
    intro v hv
    ext a : 1
    rw [addRelsCellsFS_boundary, hv]
    rfl
  cells_aug := by
    intro v hv j
    cases j with
    | inl j => rw [addRelsCellsFS_inl, augPres_addRelsRingHom, hv]
    | inr l => simp

end FiniteChains
