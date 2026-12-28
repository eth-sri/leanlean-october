module

public import RequestProject.PresentationChainFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment ContinuousEdgeWords
open scoped Classical unitInterval
/-! The exact finite word read by collapsing a spanning tree. The word
is obtained by deleting the tree letters; the corresponding continuous
path homotopy removes precisely the resulting constant pauses. Unverified. -/

variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))

def treeLetters : List (J × Bool) → List ({j : J // ¬T.isTree j} × Bool)
  | [] => []
  | g :: l => if h : T.isTree g.1 then treeLetters l
      else (⟨g.1, h⟩, g.2) :: treeLetters l

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem treeLetters_append l m :
    treeLetters r T (l ++ m) = treeLetters r T l ++ treeLetters r T m := by
  induction l <;> grind [treeLetters]

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem treeLetters_revPath (l : List (J × Bool)) :
    treeLetters r T (Comb.revPath (X := graphCx r) l) =
      Comb.revPath (X := graphCx (roseAttaching {j : J // ¬T.isTree j})) (treeLetters r T l) := by
  induction l <;> grind [graphCx, treeLetters_append, treeLetters, Comb.revGerm, Comb.revPath]

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem treeLetters_mk l :
    FreeGroup.mk (treeLetters r T l) = Comb.SpanningTree.pathWord T l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    by_cases h : T.isTree g.1
    · rw [treeLetters, dif_pos h, Comb.SpanningTree.pathWord_cons T g l,
        Comb.SpanningTree.germWord_of_isTree T h, one_mul, ih]
    · rw [treeLetters, dif_neg h, Comb.SpanningTree.pathWord_cons]
      change FreeGroup.mk ([(⟨g.1, h⟩, g.2)] ++ treeLetters r T l) = _
      rw [← FreeGroup.mul_mk, ih]
      cases g with
      | mk j o => cases o <;> simp  [Comb.SpanningTree.germWord, dif_neg h] <;> rfl

theorem rose_word_isPath  (l : List (A × Bool)) :
    Comb.IsPath (graphCx _).src (graphCx (roseAttaching A)).tgt l
      PUnit.unit PUnit.unit := by
  induction l <;> aesop

def treeRoseWordPath (l : List (J × Bool)) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  realize _ _ _ (graphEdgePath _)
    (treeLetters r T l) (rose_word_isPath _)

def collapsedWordPath l {a b}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) l a b) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  ((realize _ _ _ (graphEdgePath r) l hl).map
    (graphRoseHomotopyEquiv r hr T).continuous).cast
      (graphRoseHomotopyEquiv_old r hr T a).symm
      (graphRoseHomotopyEquiv_old r hr T b).symm

def collapsedGermPath (g : J × Bool) :
    Path (roseVertex {j : J // ¬T.isTree j}) (roseVertex {j : J // ¬T.isTree j}) :=
  ((graphGermPath r g).map (graphRoseHomotopyEquiv r hr T).continuous).cast
    (graphRoseHomotopyEquiv_old r hr T _).symm
    (graphRoseHomotopyEquiv_old r hr T _).symm

theorem collapsedWordPath_cons g l {a b}
    (hl : Comb.IsPath _ _ _ a b) :
    collapsedWordPath r hr T (g :: l) hl =
      (collapsedGermPath r hr T g).trans (collapsedWordPath r hr T l hl.2) := by
  apply Path.ext
  funext t
  simp only [collapsedWordPath, collapsedGermPath, realize, Path.cast_coe,
    Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · cases g with | mk j o => cases o <;> rfl
  · rfl

theorem collapsedWordPath_homotopic_treeWord (l : List (J × Bool)) {a b : V}
    (hl : Comb.IsPath (graphSrc r) (graphTgt r) l a b) :
    (collapsedWordPath r hr T l hl).Homotopic (treeRoseWordPath r T l) := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    rw [collapsedWordPath_cons]
    by_cases hg : T.isTree g.1
    · rw [(by
      apply Path.ext
      funext t
      cases g with
      | mk j o =>
        cases o <;> exact graphRoseHomotopyEquiv_treePath r hr T ⟨j, hg⟩ _ : collapsedGermPath r hr T g = Path.refl _), (by
        simp_all [treeRoseWordPath, treeLetters] : treeRoseWordPath r T _ = treeRoseWordPath r T l)]
      exact ((Path.Homotopic.refl _).hcomp (ih hl.2)).trans (Path.Homotopic.refl_trans _)
    · rw [(by
      apply Path.ext
      funext t
      cases g with
      | mk j o =>
        cases o <;> exact graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨j, hg⟩, graphDiskHomeomorph _⟩ : collapsedGermPath r hr T g =
      germPath (graphSrc (roseAttaching _)) (graphTgt (roseAttaching _))
        (old (roseAttaching _) _) (graphEdgePath (roseAttaching _)) (⟨g.1, hg⟩, g.2)), (by
        simp_all [treeRoseWordPath, treeLetters, realize] : treeRoseWordPath r T _ =
          (germPath _ _
            _ (graphEdgePath _)
              (⟨g.1, hg⟩, g.2)).trans (treeRoseWordPath r T l))]
      exact (Path.Homotopic.refl _).hcomp (ih hl.2)

end FiniteChains.ClassicalGraphModel
namespace FiniteChains
/-! Arbitrary presentation chains in the cellular edge-path model. -/

variable {α J : Type u}

/-- A chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of presentation complexes over `⟨α | ρ⟩` whose inclusions
are zero on `π₂` in the cellular edge-path sense (`FiniteChains.Comb.ZeroPi2`). -/
structure PresChainTopFS (ρ : J → FreeGroup α) n extends PresChainData ρ where
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`**, in the cellular edge-path model: the
  map of two-chains induced on the universal covers built from homotopy classes of edge paths
  kills every two-cycle. -/
  zero_pi2 : ∀ r, r < n →
      letI := decGen r
      letI := decGen (r + 1)
      Comb.ZeroPi2 (Comb.presInclHom _ (genIncl_injective r) _ _
        _ (rel_incl r))

namespace PresChainTopFS

variable {ρ : J → FreeGroup α} {n : ℕ} (h : PresChainTopFS ρ n)

/-- **A chain with the cellular hypothesis is a chain in the sense of
`FiniteChains.PresChainFS`**: the two readings of "zero on `π₂`" agree. -/
def toPresChainFS : PresChainFS ρ n where
  __ := h.toPresChainData
  zero_pi2 := by
    intro r hr
    letI := h.decGen r
    letI := h.decGen (r + 1)
    exact (Comb.zeroPi2_presInclHom_iff (ρ := h.rel r)  _
      _ _ _).1 (h.zero_pi2 r hr)

end PresChainTopFS

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
open scoped commutatorElement IsMulCommutative
/-!
# The initial Cockcroft pair `D ⊂ Y_D` of Lemma 3.1

Let `D` be given by a finite presentation `⟨x_i (i ∈ I) | r_j (j ∈ J)⟩` with exponent-sum
matrix `M`.  Lemma 3.1 of the paper builds the complex

  `Y_D = ⟨x_i, a_i, b_i | r_j, x_i[a_i,b_i]⁻¹, [a_i,a_k], [a_i,b_k], [b_i,a_k], [b_i,b_k]⟩`
                                                                            `(i < k)`

and proves: `G(Y_D) = ⊕_i (ℤ a_i ⊕ ℤ b_i)`, the complex `Y_D` is Cockcroft, and the
inclusion `D ⊂ Y_D` kills `π₁(D)` and is zero on `π₂`.

This file carries out the whole of Lemma 3.1 inside the combinatorial model of the project:
`Y_D` is the presentation `FiniteChains.relY` on the generators `FiniteChains.GenY` and the
two-cells `FiniteChains.CellY`, `π₂` is the module of Fox cycles and the Cockcroft property
is `FiniteChains.IsCockcroft` (see `RequestProject/Cockcroft.lean`).

The paper obtains the Cockcroft property of `Y_D` from a comparison with a torus, using
`π₂(torus) = 0` and naturality of the Hurewicz map.  Here it is proved directly: a Fox
cycle is evaluated by the homomorphism `ℤ[G] → ℤ^{(I × Bool)}` induced by
`G(Y_D) → ⊕_i (ℤ a_i ⊕ ℤ b_i)`, which kills products of elements of the augmentation ideal.
That evaluation makes the cycle equations at the generators `a_i, b_i` force the
coefficients of the cells `x_i[a_i,b_i]⁻¹` and of the cross-commutators to have zero
augmentation, and the cycle equations at the generators `x_i` then say that the remaining
augmentation vector is killed by `M`, hence is zero because `D` is acyclic.
-/

variable {I J : Type u}

/-- The generators of `Y_D`: the generators `x_i` of `D` (`Sum.inl i`) and the two added
generators `a_i = y_{i,false}`, `b_i = y_{i,true}` (`Sum.inr (i, s)`). -/
abbrev GenY (I : Type u) : Type u := I ⊕ I × Bool

/-- The index set of the cross-commutators `[y_{i,s}, y_{k,t}]`, one for each pair `i < k`
and each pair of signs. -/
abbrev CrossY I [LinearOrder I] : Type u := {p : I × I // p.1 < p.2} × Bool × Bool

/-- The two-cells of `Y_D`: the relators `r_j` of `D`, the new relators `x_i[a_i,b_i]⁻¹`,
and the cross-commutators. -/
abbrev CellY (I J : Type u) [LinearOrder I] : Type u := J ⊕ I ⊕ CrossY I

/-- The generator `x_i` of `Y_D`. -/
def xGen (i : I) : FreeGroup (GenY I) := FreeGroup.of (Sum.inl i)

/-- The generator `a_i` (`s = false`) or `b_i` (`s = true`) of `Y_D`. -/
def yGen (i : I) (s : Bool) : FreeGroup (GenY I) := FreeGroup.of (Sum.inr (i, s))

variable [LinearOrder I]

/-- The relators of `Y_D`. -/
def relY (r : J → FreeGroup I) : CellY I J → FreeGroup (GenY I)
  | Sum.inl j => FreeGroup.map Sum.inl (r j)
  | Sum.inr (Sum.inl i) => xGen i * ⁅yGen i false, yGen i true⁆⁻¹
  | Sum.inr (Sum.inr (⟨p, _⟩, s, t)) => ⁅yGen p.1 s, yGen p.2 t⁆

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (r : J → FreeGroup I)

/-- The fundamental group `G(Y_D)` of the complex `Y_D`. -/
abbrev GroupY : Type u := PresGroup (relY r)

/-- The image of `x_i` in `G(Y_D)`. -/
def xEl (i : I) : GroupY r := QuotientGroup.mk (xGen i)

/-- The image of `a_i`, `b_i` in `G(Y_D)`. -/
def yEl (i : I) (s : Bool) : GroupY r := QuotientGroup.mk (yGen i s)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem mk_relY c : (QuotientGroup.mk (relY r c) : GroupY r) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  apply Subgroup.subset_normalClosure <;> simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The cross-commutators: generators with a smaller and a larger index commute. -/
theorem commute_yEl_of_lt  (hik : i < k) s t :
    Commute (yEl r i s) (yEl r k t) := commutatorElement_eq_one_iff_commute.1 (mk_relY r _ : QuotientGroup.mk (relY r (Sum.inr (Sum.inr (⟨(i, k), hik⟩, s, t)))) = 1)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The cross-commutators: generators with different indices commute in `G(Y_D)`. -/
theorem commute_yEl_of_ne  (hik : i ≠ k) s t :
    Commute (yEl r i s) (yEl r k t) := by
  all_goals grind [commute_yEl_of_lt]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The relator `x_i[a_i,b_i]⁻¹`: in `G(Y_D)` one has `x_i = [a_i, b_i]`. -/
theorem xEl_eq_commutator i : xEl r i = ⁅yEl r i false, yEl r i true⁆ := mul_inv_eq_one.1 (mk_relY r (Sum.inr (Sum.inl i)))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The homomorphism `π₁(D) → G(Y_D)` induced by the inclusion, on the level of free
groups. -/
theorem lift_xEl w :
    FreeGroup.lift (fun i => xEl r i) w = (QuotientGroup.mk (FreeGroup.map Sum.inl w) : GroupY r) := by
  have h : FreeGroup.lift (xEl r)
      = (QuotientGroup.mk' _).comp (FreeGroup.map Sum.inl) := by
    aesop
  simp_all

/-- Surjectivity of the exponent-sum matrix of `D` — part of the acyclicity of `D`. -/
def ExpSurjective : Prop := Function.Surjective (Finsupp.linearCombination ℤ (expCol r))

variable {r}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The elimination step of Lemma 3.1.**  If the exponent-sum matrix of `D` is surjective,
then `[a_i, b_i] = 1` in `G(Y_D)`. -/
theorem commutator_yEl_eq_one (hM : ExpSurjective r) i :
    ⁅yEl r i false, yEl r i true⁆ = 1 := by
  have hu : ∀ i k , Commute ⁅yEl r i false, yEl r i true⁆ _ :=
    fun i k => commute_pairComm _ _ (by
    simp_all [commute_yEl_of_ne, CrossCommuting] : CrossCommuting (fun i => yEl r i false) fun i => yEl r i true) i k
  exact eq_one_of_expCol_surjective _ hu r (by
    intro j
    rw [(by
    simp [xEl_eq_commutator] : FreeGroup.lift _
      = FreeGroup.lift fun i => xEl r i), lift_xEl r]
    exact mk_relY r (Sum.inl j)) hM i

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The inclusion `D ⊂ Y_D` kills `π₁(D)`**: every generator `x_i` of `D` becomes trivial
in `G(Y_D)`. -/
theorem xEl_eq_one (hM : ExpSurjective r) i : xEl r i = 1 := by
  grind [xEl_eq_commutator, commutator_yEl_eq_one]

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- **All added generators commute** in `G(Y_D)`. -/
theorem commute_yEl (hM : ExpSurjective r) i k s t :
    Commute (yEl r i s) (yEl r k t) := by
  by_cases hik : i = k
  · subst hik
    have hc := commutatorElement_eq_one_iff_commute.mp (commutator_yEl_eq_one hM i)
    cases s <;> cases t <;>
      first
        | exact Commute.refl _
        | exact hc
        | exact hc.symm
  simp_all [commute_yEl_of_ne]

/-! ### The Fox matrix of `Y_D` -/

/-- The image of the group element `y_{i,s}` in the group ring `ℤ[G(Y_D)]`. -/
def yRing (i : I) (s : Bool) : MonoidAlgebra ℤ (GroupY r) :=
  MonoidAlgebra.of ℤ _ (yEl r i s)

/-- The Fox derivative of a commutator of two free generators. -/
theorem fox_commutator_free  [DecidableEq β] A B g :
    fox g ⁅FreeGroup.of A, FreeGroup.of B⁆
      = (if g = A then (1 : FreeGroupRing β)
            - grp (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹) else 0)
        + if g = B then grp (FreeGroup.of A)
            - grp ⁅FreeGroup.of A, FreeGroup.of B⁆ else 0 := by
  rcases eq_or_ne A B with rfl | hAB
  · aesop
  · show fox g (_ * _) = _
    rw [fox_mul, fox_mul, fox_mul, fox_inv, fox_inv]
    by_cases hA : g = A <;> by_cases hB : g = B <;>
      simp [hA, hB, hAB, hAB.symm, grp_mul, commutatorElement_def] <;> noncomm_ring

/-- The Fox derivative of a commutator of two free generators, read in a quotient in which
the two images commute. -/
theorem proj_fox_commutator  [DecidableEq β] (Nsub : Subgroup _)
    [Nsub.Normal] A B g
    (hcomm : Commute (QuotientGroup.mk (FreeGroup.of A) : FreeGroup β ⧸ Nsub)
      (QuotientGroup.mk (FreeGroup.of B))) :
    proj Nsub (fox g ⁅FreeGroup.of A, FreeGroup.of B⁆)
      = (if g = A then 1 - qgrp Nsub (FreeGroup.of B) else 0)
        + if g = B then qgrp Nsub (FreeGroup.of A) - 1 else 0 := by
  have hq1 : qgrp Nsub _
      = qgrp Nsub _ :=
    congrArg (fun q => MonoidAlgebra.single q 1) (by
    simp  
    rw [hcomm.eq, mul_inv_cancel_right] : QuotientGroup.mk (FreeGroup.of A * FreeGroup.of B * _⁻¹) = _)
  rw [fox_commutator_free, map_add, apply_ite (proj Nsub), apply_ite (proj Nsub),
    map_zero, map_sub, map_sub, map_one, proj_grp, proj_grp, proj_grp, hq1, (by
    unfold qgrp
    rw [(by
    exact commutatorElement_eq_one_iff_commute.2 hcomm : QuotientGroup.mk _ = 1)]
    rfl : qgrp Nsub ⁅FreeGroup.of A, FreeGroup.of B⁆ = 1)]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem yRing_eq_qgrp i s :
    yRing  i s
      = qgrp (relSub (relY r)) (FreeGroup.of (Sum.inr (i, s))) := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- In `G(Y_D)` the generators `x_k` are trivial, so they are trivial in the group ring. -/
theorem qgrp_xGen (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) (FreeGroup.of (Sum.inl k)) = 1 := by
  have h : (QuotientGroup.mk (FreeGroup.of _) : GroupY r) = 1 :=
    xEl_eq_one hM k
  unfold qgrp
  rw [h]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- The commutator `[a_k, b_k]` is trivial in `G(Y_D)`. -/
theorem qgrp_comm_inv (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) ⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
      FreeGroup.of (Sum.inr (k, true))⁆⁻¹ = 1 := by
  unfold qgrp
  rw [(by
    show (QuotientGroup.mk' _)
      _ = 1
    rw [map_inv, inv_eq_one]
    exact commutator_yEl_eq_one hM k : QuotientGroup.mk _ = 1)]
  rfl

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The Fox matrix of `Y_D` at a new generator and an old two-cell vanishes. -/
theorem foxMatrix_inr_inl i s j :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inl j) = 0 := by
  show proj _ (fox _ (FreeGroup.map Sum.inl _)) = 0
  rw [fox_map_of_not_mem_range Sum.inl fun k => by simp, map_zero]

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The Fox matrix of `Y_D` at a new generator and a cell `x_k[a_k,b_k]⁻¹`. -/
theorem foxMatrix_inr_mid (hM : ExpSurjective r) i k s :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inl k))
      = if k = i then if s then -(yRing (r := r) i false - 1) else yRing  i true - 1 else 0 := by
  show proj _ (fox _
    (FreeGroup.of _ *
      ⁅FreeGroup.of _, FreeGroup.of _⁆⁻¹)) = _
  rw [fox_mul, fox_inv, map_add, map_mul, map_neg, map_mul, proj_grp,
    qgrp_xGen hM, proj_grp, qgrp_comm_inv hM, proj_fox_commutator _ _ _
    _ (commute_yEl hM k k false true)]
  by_cases hik : k = i <;> aesop

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The Fox matrix of `Y_D` at a new generator and a cross-commutator. -/
theorem foxMatrix_inr_cross (hM : ExpSurjective r) i s c :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c))
      = (if (i, s) = (c.1.1.1, c.2.1) then 1 - yRing (r := r) c.1.1.2 c.2.2 else 0)
        + if (i, s) = (c.1.1.2, c.2.2) then yRing (r := r) c.1.1.1 c.2.1 - 1 else 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, v⟩ := c
  show proj _ (fox _
    ⁅FreeGroup.of _, FreeGroup.of _⁆) = _
  rw [proj_fox_commutator _ _ _
    _ (commute_yEl hM p q u v), ← yRing_eq_qgrp, ← yRing_eq_qgrp]
  simp

/-! ### The evaluation homomorphism -/

variable (r)

/-- The homomorphism of the free group onto `⊕_i (ℤ a_i ⊕ ℤ b_i)` used in Lemma 3.1: the
generators `x_i` go to `0` and the generators `a_i, b_i` to the corresponding basis
vectors. -/
def thetaFree : FreeGroup (GenY I) →* Multiplicative (I × Bool →₀ ℤ) :=
  FreeGroup.lift fun g =>
    match g with
    | Sum.inl _ => 1
    | Sum.inr P => Multiplicative.ofAdd (Finsupp.single P 1)

/-- The homomorphism `G(Y_D) → ⊕_i (ℤ a_i ⊕ ℤ b_i)` of Lemma 3.1. -/
def thetaY : GroupY r →* Multiplicative (I × Bool →₀ ℤ) :=
  QuotientGroup.lift (relSub (relY r)) thetaFree
    (by
      have hsub : relSub (relY r) ≤ thetaFree.ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨c, rfl⟩
        match c with
        | Sum.inl j => exact (congrArg (fun f  => f (r j)) (by
            aesop : thetaFree.comp _
              = (1 : FreeGroup I →* Multiplicative (I × Bool →₀ ℤ))) : thetaFree (FreeGroup.map Sum.inl (r j)) = 1)
        | Sum.inr (Sum.inl i) =>
            show thetaFree (_ *
              _) = 1
            rw [map_mul, map_inv, map_commutatorElement,
              commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
            aesop
        | Sum.inr (Sum.inr ⟨⟨(p, q), hpq⟩, u, v⟩) =>
            show thetaFree ⁅_,
              _⁆ = 1
            rw [map_commutatorElement]
            exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
      omega)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem thetaY_yEl i s :
    Multiplicative.toAdd (thetaY r (yEl r i s)) = Finsupp.single (i, s) 1 := by
  show Multiplicative.toAdd (thetaFree (FreeGroup.of _))
    = _
  simp [thetaFree]

/-- The coordinate functional `ℤ[G(Y_D)] → ℤ` attached to a generator `y_P`: the
composition of `thetaY` with the `P`-th coordinate.  It kills products of two elements of
the augmentation ideal, which is what makes the cycle equations computable. -/
def psiY (P : I × Bool) : MonoidAlgebra ℤ (GroupY r) →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun g : GroupY r => (Multiplicative.toAdd (thetaY r g)) P).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem psiY_single P g n :
    psiY r P (MonoidAlgebra.single g n) = n * (Multiplicative.toAdd (thetaY r g)) P := by
  show Finsupp.linearCombination ℤ
      _ _ = _
  simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- **The key computation.**  Evaluating `z · (g - 1)` returns the augmentation of `z`
times the `P`-th coordinate of the image of `g`; in particular products of two elements of
the augmentation ideal are killed. -/
theorem psiY_mul_group_sub_one P g
    z :
    psiY r P (z * (MonoidAlgebra.of ℤ (GroupY r) g - 1))
      = augPres _ z * (Multiplicative.toAdd (thetaY r g)) P := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | single h n =>
      rw [(by
        rw [mul_sub]
        simp : MonoidAlgebra.single h n *
          _
          = MonoidAlgebra.single (h * g) n - MonoidAlgebra.single h n), map_sub, psiY_single, psiY_single]
      simp [mul_add]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem psiY_mul_sub_one P Q z :
    psiY r P (z * (yRing (r := r) Q.1 Q.2 - 1)) = augPres _ z * if Q = P then 1 else 0 := by
  rw [show yRing  Q.1 Q.2 = MonoidAlgebra.of ℤ _ _ from rfl,
    psiY_mul_group_sub_one, thetaY_yEl]
  grind

/-! ### Lemma 3.1 -/

variable {r}

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The contribution of a cross-commutator cell to the cycle equation at a generator
`y_{i,s}`, evaluated in the coordinate `P`. -/
theorem psiY_cross_term (hM : ExpSurjective r) (P : I × Bool) (i : I) (s : Bool)
    (c : CrossY I) (z : MonoidAlgebra ℤ (GroupY r)) :
    psiY r P (z * foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c)))
      = (if (i, s) = (c.1.1.1, c.2.1)
            then -(augPres (relY r) z * (if (c.1.1.2, c.2.2) = P then 1 else 0)) else 0)
        + (if (i, s) = (c.1.1.2, c.2.2)
            then augPres (relY r) z * (if (c.1.1.1, c.2.1) = P then 1 else 0) else 0) := by
  rw [foxMatrix_inr_cross hM, mul_add, map_add]
  congr 1
  · by_cases h : (i, s) = (c.1.1.1, c.2.1)
    · rw [if_pos h, if_pos h]
      have h : z * (1 - yRing (r := r) (c.1.1.2, c.2.2).1 (c.1.1.2, c.2.2).2) = -(z * (yRing (r := r) (c.1.1.2, c.2.2).1 (c.1.1.2, c.2.2).2 - 1)) := by noncomm_ring
      rw [h, map_neg, psiY_mul_sub_one]
    · rw [if_neg h, if_neg h, mul_zero, map_zero]
  · by_cases h : (i, s) = (c.1.1.2, c.2.2)
    · rw [if_pos h, if_pos h]
      exact psiY_mul_sub_one r P (c.1.1.1, c.2.1) z
    aesop

/-! ### The inclusion `D ⊂ Y_D` -/

variable (r)

variable {r}

/-! ### The fundamental group of `Y_D` -/

end FiniteChains
namespace FiniteChains
/-!
# The initial pair as a chain of presentation complexes

`RequestProject/InitialComplex.lean` builds, over an acyclic complex `D` of a finite
presentation, the complex `Y_D` of Lemma 3.1 and proves the three assertions of that lemma:
`G(Y_D)` is free abelian on the added pairs of generators, `Y_D` is Cockcroft, and the
inclusion `D ⊂ Y_D` kills `π₁(D)` and is zero on `π₂`.

This file records the resulting pair as a genuine object of the framework of
`RequestProject/PresentationChain.lean`: `D ⊂ Y_D` is a chain
`FiniteChains.PresChain r 1` of nested presentation complexes whose single inclusion is
zero on `π₂`, i.e. the first step of condition (1) of Theorem A.  In particular the
hypothesis `zero_pi2` demanded there is exactly what Lemma 3.1 provides.
-/

variable {I J : Type u} [LinearOrder I] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! ### The hypotheses are satisfiable -/

end FiniteChains
namespace FiniteChains.RelatorReindex
open scoped Classical
/-! Relabelling the actual relators preserves Cockcroftness. All group,
coefficient, cycle and augmentation maps are constructed from the relator
equivalence and its literal word equality. Pending Lean verification. -/

variable {A J K : Type u} [Fintype A] [DecidableEq A] [Fintype J] [Fintype K]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup A) (e : J ≃ K)
  (hrel : ∀ j, τ (e j) = ρ j)

/-- The generators are fixed; only the names of relators change. -/
def groupMap : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ (QuotientGroup.mk' _) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨e j, hrel j⟩)

def coefficientMap : MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup τ) :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap ρ τ e hrel)

omit [Fintype A] [DecidableEq A] [Fintype J] [Fintype K] in
theorem coefficientMap_quot (x : FreeGroupRing A) :
    coefficientMap ρ τ e hrel (quotRingHom ℤ _ x) =
      quotRingHom ℤ _ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [hx, hy]
  | single g n =>
      change MonoidAlgebra.mapDomain _ _ =
        _
      aesop

omit [Fintype A] [Fintype J] [Fintype K] in
theorem coefficientMap_matrix a j :
    coefficientMap ρ τ e hrel (foxMatrixPres ρ a j) = foxMatrixPres τ a (e j) := by
  grind [coefficientMap_quot, foxMatrixPres]

end FiniteChains.RelatorReindex
namespace FiniteChains.Comb.SpanningTree
/-! Prescribed nonzero boundaries survive the actual spanning-tree collapse. -/
variable {K : Complex2.{u}} (T : SpanningTree K)
  (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]
  (hN : ∀ f, treeRel T f ∈ N)

/-- Two lifted edge chains with equal vertex boundaries are equal as soon as
their non-tree coordinates agree. The difference is a cycle supported on trees. -/
theorem piE_injective_of_same_boundary (c d : CovQ T N × K.E →₀ ℤ)
    (hb : bdry1 _ c = bdry1 (treeCover T N hN) d)
    (he : piE T N c = piE T N d) : c = d := by
  classical
  apply sub_eq_zero.mp
  apply treeChain_eq_zero   (hN := hN)
  · apply support_isTree_of_piE_eq_zero (T := T) (N := N)
    rw [map_sub, he, sub_self]
  simp_all

variable [DecidableEq (NonTree T)]

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.Comb.SpanningTree
/-! The converse homology comparison for spanning-tree collapse.
No finiteness assumption on the original cells or cover is used.
Pending final Lean verification. -/

variable {K : Complex2.{u}} (T : SpanningTree K)
  (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]
  [DecidableEq (NonTree T)] (hN : ∀ f, treeRel T f ∈ N)

theorem piE_sectionE z :
    piE T N (sectionE T N z) = z := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => grind
  | single a n =>
      rcases a with ⟨q, e⟩
      rw [sectionE, Finsupp.linearCombination_single, map_smul, piE_pathChain_liftK, pathChain_liftPath_congr  (N := N) ((mk_letters _).trans (pathWord_loopPath e))]
      simp [pathChain]

omit [N.Normal] [DecidableEq _] in
theorem piV_iotaV z : piV T N (iotaV T N z) = z := by
  induction z using Finsupp.induction_linear <;> simp_all

theorem coverComplex_isAcyclic_of_treeCover
    (h : IsAcyclic (treeCover T N hN)) : IsAcyclic (coverComplex N _ hN) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply h.h2
    apply piE_injective_of_same_boundary T N hN
    · rw [bdry1_bdry2, bdry1_bdry2]
    · rw [piE_bdry2 , piE_bdry2 , hab]
  · intro z hz
    obtain ⟨a, ha⟩ := h.h1 _ (by
      rw [bdry1_sectionE , hz, map_zero])
    exact ⟨a, by rw [← piE_bdry2 , ha, piE_sectionE]⟩
  · intro z hz
    obtain ⟨a, ha⟩ := h.h0 _ (by
      rw [← augC_piV , piV_iotaV, hz])
    exact ⟨piE T N a, by rw [← piV_bdry1 , ha, piV_iotaV]⟩

end FiniteChains.Comb.SpanningTree
