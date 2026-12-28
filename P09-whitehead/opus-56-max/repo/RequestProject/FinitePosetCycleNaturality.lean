module

public import RequestProject.OrderNerveRealizationContraction
public import RequestProject.PresCanonicalWords

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace FiniteChains.Comb
open Set Topology CategoryTheory Simplicial
open scoped Classical unitInterval
/-! Explicit affine paths along actual realization edges, with exact
barycentric coordinates and injectivity. Unlike an arbitrary chosen path
inside a simplex, these paths parametrize each edge exactly once.
Pending Lean verification. -/

variable {P : Type} [PartialOrder P]

def affineEdgeSimplex {a b : P} (h : a ≤ b) :
    (nerve P).obj (Opposite.op ⦋1⦌) := ComposableArrows.mk₁ (homOfLE h)

def affineEdgeEndpoint {a b : P} (h : a ≤ b) (i : Fin 2) :
    SimplexCategory.toTop.obj ⦋1⦌ :=
  Classical.choose (orderNerveRealizationVertex_mem_simplex (affineEdgeSimplex h) i)

theorem affineEdgeEndpoint_spec {a b : P} (h : a ≤ b) (i : Fin 2) :
    orderNerveRealizationSimplex P (affineEdgeSimplex h) (affineEdgeEndpoint h i) =
      orderNerveRealizationVertex ((affineEdgeSimplex h).obj i) :=
  Classical.choose_spec (orderNerveRealizationVertex_mem_simplex _ i)

def orderNerveAffineEdgePath {a b : P} (h : a ≤ b) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) where
  toFun t := orderNerveRealizationSimplex P (affineEdgeSimplex h)
    (topologicalSimplexBlend t (affineEdgeEndpoint h 0) (affineEdgeEndpoint h 1))
  continuous_toFun := (orderNerveRealizationSimplex P (affineEdgeSimplex h)).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp (continuous_id.prodMk
      (continuous_const.prodMk continuous_const)))
  source' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec]
    simp
    rfl
  target' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
    simp
    rfl

theorem orderNerveAffineEdgePath_coordinates {a b : P} (h : a ≤ b) (t : I) (p : P) :
    orderNerveRealizationCoordinates P (orderNerveAffineEdgePath h t) p =
      (1 - (t : ℝ)) * (if a = p then 1 else 0) + (t : ℝ) * (if b = p then 1 else 0) := by
  change orderNerveRealizationCoordinates P
    (orderNerveRealizationSimplex P _
      (topologicalSimplexBlend t (affineEdgeEndpoint h 0) (affineEdgeEndpoint h 1))) p = _
  rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
  simp  [orderNerveRealizationCoordinates_vertex]
  rfl

def orderNerveComparablePath {a b : P} (h : a ≤ b ∨ b ≤ a) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) :=
  if hab : a ≤ b then orderNerveAffineEdgePath hab
  else (orderNerveAffineEdgePath (h.resolve_left hab)).symm

theorem orderNerveComparablePath_coordinates {a b : P} (h : a ≤ b ∨ b ≤ a) (t : I) (p : P) :
    orderNerveRealizationCoordinates P (orderNerveComparablePath h t) p =
      (1 - (t : ℝ)) * (if a = p then 1 else 0) + (t : ℝ) * (if b = p then 1 else 0) := by
  all_goals grind [orderNerveComparablePath, orderNerveAffineEdgePath_coordinates]

theorem orderNerveAffineRealization_vertex (v : P → ℝ) (p : P) :
    orderNerveAffineRealization v (orderNerveRealizationVertex p) = v p := by
  have h := congrArg (fun k => k default)
    (orderNerveAffineRealization_simplex v  (ComposableArrows.mk₀ p))
  simp_all [orderNerveRealizationVertex, orderNerveAffineSimplex]

theorem orderNerveAffineEdgePath_affine (v : P → ℝ) {a b : P}
    (h : a ≤ b) (t : I) :
    orderNerveAffineRealization v (orderNerveAffineEdgePath h t) =
      (1 - (t : ℝ)) * v a + (t : ℝ) * v b := by
  have hs z := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v (affineEdgeSimplex h))
  change ∀ z, orderNerveAffineRealization v
    (orderNerveRealizationSimplex P _ z) =
      orderNerveAffineSimplex v _ z at hs
  change orderNerveAffineRealization v (orderNerveRealizationSimplex P _
    _) = _
  rw [hs, orderNerveAffineSimplex_blend, ← hs, ← hs,
    affineEdgeEndpoint_spec, affineEdgeEndpoint_spec,
    orderNerveAffineRealization_vertex, orderNerveAffineRealization_vertex]
  rfl

theorem orderNerveComparablePath_affine (v : P → ℝ) {a b : P}
    (h : a ≤ b ∨ b ≤ a) (t : I) :
    orderNerveAffineRealization v (orderNerveComparablePath h t) =
      (1 - (t : ℝ)) * v a + (t : ℝ) * v b := by
  all_goals grind [orderNerveComparablePath, orderNerveAffineEdgePath_affine]

/-- Collapsing vertices is allowed: the affine path formula is natural for
every monotone map, including the actual letter-reading map. -/
theorem orderNerveComparablePath_natural {Q : Type} [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) {a b : P} (h : a ≤ b ∨ b ≤ a)
    (h' : f a ≤ f b ∨ f b ≤ f a) (t : I) :
    orderNerveRealizationMap f hf (orderNerveComparablePath h t) =
      orderNerveComparablePath h' t := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  change orderNerveAffineRealization _
    _ = _
  rw [orderNerveAffineRealization_natural, orderNerveComparablePath_affine,
    orderNerveComparablePath_coordinates]
  rfl

theorem orderNerveComparablePath_injective {a b : P} (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) :
    Function.Injective (orderNerveComparablePath h) := by
  intro s t hst
  have hcoord := congrArg (fun x => orderNerveRealizationCoordinates P x b) hst
  grind [orderNerveComparablePath_coordinates]

theorem orderNerveComparablePath_of_support [Fintype P] {a b : P}
    (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) (x : orderNerveRealization P)
    (hx : ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0) :
    ∃ t : I, orderNerveComparablePath h t = x := by
  let c := orderNerveRealizationCoordinates P x
  have hsum : c a + c b = 1 := by
    calc
      _ = ∑ p ∈ {a, b}, c p := by grind
      _ = ∑ p : P, c p := by
        apply Finset.sum_subset (Finset.subset_univ _)
        grind
      _ = 1 := orderNerveRealizationCoordinates_sum x
  have ha := orderNerveRealizationCoordinates_nonneg x a
  let t : I := ⟨c b, (orderNerveRealizationCoordinates_nonneg x b), by grind⟩
  refine ⟨t, ?_⟩
  apply orderNerveRealizationCoordinates_injective P
  grind [orderNerveComparablePath_coordinates]

end FiniteChains.Comb
namespace FiniteChains.Comb
open Set Topology RelativeAttachment
open scoped Classical unitInterval
section
/-! Realizing an explicitly enumerated finite rank-one poset cycle gives
an actual topological circle. All topological assertions follow from exact
affine edge coordinates. Pending Lean verification. -/

structure FinitePosetCycle (P : Type) [PartialOrder P] (n : ℕ) where
  positive : 0 < n
  vertex : Fin (n + 2) ≃ P
  consecutive : ∀ i : Fin (n + 1),
    vertex i.castSucc ≤ vertex i.succ ∨ vertex i.succ ≤ vertex i.castSucc
  closing : vertex (Fin.last (n + 1)) ≤ vertex 0 ∨ vertex 0 ≤ vertex (Fin.last (n + 1))
  edges : ∀ a b : P, a ≠ b → (a ≤ b ∨ b ≤ a) →
    (∃ i : Fin (n + 1), (a = vertex i.castSucc ∧ b = vertex i.succ) ∨
      (b = vertex i.castSucc ∧ a = vertex i.succ)) ∨
    (a = vertex (Fin.last (n + 1)) ∧ b = vertex 0) ∨
      (b = vertex (Fin.last (n + 1)) ∧ a = vertex 0)
  height : P → ℕ
  height_strict : StrictMono height
  height_le : ∀ p, height p ≤ 1

namespace FinitePosetCycle

variable {P : Type} [PartialOrder P] {n : ℕ} (C : FinitePosetCycle P n)

def edge (i : Fin (n + 1)) := orderNerveComparablePath (C.consecutive i)
def lastEdge := orderNerveComparablePath C.closing

theorem edge_coordinates (i : Fin (n + 1)) (t : I) (p : P) :
    orderNerveRealizationCoordinates P (C.edge i t) p =
      (1 - (t : ℝ)) * (if C.vertex i.castSucc = p then 1 else 0) +
        (t : ℝ) * (if C.vertex i.succ = p then 1 else 0) :=
  orderNerveComparablePath_coordinates _ _ _

theorem lastEdge_coordinates (t : I) (p : P) :
    orderNerveRealizationCoordinates P (C.lastEdge t) p =
      (1 - (t : ℝ)) * (if C.vertex (Fin.last (n + 1)) = p then 1 else 0) +
        (t : ℝ) * (if C.vertex 0 = p then 1 else 0) :=
  orderNerveComparablePath_coordinates _ _ _

theorem vne {i j : Fin (n + 2)} (h : i.val ≠ j.val) : C.vertex i ≠ C.vertex j :=
  by aesop

theorem edge_meet (i j : Fin (n + 1)) (hij : i < j) (s t : I)
    (h : C.edge i s = C.edge j t) : s = 1 ∧ t = 0 := by
  have hi0 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex i.castSucc)) h
  have hj1 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex j.succ)) h
  have hji : C.vertex j.castSucc ≠ C.vertex i.castSucc := C.vne (by grind)
  have hji' : C.vertex j.succ ≠ C.vertex i.castSucc := C.vne (by dsimp; omega)
  have hij₂ : C.vertex i.succ ≠ C.vertex j.succ := C.vne (by dsimp; omega)
  grind [edge_coordinates]

def «prefix» : Path (orderNerveRealizationVertex (C.vertex 0))
    (orderNerveRealizationVertex (C.vertex (Fin.last (n + 1)))) :=
  arcConcat n (orderNerveRealizationVertex ∘ C.vertex) C.edge

def traversal : Path (orderNerveRealizationVertex (C.vertex 0))
    (orderNerveRealizationVertex (C.vertex 0)) := C.prefix.trans C.lastEdge

theorem traversal_fiber (s t : I) (h : C.traversal s = C.traversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  path_trans_loop_fiber C.prefix C.lastEdge (arcConcat_injective n _ _ (fun i => orderNerveComparablePath_injective _ (C.vne (by simp))) C.edge_meet) (orderNerveComparablePath_injective _ (C.vne (by simp)))
    fun s t h => by
      obtain ⟨i, u, hu⟩ := (arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex)
        C.edge _).mp ⟨s, rfl⟩
      have he := hu.trans h
      by_cases hi : i.val = 0
      · have hc := (C.edge_coordinates i u _).symm.trans
          ((congrArg _ he).trans
              (C.lastEdge_coordinates t (C.vertex (Fin.last _))))
        have h₀ : C.vertex i.castSucc ≠ C.vertex (Fin.last _) := C.vne (by dsimp; omega)
        have h₁ : C.vertex i.succ ≠ C.vertex (Fin.last _) := C.vne (by
          have hn := C.positive
          dsimp
          omega)
        grind
      · have hc := (C.edge_coordinates i u _).symm.trans
          ((congrArg _ he).trans
            (C.lastEdge_coordinates t (C.vertex 0)))
        aesop h

include C in
theorem height_ne {a b : P} (hne : a ≠ b) (h : a ≤ b ∨ b ≤ a) :
    C.height a ≠ C.height b := by
  rcases h with h | h
  · exact ne_of_lt (C.height_strict (lt_of_le_of_ne h hne))
  · exact (ne_of_lt (C.height_strict (lt_of_le_of_ne h hne.symm))).symm

theorem traversal_surjective : Function.Surjective C.traversal := by
  letI : Fintype P := Fintype.ofEquiv (Fin (n + 2)) C.vertex
  intro x
  obtain ⟨a, b, hne, hab, hs⟩ := (by
    let c := orderNerveRealizationCoordinates P x
    obtain ⟨a, ha⟩ := (by
      by_contra hn
      push_neg at hn
      have hs : ∑ a, c a ≤ 0 := Finset.sum_nonpos (fun a _ => hn a)
      have he  := orderNerveRealizationCoordinates_sum x
      linarith : ∃ a, 0 < c a)
    have hc := orderNerveRealizationCoordinates_support_chain x
    by_cases hb : ∃ b, b ≠ a ∧ 0 < c b
    · obtain ⟨b, hba, hb⟩ := hb
      have hab : a ≤ b ∨ b ≤ a := hc ha hb hba.symm
      refine ⟨a, b, hba.symm, hab, ?_⟩
      intro p hpa hpb
      apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
      by_contra hp
      have hp' : 0 < c p := lt_of_not_ge hp
      have h₁ := C.height_ne hba.symm hab
      have h₂ := C.height_ne hpa (hc hp' ha hpa)
      have h₃ := C.height_ne hpb (hc hp' hb hpb)
      have ha₁ := C.height_le a
      have hb₁ := C.height_le b
      have hp₁ := C.height_le p
      omega
    · have hz : ∀ p, p ≠ a → c p = 0 := by
        intro p hpa
        apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
        grind
      let k := C.vertex.symm a
      by_cases hk : k = Fin.last _
      · refine ⟨a, C.vertex 0, ?_, ?_, fun p hpa _ => hz p hpa⟩
        · grind
        · rw [← ((congrArg C.vertex hk).symm.trans (C.vertex.apply_symm_apply a))]
          exact C.closing
      · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
        refine ⟨a, C.vertex i.succ, ?_, ?_, fun p hpa _ => hz p hpa⟩
        · grind
        · rw [← ((congrArg C.vertex hi).trans (C.vertex.apply_symm_apply a))]
          exact C.consecutive i : ∃ a b : P, a ≠ b ∧ (a ≤ b ∨ b ≤ a) ∧
      ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0)
  rcases C.edges a b hne hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x (fun p h₀ h₁ => hs p h₁ h₀)
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x (fun p h₀ h₁ => hs p h₁ h₀)
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩

def boundaryHomeomorph : orderNerveRealization P ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  (simpleLoopBoundaryHomeomorph C.traversal C.traversal_surjective C.traversal_fiber).symm

end FinitePosetCycle
end
end FiniteChains.Comb
namespace FiniteChains.Comb
open TopologicalSingular SingularSubdivision
open scoped Classical

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial

open scoped unitInterval Classical
section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
variable (f : P → Q) (hf : Monotone f) (g : P → Q) (hg : Monotone g)
variable (hc : ∀ p q, p ≤ q ∨ q ≤ p → f p ≤ g q ∨ g q ≤ f p)
include hc

/-- Cross-comparability gives a common target simplex for both actual maps
on each source simplex. This is stronger than pointwise comparison. -/
theorem orderNerveSimplex_common_maps {n : SimplexCategory}
    (s : (nerve P).obj (Opposite.op n)) :
    ∃ (m : SimplexCategory) (u : (nerve Q).obj (Opposite.op m))
      (a b : n ⟶ m),
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map a z) =
        orderNerveRealizationMap f hf (orderNerveRealizationSimplex P s z)) ∧
      (∀ z, orderNerveRealizationSimplex Q u (SimplexCategory.toTop.map b z) =
        orderNerveRealizationMap g hg (orderNerveRealizationSimplex P s z)) := by
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common
    ((nerveMap hf.functor).app _ s) ((nerveMap hg.functor).app _ s) (by
    intro i j
    apply hc
    rcases le_total i j with h | h
    · exact Or.inl (leOfHom (s.map (homOfLE h)))
    · exact Or.inr (leOfHom (s.map (homOfLE h))))
  refine ⟨m, u, a, b, ?_, ?_⟩
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q a u)
    rw [ha] at h
    exact h.trans (congrArg (fun k => k z) (orderNerveRealizationSimplex_natural f hf s)).symm
  · intro z
    have h := congrArg (fun k => k z) (orderNerveRealizationSimplex_operator Q b u)
    rw [hb] at h
    exact h.trans (congrArg (fun k => k z) (orderNerveRealizationSimplex_natural g hg s)).symm

theorem orderNerveRealization_blend_exists (t : I) (x : orderNerveRealization P) :
    ∃ y : orderNerveRealization Q, ∀ q,
      orderNerveRealizationCoordinates Q y q =
        (1 - (t : ℝ)) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
        (t : ℝ) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective P x
  obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
  refine ⟨orderNerveRealizationSimplex Q u
    (topologicalSimplexBlend t (SimplexCategory.toTop.map a z) (SimplexCategory.toTop.map b z)),
    fun q => ?_⟩
  rw [orderNerveRealizationCoordinates_blend, ha, hb]

/-- The unique affine interpolation, defined in global barycentric coordinates. -/
def orderNerveRealizationBlend (t : I) (x : orderNerveRealization P) :
    orderNerveRealization Q := (orderNerveRealization_blend_exists f hf g hg hc t x).choose

theorem orderNerveRealizationBlend_coordinates (t : I) (x : orderNerveRealization P) (q : Q) :
    orderNerveRealizationCoordinates Q (orderNerveRealizationBlend f hf g hg hc t x) q =
      (1 - (t : ℝ)) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap f hf x) q +
      (t : ℝ) * orderNerveRealizationCoordinates Q (orderNerveRealizationMap g hg x) q :=
  (orderNerveRealization_blend_exists f hf g hg hc t x).choose_spec q

@[simp] theorem orderNerveRealizationBlend_zero (x : orderNerveRealization P) :
    orderNerveRealizationBlend f hf g hg hc 0 x = orderNerveRealizationMap f hf x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

@[simp] theorem orderNerveRealizationBlend_one (x : orderNerveRealization P) :
    orderNerveRealizationBlend f hf g hg hc 1 x = orderNerveRealizationMap g hg x := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp [orderNerveRealizationBlend_coordinates]

/-- A concrete topological homotopy between maps with cross-comparable images. -/
def orderNerveRealizationContiguousHomotopy :
    ContinuousMap.Homotopy
      (⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ :
        C(orderNerveRealization P, orderNerveRealization Q))
      ⟨orderNerveRealizationMap g hg, (orderNerveRealizationMap g hg).hom.continuous⟩ where
  toFun tx := orderNerveRealizationBlend f hf g hg hc tx.1 tx.2
  continuous_toFun := by
    apply (orderNerveRealization_continuous_prod_iff P _).mpr
    intro n s
    obtain ⟨m, u, a, b, ha, hb⟩ := orderNerveSimplex_common_maps f hf g hg hc s
    rw [(by
      funext tx
      apply orderNerveRealizationCoordinates_injective Q
      funext q
      rw [orderNerveRealizationBlend_coordinates, orderNerveRealizationCoordinates_blend, ha, hb] : (fun tx : I × SimplexCategory.toTop.obj n =>
        orderNerveRealizationBlend f hf g hg hc tx.1 (orderNerveRealizationSimplex P s tx.2)) =
        (fun tx => orderNerveRealizationSimplex Q u
          (topologicalSimplexBlend tx.1 (SimplexCategory.toTop.map a tx.2)
            (SimplexCategory.toTop.map b tx.2))))]
    exact (orderNerveRealizationSimplex Q u).hom.continuous.comp
      (topologicalSimplexBlend_continuous.comp
        (continuous_fst.prodMk
          (((SimplexCategory.toTop.map a).hom.continuous.comp continuous_snd).prodMk
            ((SimplexCategory.toTop.map b).hom.continuous.comp continuous_snd))))
  map_zero_left := orderNerveRealizationBlend_zero f hf g hg hc
  map_one_left := orderNerveRealizationBlend_one f hf g hg hc

end
end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
open scoped unitInterval Topology Classical
section
/-! An actual homotopy equivalence from the realization of a poset mapping
cylinder to its base when the outer poset has height at most one. Collapsing
outer edge vertices first and outer zero vertices second gives two genuine
contiguous homotopies; pointwise order comparison is not mistaken for
cross-comparability. -/

theorem orderNerveRealizationMap_congr {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {f g : P → Q} (hf : Monotone f) (hg : Monotone g) (he : f = g)
    (x : orderNerveRealization P) :
    orderNerveRealizationMap f hf x = orderNerveRealizationMap g hg x := by
  subst g
  rfl

variable {X S : Type} [PartialOrder X] [PartialOrder S]
  (a : S →o X) (d : S → ℕ) (hd : StrictMono d) (hd₁ : ∀ s, d s ≤ 1)

include hd hd₁ in
theorem rankOne_maximal {s t : S} (hs : d s = 1) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  grind

include hd in
theorem rankOne_minimal {s t : S} (ht : d t = 0) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  omega

def cylinderHalfCollapse : CylP a → CylP a
  | .inl x => .inl x
  | .inr s => if d s = 1 then .inl (a s) else .inr s

include hd hd₁ in
theorem cylinderHalfCollapse_monotone : Monotone (cylinderHalfCollapse a d) := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · exact hpq.elim
  · change a s ≤ y at hpq
    change CylP.le a _ _
    grind [cylinderHalfCollapse, CylP.le]
  · change s ≤ t at hpq
    by_cases hs : d s = 1
    · grind [rankOne_maximal]
    · by_cases ht : d t = 1
      · change ((if d s = 1 then _ else Sum.inr s) : CylP a) ≤
          (if d t = 1 then _ else Sum.inr t)
        rw [if_neg hs, if_pos ht]
        exact a.monotone hpq
      · change CylP.le a _ _
        simp_all [cylinderHalfCollapse, CylP.le]

def cylinderRealizationInclusion :
    C(orderNerveRealization X, orderNerveRealization (CylP a)) :=
  ⟨orderNerveRealizationMap (cylIn a) (cylIn_monotone a),
    (orderNerveRealizationMap (cylIn a) (cylIn_monotone a)).hom.continuous⟩

def cylinderRealizationRetraction :
    C(orderNerveRealization (CylP a), orderNerveRealization X) :=
  ⟨orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a),
    (orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a)).hom.continuous⟩

def rankOneCylinderRealizationDeformation : ContinuousMap.Homotopy
    (ContinuousMap.id (orderNerveRealization (CylP a)))
    ((cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a)) := by
  let H₀ := orderNerveRealizationContiguousHomotopy id monotone_id
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (by
      intro p q hpq
      rcases p with x | s <;> rcases q with y | t
      · exact hpq
      · by_cases ht : d t = 1
        · rw [cylinderHalfCollapse, if_pos ht]
          rcases hpq with h | h
          · exact h.elim
          aesop
        simp_all [cylinderHalfCollapse]
      · exact hpq
      · by_cases ht : d t = 1
        · rw [cylinderHalfCollapse, if_pos ht]
          rcases hpq with h | h
          · exact Or.inl (a.monotone h)
          · have he := rankOne_maximal d hd hd₁ ht h
            subst s
            exact Or.inl (le_refl _)
        simp_all [cylinderHalfCollapse])
  let H₁ := orderNerveRealizationContiguousHomotopy
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (cylCollapse a) (cylCollapse_monotone a) (by
      intro p q hpq
      rcases p with x | s <;> rcases q with y | t
      · exact hpq
      · rcases hpq with h | h
        · exact h.elim
        aesop
      · rcases hpq with h | h
        · by_cases hs : d s = 1
          · change CylP.le a _ _ ∨
              CylP.le a _ _
            simpa  [cylinderHalfCollapse, if_pos hs, cylCollapse, cylRetr, cylIn, CylP.le] using
              (Or.inl h : a s ≤ y ∨ y ≤ a s)
          simp_all [cylinderHalfCollapse, cylCollapse, cylRetr, cylIn]
        trivial
      · by_cases hs : d s = 1
        · simp  [cylinderHalfCollapse, if_pos hs]
          exact hpq.elim (fun h => Or.inl (a.monotone h)) (fun h => Or.inr (a.monotone h))
        · apply Or.inl
          change ((if d s = 1 then _ else Sum.inr s) : CylP a) ≤ Sum.inl (a t)
          rw [if_neg hs]
          rcases hpq with h | h
          · exact a.monotone h
          · have he := rankOne_minimal d hd (by grind) h
            subst t
            exact le_rfl)
  have hzero :
      (⟨orderNerveRealizationMap id monotone_id,
        (orderNerveRealizationMap id monotone_id).hom.continuous⟩ :
          C(orderNerveRealization (CylP a), orderNerveRealization (CylP a))) =
        ContinuousMap.id _ := by
    apply ContinuousMap.ext
    exact orderNerveRealizationMap_id _
  have hone :
      (⟨orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a),
        (orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a)).hom.continuous⟩ :
          C(orderNerveRealization (CylP a), orderNerveRealization (CylP a))) =
      (cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a) := by
    ext x
    exact (orderNerveRealizationMap_comp _ _
      _ _ x).symm
  exact (hzero ▸ hone ▸ H₀.trans H₁)

def rankOneCylinderRealizationHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (CylP a)) (orderNerveRealization X) where
  toFun := cylinderRealizationRetraction a
  invFun := cylinderRealizationInclusion a
  left_inv := ⟨(rankOneCylinderRealizationDeformation a d hd hd₁).symm⟩
  right_inv := by rw [(by
    ext x
    change orderNerveRealizationMap _ _
      (orderNerveRealizationMap _ _ x) = x
    rw [orderNerveRealizationMap_comp]
    exact (orderNerveRealizationMap_congr _ monotone_id rfl x).trans
      (orderNerveRealizationMap_id _ _) : (cylinderRealizationRetraction a).comp (cylinderRealizationInclusion a) =
      ContinuousMap.id (orderNerveRealization X))]

end
end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory
/-- Combinatorial connectivity and simple connectivity imply genuine topological
simple connectivity of the poset-nerve realization. No finiteness is required. -/
theorem orderNerveRealization_simplyConnected (P : Type) [PartialOrder P] [Nonempty P]
    (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    SimplyConnectedSpace (orderNerveRealization P) := by
  classical
  let a : P := Classical.choice inferInstance
  letI := orderNerveRealization_pathConnectedSpace P hconn
  obtain ⟨k, hk⟩ := (by
    letI : Nonempty P := ⟨a⟩
    letI := orderNerveRealization_pathConnectedSpace P hconn
    let F := orderNerveRealizationFundamentalFunctor P
    let d  := fun p =>
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
        (orderNerveRealizationVertex a) (orderNerveRealizationVertex p))
    obtain ⟨k, hk⟩ := orderFunctor_exists_coherent_arrows F a d hconn hsc
    exact ⟨k, fun {p q} h => hk (homOfLE h)⟩ : ∃ k : ∀ p : P, FundamentalGroupoid.mk (orderNerveRealizationVertex a) ⟶
        FundamentalGroupoid.mk (orderNerveRealizationVertex p),
      ∀ {p q : P} (h : p ≤ q),
        k p ≫ Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath h) = k q)
  choose v r hr using (fun x : orderNerveRealization P => (by
    obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
    obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s.val 0
    let r₀ := (PathConnectedSpace.joined w z).somePath.map
      (orderNerveRealizationSimplex P s.val).hom.continuous
    let r : Path (orderNerveRealizationVertex (s.val.obj 0)) x := r₀.cast hw.symm hx.symm
    refine ⟨s.val.obj 0, r, ?_⟩
    intro v hv
    rw [← hx] at hv
    obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hv
    have hall : ∀ i, s.val.obj i ≤ v ∨ v ≤ s.val.obj i := by
      intro i
      rcases le_total i j with h | h
      · exact Or.inl (hj ▸ leOfHom (s.val.map (homOfLE h)))
      · exact Or.inr (hj ▸ leOfHom (s.val.map (homOfLE h)))
    exact ⟨hall 0, (by
      rintro y ⟨t, rfl⟩
      aesop : Set.range r ⊆ _).trans (orderNerveRealizationSimplex_supported _ s.val hall)⟩ : ∃ (p : P) (r : Path (orderNerveRealizationVertex p) x),
      ∀ v : P, x ∈ orderNerveRealizationOpenStar P v →
        (p ≤ v ∨ v ≤ p) ∧
        Set.range r ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
          Set (orderNerveRealization P))))
  let R : ∀ x : orderNerveRealization P,
      FundamentalGroupoid.mk (orderNerveRealizationVertex a) ⟶ FundamentalGroupoid.mk x :=
    fun x => k (v x) ≫ Path.Homotopic.Quotient.mk (r x)
  have hstar (x : orderNerveRealization P) (b : P)
      (hx : x ∈ orderNerveRealizationOpenStar P b) :
      ∃ p : Path (orderNerveRealizationVertex b) x,
        Set.range p ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
          Set (orderNerveRealization P)) ∧
        k b ≫ Path.Homotopic.Quotient.mk p = R x := by
    obtain ⟨hcomp, hrad⟩ := hr x b hx
    have he : ∃ e : Path (orderNerveRealizationVertex b) (orderNerveRealizationVertex (v x)),
        Set.range e ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
          Set (orderNerveRealization P)) ∧
        k b ≫ Path.Homotopic.Quotient.mk e = k (v x) := by
      rcases hcomp with h | h
      · refine ⟨(orderNerveRealizationEdgePath h).symm, ?_, ?_⟩
        · erw [Path.symm_range]
          exact orderNerveRealizationEdgePath_supported h b (Or.inl h) (Or.inl le_rfl)
        · change k b ≫ Groupoid.inv (Path.Homotopic.Quotient.mk
            (orderNerveRealizationEdgePath h)) = k (v x)
          erw [← hk h, Category.assoc, Groupoid.comp_inv, Category.comp_id]
      · exact ⟨orderNerveRealizationEdgePath h,
          orderNerveRealizationEdgePath_supported h b (Or.inl le_rfl) (Or.inr h), hk h⟩
    obtain ⟨e, he, hke⟩ := he
    refine ⟨e.trans (r x), ?_, ?_⟩
    · erw [Path.trans_range]
      exact Set.union_subset he hrad
    · change k b ≫ (Path.Homotopic.Quotient.mk e ≫ Path.Homotopic.Quotient.mk (r x)) = _
      erw [← Category.assoc, hke]
  have hlocal {x y : orderNerveRealization P} (p : Path x y)
      (hp : ∃ b, Set.range p ⊆ orderNerveRealizationOpenStar P b) :
      R x ≫ Path.Homotopic.Quotient.mk p = R y := by
    obtain ⟨b, hp⟩ := hp
    obtain ⟨e, he, hke⟩ := hstar x b (hp p.source_mem_range)
    obtain ⟨f, hf, hkf⟩ := hstar y b (hp p.target_mem_range)
    letI := orderNerveRealization_closedStar_contractible b
    have hC : IsSimplyConnected (orderNerveRealizationSubcomplex P
        (orderNerveVertexStar P b) : Set (orderNerveRealization P)) := by
      change SimplyConnectedSpace _
      infer_instance
    have hh : (e.trans p).Homotopic f := paths_homotopic_of_range_subset hC _ _ (by
      erw [Path.trans_range]
      exact Set.union_subset he (hp.trans (orderNerveRealizationOpenStar_subset_subcomplex b))) hf
    erw [← hke, ← hkf, Category.assoc]
    apply congrArg (fun q => k b ≫ q)
    exact Quotient.sound hh
  have hall {x y : orderNerveRealization P} (p : Path x y) :
      R x ≫ Path.Homotopic.Quotient.mk p = R y := by
    refine FiniteChains.OpenCoverPaths.path_induction
      (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
      (orderNerveRealizationOpenStar_cover P)
      (fun {x y} q => R x ≫ Path.Homotopic.Quotient.mk q = R y) ?_ ?_ ?_ p
    · intro x y z p q hp hq
      change R x ≫ (Path.Homotopic.Quotient.mk p ≫ Path.Homotopic.Quotient.mk q) = R z
      erw [← Category.assoc, hp, hq]
    · intro x y p q hpq hp
      have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := Quotient.sound hpq
      rwa [← he]
    · exact hlocal
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  have he : (Path.Homotopic.Quotient.mk p : End (FundamentalGroupoid.mk x)) =
      𝟙 (FundamentalGroupoid.mk x) := by
    apply (cancel_epi (R x)).mp
    simpa only [Category.comp_id] using hall p
  exact Quotient.exact he

end FiniteChains.Comb
namespace FiniteChains.Comb
/-- The actual realization of the path-class universal order is topologically
simply connected, without any connectedness assumption on the base poset. -/
theorem uOrderRealization_simplyConnected {P : Type} [PartialOrder P] (a : P) :
    SimplyConnectedSpace (orderNerveRealization (UOrder P a)) := by
  letI : Nonempty (UOrder P a) := ⟨UV.base (orderCx P) a⟩
  exact orderNerveRealization_simplyConnected _
    uOrder_complex_isConnected uOrder_complex_simplyConnected

open Topology
open scoped Classical
section
/-! Actual topological coverings obtained from the already constructed open-star sheets. -/

theorem open_iff_of_sheet {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] (f : C(E, X))
    {U : Set E} {V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (he : ∀ z : U, (e z).val = f z.val)
    {W : Set X} (hW : W ⊆ V) :
    IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U) := by
  constructor
  · intro h
    exact (h.preimage f.continuous).inter hU
  · intro h
    have hi := hV.isOpenMap_subtype_val _ (e.isOpen_preimage.mp (by
      convert (h.preimage continuous_subtype_val) using 1
      grind : IsOpen (e ⁻¹' ((Subtype.val : V → X) ⁻¹' W))))
    have hr : (Subtype.val : V → X) '' (Subtype.val ⁻¹' W) = W := by
      ext x
      constructor
      · simp
      · intro hx
        exact ⟨⟨x, hW hx⟩, hx, rfl⟩
    grind

namespace IsPosetCover
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A sheet over a chosen lifted vertex, with its target identified with the chosen base star. -/
def realizationSheetHomeomorph (hf : IsPosetCover f) (q : Q)
    (v : {p : P // f p = q}) :
    orderNerveRealizationOpenStar P v.val ≃ₜ orderNerveRealizationOpenStar Q q :=
  (hf.vertexOpenStarHomeomorph v.val).trans
    (Homeomorph.setCongr (congrArg (orderNerveRealizationOpenStar Q) v.property))

/-- The realization of every poset covering is a genuine Mathlib covering map. -/
theorem realizationMap_isCoveringMap (hf : IsPosetCover f) :
    IsCoveringMap (orderNerveRealizationMap f hf.mono) := by
  intro x
  obtain ⟨q, hq⟩ := orderNerveRealizationOpenStar_cover Q x
  let I := {p : P // f p = q}
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨v, hv⟩ := hf.surj q
  letI : Nonempty I := ⟨⟨v, hv⟩⟩
  letI : Nonempty _ := ⟨orderNerveRealizationVertex v⟩
  let F : C(orderNerveRealization P, orderNerveRealization Q) :=
    ⟨orderNerveRealizationMap f hf.mono, (orderNerveRealizationMap f hf.mono).hom.continuous⟩
  let U : I → _ := fun i => orderNerveRealizationOpenStar P i.val
  let V := orderNerveRealizationOpenStar Q q
  let e : ∀ i , U i ≃ₜ V := hf.realizationSheetHomeomorph q
  have he : ∀ i z, (e i z).val = F z.val :=
    fun v z => hf.vertexOpenStarHomeomorph_coe v.val z
  let t := IsOpen.trivializationDiscrete  U V
    (orderNerveRealizationOpenStar_isOpen Q q)
    (fun i {_} hW => open_iff_of_sheet F (orderNerveRealizationOpenStar_isOpen P i.val)
      (orderNerveRealizationOpenStar_isOpen Q q) _ (he i) hW)
    (by
      intro i a ha b hb hab
      have hh  :=
        Subtype.ext ((he i ⟨a, ha⟩).trans (hab.trans (he i ⟨b, hb⟩).symm))
      simp_all)
    (by
      intro i y hy
      refine ⟨_, ((e i).symm ⟨y, hy⟩).property, ?_⟩
      rw [← he i, (e i).apply_symm_apply])
    (fun i j hij => hf.realizationOpenStar_disjoint (fun h => hij (Subtype.ext h))
        (i.property.trans j.property.symm))
    (by
      intro y hy
      obtain ⟨p, hp, hyp⟩ := (orderNerveRealizationMap_mem_openStar_iff f hf.mono y q).mp hy <;> aesop)
  exact (IsEvenlyCovered.of_trivialization (t := t) hq).to_isEvenlyCovered_preimage

end IsPosetCover
end
end FiniteChains.Comb
namespace FiniteChains.Comb
open scoped Classical unitInterval
/-! The actual realization of `WithTop P` is the radial cone on the actual
realization of `P`. The equal-fiber statement records the collapsed radius-zero
face exactly; no abstract cone-realization comparison is assumed. -/

variable (P : Type) [PartialOrder P]

def orderNerveConeBase : C(orderNerveRealization P, orderNerveRealization (WithTop P)) :=
  (orderNerveRealizationMap (fun p : P => (p : WithTop P)) WithTop.coe_mono).hom

def orderNerveRadialCone : C(I × orderNerveRealization P,
    orderNerveRealization (WithTop P)) where
  toFun rx := orderNerveRealizationCone (⊤ : WithTop P)
    (fun _ => Or.inl le_top) (unitInterval.symm rx.1) (orderNerveConeBase P rx.2)
  continuous_toFun := (orderNerveRealizationCone_continuous
    (⊤ : WithTop P) (fun _ => Or.inl le_top)).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((orderNerveConeBase P).continuous.comp continuous_snd))

@[simp] theorem orderNerveConeBase_coordinate (x : orderNerveRealization P) (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) p =
      orderNerveRealizationCoordinates P x p :=
  orderNerveRealizationCoordinates_map_injective _ WithTop.coe_mono
    WithTop.coe_injective x p

@[simp] theorem orderNerveConeBase_top (x : orderNerveRealization P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) ⊤ = 0 :=
  orderNerveRealizationCoordinates_map_outside _ WithTop.coe_mono x ⊤
    (by simp)

@[simp] theorem orderNerveRadialCone_top (r : I) (x : orderNerveRealization P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) ⊤ =
      1 - (r : ℝ) := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_coordinate (r : I) (x : orderNerveRealization P)
    (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) p =
      (r : ℝ) * orderNerveRealizationCoordinates P x p := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_zero (x : orderNerveRealization P) :
    orderNerveRadialCone P (0, x) = orderNerveRealizationVertex (⊤ : WithTop P) := by
  simp [orderNerveRadialCone]

@[simp] theorem orderNerveRadialCone_one (x : orderNerveRealization P) :
    orderNerveRadialCone P (1, x) = orderNerveConeBase P x := by
  simp [orderNerveRadialCone]

theorem orderNerveRadialCone_eq_iff (a b : I × orderNerveRealization P) :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have ht := (orderNerveRadialCone_top P a.1 a.2).symm.trans
      ((congrArg _ h).trans
        (orderNerveRadialCone_top P b.1 b.2))
    refine ⟨(Subtype.ext (by linarith)), ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      apply orderNerveRealizationCoordinates_injective P
      funext p
      have hp := (orderNerveRadialCone_coordinate P a.1 a.2 p).symm.trans
        ((congrArg _ h).trans
          (orderNerveRadialCone_coordinate P b.1 b.2 p))
      grind
  aesop

theorem orderNerveRadialCone_surjective [Fintype P] [Nonempty P] :
    Function.Surjective (orderNerveRadialCone P) := by
  intro x
  let c := orderNerveRealizationCoordinates _ x
  have hc p : 0 ≤ c p := orderNerveRealizationCoordinates_nonneg x p
  have hsum : c ⊤ + ∑ p : P, c p = 1 := by
    have hs := orderNerveRealizationCoordinates_sum x
    change (∑ p : Option P, c p) = 1 at hs
    aesop
  have hsnonneg : 0 ≤ ∑ p : P, c p := Finset.sum_nonneg (fun p _ => hc p)
  let r : I := ⟨1 - c ⊤, by grind⟩
  have hsumr : ∑ p : P, c p = (r : ℝ) := by grind
  by_cases hr : r = 0
  · let p₀ : P := Classical.choice inferInstance
    refine ⟨(0, orderNerveRealizationVertex p₀), ?_⟩
    apply orderNerveRealizationCoordinates_injective _
    funext p
    induction p using WithTop.recTopCoe with
    | top =>
        have hz := congrArg (fun t : I => (t : ℝ)) hr
        dsimp  at hz
        simp  [orderNerveRealizationCoordinates_vertex]
        grind
    | coe p =>
        have hp : c p ≤ ∑ q : P, c q :=
          Finset.single_le_sum (f := fun q : P => _)
            (fun q _ => hc q) (Finset.mem_univ p)
        erw [hsumr, hr] at hp
        simp   at hp
        simp  [orderNerveRealizationCoordinates_vertex, ite_false]
        grind
  · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1
      (fun hz => hr (Subtype.ext hz.symm))
    let d : P → ℝ := fun p => c p / r
    obtain ⟨y, hy⟩ := orderNerveRealizationCoordinates_exists d (fun p => div_nonneg (hc p) r.property.1) (by
      erw [← Finset.sum_div, hsumr, div_self (ne_of_gt hrpos)]) (by
      intro p hp q hq hpq
      have h := orderNerveRealizationCoordinates_support_chain x ((div_pos_iff_of_pos_right hrpos).mp hp) ((div_pos_iff_of_pos_right hrpos).mp hq)
        (fun he => hpq (WithTop.coe_injective he))
      simp_all)
    refine ⟨(r, y), ?_⟩
    apply orderNerveRealizationCoordinates_injective _
    funext p
    induction p using WithTop.recTopCoe with
    | top =>
        aesop
    | coe p =>
        grind [orderNerveRadialCone_coordinate]

end FiniteChains.Comb
section
/-! The explicit cycle boundary parametrization is natural under a map
preserving the ordered vertex enumeration. Pending Lean verification. -/

noncomputable section
open scoped Classical unitInterval
open Set Topology

namespace FiniteChains.RelativeAttachment

theorem arcConcat_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (n : ℕ) (v : Fin (n + 2) → X) (w : Fin (n + 2) → Y)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ))
    (G : ∀ i : Fin (n + 1), Path (w i.castSucc) (w i.succ))
    (h : ∀ i t, f (F i t) = G i t) (t : I) :
    f (arcConcat n v F t) = arcConcat n w G t := by
  induction n generalizing t with
  | zero => aesop
  | succ n ih =>
    simp only [arcConcat, Path.trans_apply]
    split_ifs
    · exact ih _ _
        _ _
        (fun i s => h i.castSucc s) _
    · exact h _ _

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb
open RelativeAttachment

namespace FinitePosetCycle

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ}
  (C : FinitePosetCycle P n) (D : FinitePosetCycle Q n)
  (f : P → Q) (hf : Monotone f) (hv : ∀ i, f (C.vertex i) = D.vertex i)

include hv in
theorem edge_natural (i : Fin (n + 1)) (t : I) :
    orderNerveRealizationMap f hf (C.edge i t) = D.edge i t := by
  have h := Comb.orderNerveComparablePath_natural f hf
    (C.consecutive i) ((C.consecutive i).imp (fun h => hf h) (fun h => hf h)) t
  grind [edge]

include hv in
theorem lastEdge_natural (t : I) :
    orderNerveRealizationMap f hf (C.lastEdge t) = D.lastEdge t := by
  apply (Comb.orderNerveComparablePath_natural f hf
    C.closing (C.closing.imp (fun h => hf h) (fun h => hf h)) t).trans
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  simp  [lastEdge, orderNerveComparablePath_coordinates, hv]

include hv in
theorem traversal_natural (t : I) :
    orderNerveRealizationMap f hf (C.traversal t) = D.traversal t := by
  simp only [traversal, Path.trans_apply]
  split_ifs
  · exact (arcConcat_natural _ n
    (orderNerveRealizationVertex ∘ C.vertex) (orderNerveRealizationVertex ∘ D.vertex)
    C.edge D.edge (C.edge_natural D f hf hv)) _
  · exact C.lastEdge_natural D f hf hv _

theorem boundaryHomeomorph_traversal (t : I) :
    C.boundaryHomeomorph (C.traversal t) =
      unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) := by
  apply C.boundaryHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change C.traversal t = simpleLoopBoundaryHomeomorph C.traversal
    C.traversal_surjective C.traversal_fiber
      _
  simp [simpleLoopBoundaryHomeomorph]

theorem boundaryHomeomorph_natural_cast {m : ℕ} (D' : FinitePosetCycle Q m)
    (hnm : n = m) (f' : P → Q) (hf' : Monotone f')
    (hv' : ∀ i, f' (C.vertex i) = D'.vertex (Fin.cast (congrArg (fun k => k + 2) hnm) i))
    (x : orderNerveRealization P) :
    D'.boundaryHomeomorph (orderNerveRealizationMap f' hf' x) = C.boundaryHomeomorph x := by
  subst m
  obtain ⟨t, rfl⟩ := C.traversal_surjective x
  rw [C.traversal_natural D' f' hf' hv', D'.boundaryHomeomorph_traversal,
    C.boundaryHomeomorph_traversal]

end FinitePosetCycle
end FiniteChains.Comb

end
end
namespace FiniteChains.PresModel
open Set Topology Comb RelativeAttachment
open scoped Classical unitInterval
section
/-! The actual valid relator-circle realization is homeomorphic to the
normed-circle boundary. Its traversal visits cor, cedgL, cmid, cedgR for
each letter, in that order. Only word length and positions enter the
parametrization. Pending Lean verification. -/

def cPosCyclicIndex : CPos ≃ Fin 4 where
  toFun
    | .cor => 0
    | .cedgL => 1
    | .cmid => 2
    | .cedgR => 3
  invFun i := ![CPos.cor, CPos.cedgL, CPos.cmid, CPos.cedgR] i
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {A J : Type} (w : J → List (A × Bool)) (j : J)

def relatorCircleProductEquiv : RelatorCircle w j ≃ Fin (w j).length × CPos where
  toFun x := (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  invFun x := relatorCirclePoint w j x.1 x.2
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext x.property.1.symm rfl
  right_inv _ := rfl

def relatorCircleIndexEquiv : RelatorCircle w j ≃ Fin ((w j).length * 4) :=
  (relatorCircleProductEquiv w j).trans
    ((Equiv.prodCongr (Equiv.refl _) cPosCyclicIndex).trans finProdFinEquiv)

variable (hn : 0 < (w j).length)

theorem relatorCircleIndex_symm_pair (k : Fin (w j).length) (t : Fin 4) :
    (relatorCircleIndexEquiv w j).symm (finProdFinEquiv (k, t)) =
      relatorCirclePoint w j k (cPosCyclicIndex.symm t) := by
  apply (relatorCircleIndexEquiv w j).injective
  change _ = finProdFinEquiv (k, cPosCyclicIndex (cPosCyclicIndex.symm t))
  simp

def relatorCircleSuccessor (x : RelatorCircle w j) : RelatorCircle w j :=
  let k : Fin (w j).length := ⟨x.val.2.1, x.property.2⟩
  match x.val.2.2 with
  | .cor => relatorCirclePoint w j k .cedgL
  | .cedgL => relatorCirclePoint w j k .cmid
  | .cmid => relatorCirclePoint w j k .cedgR
  | .cedgR => relatorCirclePoint w j
      ⟨(k.val + 1) % (w j).length, Nat.mod_lt _ hn⟩ .cor

theorem relatorCircleSuccessor_comparable (x : RelatorCircle w j) :
    x ≤ relatorCircleSuccessor w j hn x ∨ relatorCircleSuccessor w j hn x ≤ x := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change j' = j at hj
  subst j'
  cases t
  · exact Or.inl (TCirc.cor_le_cedgL w hk)
  · exact Or.inl (TCirc.cmid_le_cedgR w hk)
  · exact Or.inr (TCirc.cmid_le_cedgL w hk)
  · exact Or.inr (TCirc.cor_csucc_le_cedgR w hk)

theorem relatorCircle_le_neighbors (a b : RelatorCircle w j) (hne : a ≠ b) (hab : a ≤ b) :
    relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a := by
  rcases hab with he | he
  · exact (hne (Subtype.ext he)).elim
  rcases a with ⟨⟨ja, ka, ta⟩, hja, hka⟩
  rcases b with ⟨⟨jb, kb, tb⟩, hjb, hkb⟩
  obtain ⟨_, _, ht⟩ := he <;> aesop

theorem relatorCircleSuccessor_index (x : RelatorCircle w j) :
    (relatorCircleIndexEquiv w j (relatorCircleSuccessor w j hn x)).val =
      if (relatorCircleIndexEquiv w j x).val + 1 < (w j).length * 4 then
        (relatorCircleIndexEquiv w j x).val + 1 else 0 := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change k < _ at hk
  cases t
  · change 1 + 4 * k = if 0 + 4 * k + 1 < _ then 0 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 3 + 4 * k = if 2 + 4 * k + 1 < _ then 2 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 2 + 4 * k = if 1 + 4 * k + 1 < _ then 1 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 0 + 4 * ((k + 1) % _) =
      if 3 + 4 * k + 1 < _ then 3 + 4 * k + 1 else 0
    by_cases hnext : k + 1 < (w j).length
    · rw [Nat.mod_eq_of_lt hnext]
      split_ifs <;> omega
    · rw [(by omega : k + 1 = (w j).length), Nat.mod_self]
      split_ifs <;> omega

def relatorCircleSize : ℕ := (w j).length * 4 - 2

include hn in
theorem relatorCircleSize_add_two : relatorCircleSize w j + 2 = (w j).length * 4 := by
  grind [relatorCircleSize]

def relatorCircleEnumeration : Fin (relatorCircleSize w j + 2) ≃ RelatorCircle w j :=
  (finCongr (relatorCircleSize_add_two w j hn)).trans (relatorCircleIndexEquiv w j).symm

theorem relatorCircleEnumeration_index (i : Fin (relatorCircleSize w j + 2)) :
    (relatorCircleIndexEquiv w j (relatorCircleEnumeration w j hn i)).val = i.val := by
  change (relatorCircleIndexEquiv w j
    ((relatorCircleIndexEquiv w j).symm _)).val = i.val
  simp

theorem relatorCircleEnumeration_next (i : Fin (relatorCircleSize w j + 1)) :
    relatorCircleSuccessor w j hn (relatorCircleEnumeration w j hn i.castSucc) =
      relatorCircleEnumeration w j hn i.succ := by
  apply (relatorCircleIndexEquiv w j).injective
  grind [relatorCircleSuccessor_index, relatorCircleEnumeration_index]

theorem relatorCircleEnumeration_last_next :
    relatorCircleSuccessor w j hn
      (relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1))) =
        relatorCircleEnumeration w j hn 0 := by
  apply (relatorCircleIndexEquiv w j).injective
  grind [relatorCircleSuccessor_index, relatorCircleEnumeration_index, relatorCircleSize]

theorem relatorCircle_next_edge (a : RelatorCircle w j) :
    (∃ i : Fin (relatorCircleSize w j + 1),
      a = relatorCircleEnumeration w j hn i.castSucc ∧
        relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn i.succ) ∨
    (a = relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1)) ∧
      relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn 0) := by
  obtain ⟨k, rfl⟩ := (relatorCircleEnumeration w j hn).surjective a
  refine Fin.lastCases ?_ ?_ k
  all_goals grind [relatorCircleEnumeration_last_next, relatorCircleEnumeration_next]

def relatorCircleCycle : FinitePosetCycle (RelatorCircle w j) (relatorCircleSize w j) where
  positive := by grind [relatorCircleSize]
  vertex := relatorCircleEnumeration w j hn
  consecutive i := by
    grind [relatorCircleSuccessor_comparable, relatorCircleEnumeration_next]
  closing := by
    grind [relatorCircleSuccessor_comparable, relatorCircleEnumeration_last_next]
  edges a b hne hab := by
    rcases (by
      all_goals grind [relatorCircle_le_neighbors] : relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a) with h | h
    · grind [relatorCircle_next_edge]
    grind [relatorCircle_next_edge]
  height x := circleDimension w x.val
  height_strict := fun _ _ h => circleDimension_strictMono w h
  height_le x := circleDimension_le_one w x.val

def relatorCircleTraversal := (relatorCircleCycle w j hn).traversal

/-- The actual valid relator-circle realization, with the explicit
once-around parametrization retained by the exported traversal lemmas. -/
def relatorCircleBoundaryHomeomorph :
    orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  (relatorCircleCycle w j hn).boundaryHomeomorph

end
end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb CategoryTheory
open scoped Topology
/-! The actual topological mapping cylinder in the presentation model
collapses to the subdivided rose. The outer attaching circles are sent
to the exact realization maps reading their prescribed words. -/

variable {A J : Type} (w : J → List (A × Bool))

def presCylinderRealizationHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (CylBase w))
      (orderNerveRealization (Rose A)) :=
  rankOneCylinderRealizationHomotopyEquiv (aHom w) (circleDimension w)
    (circleDimension_strictMono w) (circleDimension_le_one w)

end FiniteChains.PresModel
section
/-! Radial identification of an actual order-nerve cone with a genuine normed
disk. The input is the boundary homeomorphism; the extension, its inverse,
continuity, and exact boundary restriction are constructed here. -/

noncomputable section
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Classical

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def ballRadialQuotient : C(I × UnitBoundary E, ClosedUnitBall E) where
  toFun rx := ⟨(rx.1 : ℝ) • rx.2.val, by
    rw [norm_smul, Real.norm_of_nonneg rx.1.property.1, rx.2.property, mul_one]
    exact rx.1.property.2⟩
  continuous_toFun := by
    fun_prop

@[simp] theorem ballRadialQuotient_norm (r : I) (x : UnitBoundary E) :
    ‖(ballRadialQuotient E (r, x)).val‖ = (r : ℝ) := by
  change ‖_ • x.val‖ = _
  rw [norm_smul, Real.norm_of_nonneg r.property.1, x.property, mul_one]

@[simp] theorem ballRadialQuotient_one (x : UnitBoundary E) :
    ballRadialQuotient E (1, x) = unitBoundaryInclusion E x := by
  apply Subtype.ext
  exact one_smul ℝ x.val

theorem ballRadialQuotient_eq_iff (a b : I × UnitBoundary E) :
    ballRadialQuotient E a = ballRadialQuotient E b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have hr : a.1 = b.1 := Subtype.ext ((ballRadialQuotient_norm E a.1 a.2).symm.trans
      ((congrArg (fun x  => ‖x.val‖) h).trans
        (ballRadialQuotient_norm E b.1 b.2)))
    refine ⟨hr, ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      apply Subtype.ext
      have he := congrArg (fun x  => x.val) h
      change _ • a.2.val = _ • b.2.val at he
      simp_all
  · rintro ⟨hr, hz | hx⟩
    · apply Subtype.ext
      change _ • a.2.val = _ • b.2.val
      rw [← hr, hz]
      simp
    grind

theorem ballRadialQuotient_surjective (u : UnitBoundary E) :
    Function.Surjective (ballRadialQuotient E) := by
  intro x
  by_cases hx : x.val = 0
  · exact ⟨(0, u), Subtype.ext (by simp_all [ballRadialQuotient])⟩
  · let r : I := ⟨‖x.val‖, norm_nonneg _, x.property⟩
    let v : UnitBoundary E := ⟨‖x.val‖⁻¹ • x.val, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    refine ⟨(r, v), Subtype.ext ?_⟩
    change ‖x.val‖ • (_ • x.val) = x.val
    simp_all

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb
open RelativeAttachment
open scoped Classical unitInterval

variable {P : Type} [PartialOrder P] [Fintype P] [Nonempty P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : orderNerveRealization P ≃ₜ UnitBoundary E)

def coneBallQuotient : C(I × orderNerveRealization P, ClosedUnitBall E) :=
  (ballRadialQuotient E).comp
    ⟨fun rx => (rx.1, e rx.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

omit [Fintype P] [Nonempty P] [ProperSpace E] in
theorem coneBallQuotient_fibers (a b : I × orderNerveRealization P) :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      coneBallQuotient e a = coneBallQuotient e b := by
  rw [orderNerveRadialCone_eq_iff]
  change _ ↔ ballRadialQuotient E (a.1, e a.2) =
    ballRadialQuotient E (b.1, e b.2)
  rw [ballRadialQuotient_eq_iff]
  simp

/-- Extend a boundary homeomorphism radially over the actual order cone. -/
def orderNerveWithTopBallHomeomorph :
    orderNerveRealization (WithTop P) ≃ₜ ClosedUnitBall E := by
  letI : CompactSpace (UnitBoundary E) := isCompact_iff_compactSpace.mp
    (by
      simpa  [Metric.sphere] using isCompact_sphere (0 : E) 1 : IsCompact {x : E | ‖x‖ = 1})
  letI : CompactSpace (orderNerveRealization P) := e.isClosedEmbedding.compactSpace
  exact quotientSameFibersHomeomorph (orderNerveRadialCone P) (coneBallQuotient e)
    ((orderNerveRadialCone P).continuous.isClosedMap.isQuotientMap
      (orderNerveRadialCone P).continuous (orderNerveRadialCone_surjective P))
    ((coneBallQuotient e).continuous.isClosedMap.isQuotientMap
      (coneBallQuotient e).continuous (by
        let p₀ : P := Classical.choice inferInstance
        intro x
        obtain ⟨⟨r, u⟩, hu⟩ := ballRadialQuotient_surjective E
          (e (orderNerveRealizationVertex p₀)) x
        exact ⟨(r, e.symm u), by simpa only [coneBallQuotient, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] using hu⟩))
    (coneBallQuotient_fibers e)

theorem orderNerveWithTopBallHomeomorph_radial (r : I) (x : orderNerveRealization P) :
    orderNerveWithTopBallHomeomorph e (orderNerveRadialCone P (r, x)) =
      ballRadialQuotient E (r, e x) := quotientSameFibersHomeomorph_apply _ _ _ _ _ (r, x)

/-- The boundary restriction is exactly the supplied map, with no reparametrization. -/
theorem orderNerveWithTopBallHomeomorph_boundary (x : orderNerveRealization P) :
    orderNerveWithTopBallHomeomorph e (orderNerveConeBase P x) =
      unitBoundaryInclusion E (e x) := by
  rw [← orderNerveRadialCone_one P x, orderNerveWithTopBallHomeomorph_radial,
    ballRadialQuotient_one]

end FiniteChains.Comb

end
end
namespace FiniteChains.Comb
open scoped Classical
/-! A closed principal lower ideal is literally the order cone on its strict
lower interval. The realized identification respects the boundary inclusion. -/

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (v : Q)
    (e : P ≃o StrictBelow v)

def lowerConeMap : WithTop P → Set.Iic v := WithTop.recTopCoe
  ⟨v, le_rfl⟩ (fun p => ⟨(e p).val, (e p).property.le⟩)

@[simp] theorem lowerConeMap_top : lowerConeMap v e ⊤ = ⟨v, le_rfl⟩ := rfl
@[simp] theorem lowerConeMap_coe (p : P) :
    lowerConeMap v e (p : WithTop P) = ⟨(e p).val, (e p).property.le⟩ := rfl

def lowerConeOrderIso : WithTop P ≃o Set.Iic v where
  toEquiv := Equiv.ofBijective (lowerConeMap v e) (by
    constructor
    · intro a b h
      induction a using WithTop.recTopCoe with
      | top =>
          induction b using WithTop.recTopCoe with
          | top => rfl
          | coe b => exact ((ne_of_lt (e b).property)
              (congrArg Subtype.val h).symm).elim
      | coe a =>
          induction b using WithTop.recTopCoe with
          | top => exact ((ne_of_lt (e a).property) (congrArg Subtype.val h)).elim
          | coe b =>
              exact congrArg _
                (e.injective (Subtype.ext (congrArg (fun y  => y.val) h)))
    · intro x
      by_cases hx : x.val = v
      · exact ⟨⊤, Subtype.ext hx.symm⟩
      · let p : StrictBelow v := ⟨x.val, lt_of_le_of_ne x.property hx⟩
        exact ⟨e.symm p, Subtype.ext
          (congrArg (fun y  => y.val) (e.apply_symm_apply p))⟩)
  map_rel_iff' := by
    intro a b
    induction a using WithTop.recTopCoe with
    | top =>
        induction b using WithTop.recTopCoe with
        | top => simp
        | coe b =>
            exact iff_of_false (not_le_of_gt (e b).property) (not_le_of_gt (WithTop.coe_lt_top b))
    | coe a =>
        induction b using WithTop.recTopCoe with
        | top => exact iff_of_true (e a).property.le le_top
        | coe b =>
            exact e.map_rel_iff.trans WithTop.coe_le_coe.symm

def lowerConeBoundary : P →o Set.Iic v where
  toFun p := ⟨(e p).val, (e p).property.le⟩
  monotone' := fun _ _ h => e.monotone h

theorem lowerConeRealization_boundary (x : orderNerveRealization P) :
    orderNerveRealizationOrderIso (lowerConeOrderIso v e) (orderNerveConeBase P x) =
      orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x := by
  change orderNerveRealizationMap _ _
      (orderNerveRealizationMap _ WithTop.coe_mono x) = _
  rw [orderNerveRealizationMap_comp]
  rfl

variable [Fintype P] [Nonempty P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (b : orderNerveRealization P ≃ₜ RelativeAttachment.UnitBoundary E)

def lowerConeBallHomeomorph :
    orderNerveRealization (Set.Iic v) ≃ₜ RelativeAttachment.ClosedUnitBall E :=
  (orderNerveRealizationOrderIso (lowerConeOrderIso v e)).symm.trans
    (orderNerveWithTopBallHomeomorph b)

theorem lowerConeBallHomeomorph_boundary (x : orderNerveRealization P) :
    lowerConeBallHomeomorph v e b
      (orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x) =
      RelativeAttachment.unitBoundaryInclusion E (b x) := by
  rw [← lowerConeRealization_boundary]
  change orderNerveWithTopBallHomeomorph b
      ((orderNerveRealizationOrderIso _).symm
        _) = _
  rw [Homeomorph.symm_apply_apply, orderNerveWithTopBallHomeomorph_boundary]

end FiniteChains.Comb
namespace FiniteChains.Comb
open RelativeAttachment
open scoped Classical unitInterval
section
/-! The actual radial cone/disk identification commutes with a relabelling
of its boundary poset when the boundary parametrizations agree. -/

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)

theorem orderNerveRadialCone_natural (r : I) (x : orderNerveRealization P) :
    orderNerveRealizationOrderIso e.withTopCongr (orderNerveRadialCone P (r, x)) =
      orderNerveRadialCone Q (r, orderNerveRealizationOrderIso e x) := by
  apply orderNerveRealizationCoordinates_injective _
  funext q
  obtain ⟨p, rfl⟩ := e.withTopCongr.surjective q
  change orderNerveRealizationCoordinates _
      (orderNerveRealizationMap e.withTopCongr e.withTopCongr.monotone
        _) _ = _
  rw [orderNerveRealizationCoordinates_map_injective _ _ e.withTopCongr.injective]
  induction p using WithTop.recTopCoe with
  | top =>
      simp
  | coe p =>
      change _ =
        orderNerveRealizationCoordinates _
          (orderNerveRadialCone Q (r, orderNerveRealizationOrderIso e x)) (e p)
      rw [orderNerveRadialCone_coordinate, orderNerveRadialCone_coordinate]
      exact congrArg _
        (orderNerveRealizationCoordinates_map_injective e e.monotone e.injective x p).symm

variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (bP : orderNerveRealization P ≃ₜ UnitBoundary E)
  (bQ : orderNerveRealization Q ≃ₜ UnitBoundary E)
  (hb : ∀ x, bQ (orderNerveRealizationOrderIso e x) = bP x)

include hb in
theorem orderNerveWithTopBallHomeomorph_natural (x : orderNerveRealization (WithTop P)) :
    orderNerveWithTopBallHomeomorph bQ (orderNerveRealizationOrderIso e.withTopCongr x) =
      orderNerveWithTopBallHomeomorph bP x := by
  obtain ⟨⟨r, y⟩, rfl⟩ := orderNerveRadialCone_surjective P x
  rw [orderNerveRadialCone_natural, orderNerveWithTopBallHomeomorph_radial,
    orderNerveWithTopBallHomeomorph_radial, hb]

end
end FiniteChains.Comb
namespace FiniteChains.Comb
open RelativeAttachment
open scoped Topology
/-! Replace the actual cone pieces by disks and their actual strict
boundaries by spheres, preserving the old inclusion. Circle geometry is
provided separately, one finite link at a time; the collection of cones
need not be finite. -/

variable {P J : Type} [PartialOrder P] (S : J → P → Prop)
  (C : J → Type) [∀ j, PartialOrder (C j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (e : ∀ j, C j ≃o StrictBelow (ConeAdj.apex (S := S) j))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (b : ∀ j, orderNerveRealization (C j) ≃ₜ UnitBoundary E)

def coneAdjLinkOrderIso (j : J) : C j ≃o ConeAdjBoundary S j :=
  (e j).trans (coneAdjBoundaryOrderIso S j).symm

def coneAdjLinkRealizationHomeomorph (j : J) :
    orderNerveRealization (C j) ≃ₜ orderNerveRealization (ConeAdjBoundary S j) :=
  orderNerveRealizationOrderIso (coneAdjLinkOrderIso S C e j)

def coneAdjSphereHomeomorph (j : J) :
    orderNerveRealization (ConeAdjBoundary S j) ≃ₜ UnitBoundary E :=
  (coneAdjLinkRealizationHomeomorph S C e j).symm.trans (b j)

def coneAdjBallHomeomorph (j : J) :
    orderNerveRealization (ConeAdjDisk S j) ≃ₜ ClosedUnitBall E :=
  lowerConeBallHomeomorph (ConeAdj.apex j) (e j) (b j)

omit [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] in
theorem coneAdjLinkRealization_boundary (j : J) (x : orderNerveRealization (C j)) :
    orderNerveRealizationMap (Subtype.val : ConeAdjBoundary S j → ConeAdjDisk S j)
        (fun _ _ h => h) (coneAdjLinkRealizationHomeomorph S C e j x) =
      orderNerveRealizationMap (lowerConeBoundary (ConeAdj.apex j) (e j))
        (lowerConeBoundary (ConeAdj.apex j) (e j)).monotone x := by
  erw [orderNerveRealizationMap_comp]
  rfl

def coneAdjSphereFamilyHomeomorph :
    (Σ j, orderNerveRealization (ConeAdjBoundary S j)) ≃ₜ BoundaryFamily J E :=
  sigmaFiberHomeomorph (coneAdjSphereHomeomorph S C e b)

def coneAdjBallFamilyHomeomorph :
    (Σ j, orderNerveRealization (ConeAdjDisk S j)) ≃ₜ DiskFamily J E :=
  sigmaFiberHomeomorph (coneAdjBallHomeomorph S C e b)

def coneAdjDiskAttaching : C(BoundaryFamily J E, orderNerveRealization (ConeAdjBase S)) :=
  (coneAdjRealizationAttaching S).comp (coneAdjSphereFamilyHomeomorph S C e b).symm.toContinuousMap

omit [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] [NormedSpace ℝ E] [ProperSpace E] in
theorem coneAdjDiskAttaching_link (j : J) (x : orderNerveRealization (C j)) :
    coneAdjDiskAttaching S C e b ⟨j, b j x⟩ =
      coneAdjRealizationAttaching S ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ := by
  change coneAdjRealizationAttaching S
    _ = _
  erw [← (by
    change (⟨j, b j _⟩ : BoundaryFamily J E) = _
    simp : coneAdjSphereFamilyHomeomorph S C e b
      ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ = ⟨j, b j x⟩), Homeomorph.symm_apply_apply]

theorem coneAdjRealizationBoundary_injective : Function.Injective (coneAdjRealizationBoundary S) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have hk : j = k := congrArg Sigma.fst h
  subst k
  exact congrArg _ (orderNerveRealizationMap_injective
    Subtype.val _
    Subtype.val_injective (eq_of_heq (Sigma.mk.inj h).2))

def coneAdjAttachmentDiskHomeomorph :
    RelativeAttachment.Space (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
      ≃ₜ DiskAttachment (coneAdjDiskAttaching S C e b) :=
  attachmentDiagramHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
    (coneAdjSphereFamilyHomeomorph S C e b).toEquiv (Homeomorph.refl _)
    (coneAdjBallFamilyHomeomorph S C e b)
    (fun a => by
      change coneAdjRealizationAttaching S a = coneAdjRealizationAttaching S
        _
      simp)
    (fun a => by
      rcases a with ⟨j, x⟩
      exact congrArg _ (by
        have h := lowerConeBallHomeomorph_boundary _ (e j) (b j)
          ((coneAdjLinkRealizationHomeomorph S C e j).symm x)
        erw [← coneAdjLinkRealization_boundary S C e j, Homeomorph.apply_symm_apply] at h
        exact h : coneAdjBallHomeomorph S C e b j
        (orderNerveRealizationMap Subtype.val (fun _ _ h => h) x) =
      unitBoundaryInclusion E (coneAdjSphereHomeomorph S C e b j x)))
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (coneAdjRealizationBoundary_injective S)

/-- The realization is a genuine family of disks attached to its old part. -/
def coneAdjRealizationDiskHomeomorph :
    orderNerveRealization (ConeAdj S) ≃ₜ DiskAttachment (coneAdjDiskAttaching S C e b) :=
  (coneAdjRealizationAttachmentHomeomorph S).symm.trans
    (coneAdjAttachmentDiskHomeomorph S C e b)

@[simp] theorem coneAdjRealizationDiskHomeomorph_old
    (x : orderNerveRealization (ConeAdjBase S)) :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationOld S x) =
      old (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E) x := by
  erw [← coneAdjRealizationAttachmentHomeomorph_old]
  change coneAdjAttachmentDiskHomeomorph S C e b
    _ = _
  erw [Homeomorph.symm_apply_apply]
  rfl

@[simp] theorem coneAdjRealizationDiskHomeomorph_cell
    (z : Σ j, orderNerveRealization (ConeAdjDisk S j)) :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationCell S z) =
      cell (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
        (coneAdjBallFamilyHomeomorph S C e b z) := by
  erw [← coneAdjRealizationAttachmentHomeomorph_cell]
  change coneAdjAttachmentDiskHomeomorph S C e b
    _ = _
  erw [Homeomorph.symm_apply_apply]
  exact attachmentDiagramHomeomorph_cell ..

end FiniteChains.Comb
namespace FiniteChains.PresModel
open Comb RelativeAttachment
open scoped Topology
section
/-! The presentation-poset realization is equivalent to actual disks
attached to its subdivided rose. The attaching map of each disk is
exactly the realized letter-reading map with the specified circle
parametrization. No presentation-to-CW comparison is assumed. -/

variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])

local instance relatorCircleFintype (j : J) : Fintype (RelatorCircle w j) := Fintype.ofFinite _

def presOldCylinderHomeomorph :
    orderNerveRealization (ConeAdjBase (circSet w)) ≃ₜ orderNerveRealization (CylBase w) :=
  orderNerveRealizationOrderIso (coneAdjBaseOrderIso (S := circSet w))

def presOldRoseHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (ConeAdjBase (circSet w)))
      (orderNerveRealization (Rose A)) :=
  (presOldCylinderHomeomorph w).toHomotopyEquiv.trans (presCylinderRealizationHomotopyEquiv w)

def presCircleWordMap (j : J) :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (Rose A)) :=
  ⟨orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h),
    (orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h)).hom.continuous⟩

theorem presOldRoseHomotopyEquiv_link (j : J)
    (x : orderNerveRealization (RelatorCircle w j)) :
    presOldRoseHomotopyEquiv w
      (coneAdjRealizationAttaching (circSet w)
        ⟨j, coneAdjLinkRealizationHomeomorph (circSet w)
          (RelatorCircle w) (relatorCircleOrderIso w) j x⟩) =
      presCircleWordMap w j x := by
  have hp c :
      coneAdjBaseOrderIso (coneAdjBoundaryToBase _ j
        (coneAdjLinkOrderIso _ _ (relatorCircleOrderIso w) j c)) =
      cylOuter _ c.val := by
    apply ConeAdj.inc_injective 
    exact Classical.choose_spec
      (coneAdjBoundaryToBase _ j
        _).property
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp,
    orderNerveRealizationMap_comp]
  exact orderNerveRealizationMap_congr _ _ (by
    aesop) x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (b : ∀ j, orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary E)

def presCylinderDiskAttaching :
    C(BoundaryFamily J E, orderNerveRealization (ConeAdjBase (circSet w))) :=
  coneAdjDiskAttaching (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) b

def presRoseDiskAttaching : C(BoundaryFamily J E, orderNerveRealization (Rose A)) :=
  (presOldRoseHomotopyEquiv w).toFun.comp (presCylinderDiskAttaching w b)

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem presRoseDiskAttaching_link (j : J) (x : orderNerveRealization (RelatorCircle w j)) :
    presRoseDiskAttaching w b ⟨j, b j x⟩ = presCircleWordMap w j x := by
  change presOldRoseHomotopyEquiv w
    _ = _
  erw [coneAdjDiskAttaching_link]
  grind [presOldRoseHomotopyEquiv_link]

/-- Both the cone attachment and the mapping-cylinder collapse are actual
maps; this equivalence has no unproved CW-model comparison as an input. -/
def presRealizationRoseDiskHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w))
      (DiskAttachment (presRoseDiskAttaching w b)) := by
  letI : ∀ j, Nonempty (RelatorCircle w j) := fun j => relatorCircle_nonempty w j (hw j)
  exact (coneAdjRealizationDiskHomeomorph (circSet w) (RelatorCircle w)
    (relatorCircleOrderIso w) b).toHomotopyEquiv.trans
      (diskAttachmentBaseChangeHomotopyEquiv (presCylinderDiskAttaching w b)
        (presOldRoseHomotopyEquiv w))

@[simp] theorem presRealizationRoseDiskHomotopyEquiv_old
    (x : orderNerveRealization (ConeAdjBase (circSet w))) :
    presRealizationRoseDiskHomotopyEquiv w hw b (coneAdjRealizationOld (circSet w) x) =
      old (presRoseDiskAttaching w b) (boundaryFamilyInclusion J E)
        (presOldRoseHomotopyEquiv w x) := by
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    _ = _
  aesop

end
/-! Specialize the actual cone/disk comparison to the explicit relator
circle geometry. No boundary-homeomorphism input remains in this API. -/

variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])

def presCircleBoundaryHomeomorph (j : J) :
    orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  relatorCircleBoundaryHomeomorph w j (List.length_pos_of_ne_nil (hw j))

def actualPresWordAttaching :
    C(BoundaryFamily J (Fin 2 → ℝ), orderNerveRealization (Rose A)) :=
  presRoseDiskAttaching w (presCircleBoundaryHomeomorph w hw)

abbrev ActualPresWordDisks := DiskAttachment (actualPresWordAttaching w hw)

def actualPresWordDiskComparison :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w)) (ActualPresWordDisks w hw) :=
  presRealizationRoseDiskHomotopyEquiv w hw (presCircleBoundaryHomeomorph w hw)

theorem actualPresWordAttaching_apply (z : BoundaryFamily J (Fin 2 → ℝ)) :
    actualPresWordAttaching w hw z =
      presCircleWordMap w z.1 ((presCircleBoundaryHomeomorph w hw z.1).symm z.2) :=
  (by
    rcases z with ⟨j, y⟩
    simpa using
      presRoseDiskAttaching_link w (presCircleBoundaryHomeomorph w hw) j (((presCircleBoundaryHomeomorph w hw) j).symm y) : presRoseDiskAttaching w (presCircleBoundaryHomeomorph w hw) z = presCircleWordMap w z.1 (((presCircleBoundaryHomeomorph w hw) z.1).symm z.2))

theorem actualPresWordAttaching_link (j : J) (x : orderNerveRealization (RelatorCircle w j)) :
    actualPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      presCircleWordMap w j x :=
  presRoseDiskAttaching_link w _ j x

@[simp] theorem actualPresWordDiskComparison_old
    (x : orderNerveRealization (ConeAdjBase (circSet w))) :
    actualPresWordDiskComparison w hw (coneAdjRealizationOld (circSet w) x) =
      old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        (presOldRoseHomotopyEquiv w x) :=
  presRealizationRoseDiskHomotopyEquiv_old w hw _ x

end FiniteChains.PresModel
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb
open scoped Topology
/-! Restrict a literal presentation-word embedding to each actual
relator circle. Positions, cyclic indices, and the letter-reading map
are retained exactly. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)

def relatorCircleMap (j : J) : RelatorCircle w j ↪o RelatorCircle v (h.cell j) where
  toFun x := ⟨h.circleFun x.val, by
    constructor
    · exact congrArg h.cell x.property.1
    · erw [h.word_length]
      exact x.property.2⟩
  inj' := fun _ _ he => Subtype.ext (h.circleFun_injective (congrArg Subtype.val he))
  map_rel_iff' := h.circleFun_le_iff _ _

@[simp] theorem relatorCircleMap_val (j : J) (x : RelatorCircle w j) :
    (h.relatorCircleMap j x).val = h.circleFun x.val := rfl

@[simp] theorem relatorCircleMap_position (j : J) (x : RelatorCircle w j) :
    (h.relatorCircleMap j x).val.2 = x.val.2 := rfl

@[simp] theorem relatorCircleMap_index (j : J) (x : RelatorCircle w j) :
    (relatorCircleIndexEquiv v (h.cell j) (h.relatorCircleMap j x)).val =
      (relatorCircleIndexEquiv w j x).val := rfl

def relatorCircleOrderIso (j : J) : RelatorCircle w j ≃o RelatorCircle v (h.cell j) where
  toEquiv := Equiv.ofBijective (h.relatorCircleMap j)
    ⟨(h.relatorCircleMap j).injective, by
      intro y
      let k : Fin (w j).length := ⟨y.val.2.1, by
        erw [← h.word_length j]
        exact y.property.2⟩
      refine ⟨relatorCirclePoint w j k y.val.2.2, ?_⟩
      apply Subtype.ext
      exact Prod.ext y.property.1.symm rfl⟩
  map_rel_iff' := (h.relatorCircleMap j).le_iff_le

def relatorCircleRealizationMap (j : J) :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (RelatorCircle v (h.cell j))) :=
  ⟨orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone,
    (orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone).hom.continuous⟩

theorem presCircleWordMap_natural (j : J) (x : orderNerveRealization (RelatorCircle w j)) :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (presCircleWordMap w j x) =
      presCircleWordMap v (h.cell j) (h.relatorCircleRealizationMap j x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf : (h.roseMap ∘ (fun c  => aFun w c.val)) =
      ((fun c  => aFun v c.val) ∘ h.relatorCircleMap j) := by
    funext c
    exact (h.attaching_map c.val).symm
  grind

end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb
/-! Literal presentation inclusions preserve the actual boundary-circle
parametrization exactly. No independent choice of circle coordinates is
made on the larger presentation. Pending Lean verification. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)

theorem relatorCircleSize_eq (j : J) :
    relatorCircleSize w j = relatorCircleSize v (h.cell j) := by
  simp  [relatorCircleSize, h.word_length]

/-- The actual boundary coordinates of every retained cell commute with
the literal presentation inclusion. -/
theorem relatorCircleBoundaryHomeomorph_natural (j : J)
    (hw : 0 < (w j).length) (hv : 0 < (v (h.cell j)).length)
    (x : orderNerveRealization (RelatorCircle w j)) :
    relatorCircleBoundaryHomeomorph v (h.cell j) hv
      (h.relatorCircleRealizationMap j x) =
        relatorCircleBoundaryHomeomorph w j hw x := (relatorCircleCycle w j hw).boundaryHomeomorph_natural_cast
    _ (h.relatorCircleSize_eq j)
    _ _
    fun i => by
      rfl x

theorem relatorCircleBoundaryHomeomorph_symm_natural (j : J)
    (hw : 0 < (w j).length) (hv : 0 < (v (h.cell j)).length)
    (z : FiniteChains.RelativeAttachment.UnitBoundary (Fin 2 → ℝ)) :
    h.relatorCircleRealizationMap j ((relatorCircleBoundaryHomeomorph w j hw).symm z) =
      (relatorCircleBoundaryHomeomorph v (h.cell j) hv).symm z := by
  apply (relatorCircleBoundaryHomeomorph v _ hv).injective
  rw [h.relatorCircleBoundaryHomeomorph_natural j hw hv, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains.Comb.IsPosetCover
open Topology
open scoped Classical
/-! Regularity on actual topological fibers, deduced from order deck transformations. -/

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- The realized projection is injective on each of its open-star sheets. -/
theorem realizationMap_injOn_openStar (hf : IsPosetCover f) (v : P) :
    (orderNerveRealizationOpenStar P v).InjOn (orderNerveRealizationMap f hf.mono) := by
  intro x hx y hy hxy
  have hh : hf.vertexOpenStarHomeomorph v ⟨x, hx⟩ =
      hf.vertexOpenStarHomeomorph v ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa  [hf.vertexOpenStarHomeomorph_coe] using hxy
  simp_all

/-- An order deck transformation realizes to a genuine topological deck transformation. -/
theorem realization_deck_commutes (hf : IsPosetCover f) (e : P ≃o P)
    (he : ∀ p, f (e p) = f p) (x : orderNerveRealization P) :
    orderNerveRealizationMap f hf.mono (orderNerveRealizationOrderIso e x) =
      orderNerveRealizationMap f hf.mono x := by
  change orderNerveRealizationMap f hf.mono
    (orderNerveRealizationMap e e.monotone x) = _
  rw [orderNerveRealizationMap_comp]
  have h : f ∘ e = f := funext he
  grind

/-- Transitivity of order deck transformations on vertex fibers implies regularity
of the actual covering, on all points of all topological fibers. -/
theorem realizationMap_regular (hf : IsPosetCover f)
    (hdeck : ∀ v w : P, f v = f w →
      ∃ e : P ≃o P, (∀ p, f (e p) = f p) ∧ e v = w) :
    Whitehead.Regular
      ⟨orderNerveRealizationMap f hf.mono,
        (orderNerveRealizationMap f hf.mono).hom.continuous⟩ := by
  intro x y hxy
  obtain ⟨v, hxv⟩ := orderNerveRealizationOpenStar_cover P x
  obtain ⟨w, hw, hyw⟩ :=
    (orderNerveRealizationMap_mem_openStar_iff f hf.mono y _).mp (hxy ▸ ((orderNerveRealizationMap_mem_openStar_iff f hf.mono x _).mpr ⟨v, rfl, hxv⟩))
  obtain ⟨e, he, hev⟩ := hdeck v w hw.symm
  exact ⟨orderNerveRealizationOrderIso e, hf.realization_deck_commutes e he, hf.realizationMap_injOn_openStar w (by
    rw [← hev]
    change 0 < orderNerveRealizationCoordinates P
      (orderNerveRealizationMap e e.monotone x) _
    rwa [orderNerveRealizationCoordinates_map_injective e e.monotone e.injective]) hyw
    ((hf.realization_deck_commutes e he x).trans hxy)⟩

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains.Comb.IsPosetCover
open CategoryTheory Simplicial
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A genuine poset covering preserves the simplicial dimension bound upstairs. -/
theorem realization_hasDimensionLE (hf : IsPosetCover f) (d : ℕ)
    [(nerve Q).HasDimensionLE d] : (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  let t := (nerveMap hf.mono.functor).app _ s
  have hdim := (nerve Q).dim_le_of_nonDegenerate ⟨t, (by
    apply (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono t).mpr
    exact hf.strictMono.comp
      ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs))⟩ d
  omega

end FiniteChains.Comb.IsPosetCover
namespace FiniteChains.Comb
open Topology
/-! Genuine regular topological covers from the constructed path-class order cover. -/

variable {P : Type} [PartialOrder P] (a : P)

/-- The actual endpoint projection on geometric realizations. -/
def uOrderRealizationProjection :
    C(orderNerveRealization (UOrder P a), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap uOrderEnd uOrderEnd_monotone,
    (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone).hom.continuous⟩

theorem uOrderRealizationProjection_isCoveringMap (hc : IsConnected (orderCx P)) :
    IsCoveringMap (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover  hc).realizationMap_isCoveringMap

theorem uOrderRealizationProjection_surjective (hc : IsConnected (orderCx P)) :
    Function.Surjective (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover  hc).realizationMap_surjective

end FiniteChains.Comb
