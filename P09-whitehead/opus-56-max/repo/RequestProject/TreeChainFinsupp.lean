module

public import RequestProject.OrderCocycleExtension
public import RequestProject.GenerationStepFinsupp
public import RequestProject.PresChainTopologicalFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb.SpanningTree
/-! Triviality on pi1 reflects across a compatible spanning-tree
collapse, at every original vertex. Pending final Lean verification. -/

variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
  [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)]
  {h : Hom X Y} (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)
  (hE : Function.Injective h.onE)

theorem pi1Trivial_of_pi1Trivial_presInclHom
    (hz : Pi1Trivial (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : Pi1Trivial h := fun a p hp => htpy_of_congr_append (TY.treePath_isPath _)
    (isPath_revPath (TY.treePath_isPath _))
    (isPath_mapPath h hp) rfl ((Quotient.exact (by
    apply (pi1EquivPres TY).injective
    exact (uvQ_conjPath (isPath_mapPath h hp)).trans (by
    change QuotientGroup.mk _ = 1
    rw [pathWord_mapPath hiff]
    exact ((pi1Trivial_presInclHom_iff (ρ := treeRel TX) 
    _ _ h.onF _).mp hz) (QuotientGroup.mk _)) : loopOf TY (isPath_mapPath h hp) = 1)).trans (by
    simpa  [conjPath] using htpy_append_revPath (TY.treePath_isPath _) : Htpy Y TY.root TY.root
      _ []).symm)

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.RelatorReindex
open BlockFamily
open scoped Classical
section
/-! Relator reindexing for arbitrary presentations and finitely supported
chains. No finiteness of the generators or relators is imposed.
Pending Lean verification. -/

variable {A J K : Type u} [DecidableEq A]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup A) (e : J ≃ K)
  (hrel : ∀ j, τ (e j) = ρ j)

def cellsFS (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    K →₀ MonoidAlgebra ℤ (PresGroup τ) :=
  Finsupp.mapDomain e (v.mapRange (coefficientMap ρ τ e hrel) (map_zero _))

omit [DecidableEq A] in
@[simp] theorem cellsFS_apply_image
    (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (j : J) :
    cellsFS ρ τ e hrel v (e j) = coefficientMap ρ τ e hrel (v j) := by
  simp [cellsFS]

omit [DecidableEq A] in
theorem cellsFS_apply (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (k : K) :
    cellsFS ρ τ e hrel v k = coefficientMap ρ τ e hrel (v (e.symm k)) := by
  simpa only [Equiv.apply_symm_apply] using cellsFS_apply_image ρ τ e hrel v (e.symm k)

omit [DecidableEq A] in
@[simp] theorem cellsFS_single (j : J) (a : MonoidAlgebra ℤ (PresGroup ρ)) :
    cellsFS ρ τ e hrel (Finsupp.single j a) =
      Finsupp.single (e j) (coefficientMap ρ τ e hrel a) := by
  simp [cellsFS]

omit [DecidableEq A] in
theorem cellsFS_add (v w : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    cellsFS ρ τ e hrel (v + w) = cellsFS ρ τ e hrel v + cellsFS ρ τ e hrel w := by
  ext k : 1
  simp  [cellsFS_apply]

theorem cellsFS_boundary_apply (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (a : A) :
    coverSecondBoundary (relSub τ) τ (cellsFS ρ τ e hrel v) a =
      coefficientMap ρ τ e hrel (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [cellsFS]
  | add v w hv hw =>
      simp  [cellsFS_add, hv, hw]
  | single j c =>
      simp  [-coverSecondBoundary_single, fsCoverSecondBoundary_apply, coefficientMap_matrix]

theorem cellsFS_cycle (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ))
    (hv : FSIsFoxCycle ρ v) : FSIsFoxCycle τ (cellsFS ρ τ e hrel v) := by
  change _ = 0 at hv
  ext a
  simp  [cellsFS_boundary_apply, hv]

omit [DecidableEq A] in
theorem cellsFS_aug (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) (k : K) :
    augPres τ (cellsFS ρ τ e hrel v k) = augPres ρ (v (e.symm k)) := by
  rw [cellsFS_apply]
  exact augQ_mapDomain _ _

include hrel in
theorem fsIsCockcroft_of (hτ : FSIsCockcroft τ) : FSIsCockcroft ρ := by
  intro v hv j
  have h := hτ _ (cellsFS_cycle ρ τ e hrel v hv) (e j)
  grind [cellsFS_aug]

end
end FiniteChains.RelatorReindex
section
end
namespace FiniteChains.Comb
/-! Necessity for arbitrary connected cellular two-complexes and arbitrary cellular chains. -/

structure TopChainFS (K : Complex2.{u}) (n : ℕ) where
  /-- The stages of the chain. -/
  X : ℕ → Complex2.{u}
  /-- The inclusion of `X r` in `X (r + 1)`. -/
  inc : ∀ r, Hom (X r) (X (r + 1))
  incV : ∀ r, Function.Injective (inc r).onV
  incE : ∀ r, Function.Injective (inc r).onE
  incF : ∀ r, Function.Injective (inc r).onF
  /-- Every stage is connected. -/
  conn : ∀ r, IsConnected (X r)
  /-- The inclusion of `K` in the first stage. -/
  base : Hom K (X 0)
  baseV : Function.Injective base.onV
  baseE : Function.Injective base.onE
  baseF : Function.Injective base.onF
  /-- **The inclusion `X r ⊂ X (r + 1)` is zero on `π₂`.** -/
  zero_pi2 : ∀ r, r < n → ZeroPi2 (inc r)

namespace TopChainFS

variable {K : Complex2.{u}} {n : ℕ} (c : TopChainFS K n) (T₀ : SpanningTree K)

end TopChainFS

/-! Acyclicity is preserved and reflected by bijections on actual
cell labels. Pending final Lean verification. -/

variable {X Y : Complex2.{u}} (f : Hom X Y)

theorem augC_chain0 (z : X.V →₀ ℤ) : augC Y (chain0 f z) = augC X z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => grind
  | single v n => simp [chain0]

theorem isAcyclic_iff_of_cell_bijections
    (hV : Function.Bijective f.onV) (hE : Function.Bijective f.onE)
    (hF : Function.Bijective f.onF) : IsAcyclic X ↔ IsAcyclic Y := by
  classical
  have iV : Function.Injective (chain0 f) := Finsupp.mapDomain_injective hV.1
  have iE : Function.Injective (chain1 f) := Finsupp.mapDomain_injective hE.1
  have iF : Function.Injective (chain2 f) := Finsupp.mapDomain_injective hF.1
  have sV : Function.Surjective (chain0 f) := Finsupp.mapDomain_surjective  hV.2
  have sE : Function.Surjective (chain1 f) := Finsupp.mapDomain_surjective  hE.2
  have sF : Function.Surjective (chain2 f) := Finsupp.mapDomain_surjective  hF.2
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨a', rfl⟩ := sF a
      obtain ⟨b', rfl⟩ := sF b
      rw [bdry2_chain2, bdry2_chain2] at hab
      exact congrArg _ (h.h2 (iE hab))
    · intro a ha
      obtain ⟨a', rfl⟩ := sE a
      obtain ⟨b, hb⟩ := h.h1 a' (by
        apply iV
        rw [map_zero, ← bdry1_chain1, ha])
      exact ⟨chain2 f b, by rw [bdry2_chain2, hb]⟩
    · intro a ha
      obtain ⟨a', rfl⟩ := sV a
      rw [augC_chain0] at ha
      obtain ⟨b, hb⟩ := h.h0 a' ha
      exact ⟨chain1 f b, by rw [bdry1_chain1, hb]⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply iF
      apply h.h2
      rw [bdry2_chain2, bdry2_chain2, hab]
    · intro a ha
      obtain ⟨b, hb⟩ := h.h1 _ (by
        rw [bdry1_chain1, ha, map_zero] : bdry1 Y (chain1 f a) = 0)
      obtain ⟨b', rfl⟩ := sF b
      exact ⟨b', iE (by rwa [← bdry2_chain2])⟩
    · intro a ha
      obtain ⟨b, hb⟩ := h.h0 _ (by grind [augC_chain0] : augC Y (chain0 f a) = 0)
      obtain ⟨b', rfl⟩ := sE b
      exact ⟨b', iV (by rwa [← bdry1_chain1])⟩

end FiniteChains.Comb
