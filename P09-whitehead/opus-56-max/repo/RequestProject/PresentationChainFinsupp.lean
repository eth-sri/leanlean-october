module

public import RequestProject.TopologicalSingular.BasedTriangleHurewicz
public import RequestProject.DiskFamilyHomotopyBaseChange

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
section
end
namespace FiniteChains.TopologicalSingular
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

def stationaryPointedTriangle x (tau : Simplex X 2) :
    PointedSingularTriangle X x :=
  ⟨stationaryTriangle x tau, stationaryTriangle_face x tau⟩

def stationaryPi2Chain x :
    Chain X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  Finsupp.linearCombination ℤ fun tau => (stationaryPointedTriangle x tau).pi2

theorem stationaryPi2Chain_single_of_based x (a : PointedSingularTriangle X x) r :
    stationaryPi2Chain x (Finsupp.single a.map r) = r • a.pi2 := by
  rw [stationaryPi2Chain, Finsupp.linearCombination_single]
  apply congrArg _
  apply PointedSingularTriangle.pi2_congr
  exact stationaryTriangle_eq_of_based x a.map a.based

theorem stationaryPi2Chain_basedTriangleCycle x (a : PointedSingularTriangle X x) :
    stationaryPi2Chain x (basedTriangleCycle a.map x) = a.pi2 := by
  rw [basedTriangleCycle, map_sub, stationaryPi2Chain_single_of_based x a 1]
  have hc := stationaryPi2Chain_single_of_based x (PointedSingularTriangle.constant x) 1
  aesop

theorem stationaryPi2Chain_boundary_single x (tau : Simplex X 3) :
    stationaryPi2Chain x (boundary 2 (Finsupp.single tau 1)) = 0 := by
  obtain ⟨T, hT⟩ := stationaryTetrahedron_exists x tau
  convert tetrahedron_pi2_alternating_sum_eq_zero T (by
    intro i j
    rw [hT, stationaryTriangle_face]) using 1
  rw [boundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp  [stationaryPi2Chain]
  simp_all [stationaryPointedTriangle, PointedSingularTriangle.pi2]

open scoped Topology
def normalizedTriangleChain (x : X) : Chain X 2 →ₗ[ℤ] Chain X 2 :=
  simplexFamilyMap 2 (stationaryTriangle x)

theorem normalizedTriangleChain_single x (tau : Simplex X 2) r :
    normalizedTriangleChain x (Finsupp.single tau r) = Finsupp.single (stationaryTriangle x tau) r :=
  simplexFamilyMap_single 2 _ tau r

def normalizedCycleMap (x : X) : Chain X 2 →ₗ[ℤ] LinearMap.ker (boundary (X := X) 1) :=
  Finsupp.linearCombination ℤ fun tau =>
    ⟨basedTriangleCycle _ x,
      basedTriangleCycle_boundary _ (stationaryTriangle_face x tau)⟩

theorem normalizedCycleMap_single x (tau : Simplex X 2) r :
    (normalizedCycleMap x (Finsupp.single tau r)).val =
      r • basedTriangleCycle (stationaryTriangle x tau) x := by
  simp [normalizedCycleMap]

def constantTriangleFromEdge (x : X) : Chain X 1 →ₗ[ℤ] Chain X 2 :=
  Finsupp.linearCombination ℤ fun _ => Finsupp.single (ContinuousMap.const _ x) 1

omit [SimplyConnectedSpace X] in
theorem constantTriangleFromEdge_single x (tau : Simplex X 1) r :
    constantTriangleFromEdge x (Finsupp.single tau r) = Finsupp.single (ContinuousMap.const _ x) r := by
  simp [constantTriangleFromEdge]

theorem boundary_normalizedTriangle_single x (tau : Simplex X 2) r :
    boundary 1 (Finsupp.single (stationaryTriangle x tau) r) =
      Finsupp.single (ContinuousMap.const _ x) r := by
  rw [boundary_two_single, stationaryTriangle_face, stationaryTriangle_face, stationaryTriangle_face]
  abel

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X : Type} [TopologicalSpace X]

def pi2CycleClassAddHom x :
    Additive (HomotopyGroup (Fin 2) X x) →+ (complex X).homology 2 := {
    toFun := fun a => pi2CycleClass x a.toMul
    map_zero' := pi2CycleClass_one x
    map_add' := fun a b => pi2CycleClass_mul x a.toMul b.toMul }

def pi2CycleClassLinear x :
    Additive (HomotopyGroup (Fin 2) X x) →ₗ[ℤ] (complex X).homology 2 where
  toFun := pi2CycleClassAddHom x
  map_add' := (pi2CycleClassAddHom x).map_add
  map_smul' r a := by
    exact (map_zsmul _ r a).trans
      (int_smul_eq_zsmul inferInstance r _).symm

variable [SimplyConnectedSpace X]

/-- A finite integral chain is sent to the sum of actual based squares
representing its normalized triangles. -/
def normalizedPi2Chain x :
    Chain X 2 →ₗ[ℤ] Additive (HomotopyGroup (Fin 2) X x) :=
  Finsupp.linearCombination ℤ fun tau => Additive.ofMul
    (Quotient.mk _ (basedTriangleSquare _ (stationaryTriangle_face x tau)))

theorem pi2CycleClass_surjective (x : X) : Function.Surjective (pi2CycleClass x) := by
  intro q
  obtain ⟨c, hc, hq⟩ := singularCycleClass_representative 1 q
  exact ⟨(normalizedPi2Chain x c).toMul, (by
    have he := DFunLike.congr_fun (by
      apply Finsupp.lhom_ext
      intro tau r
      simp only [LinearMap.comp_apply, normalizedPi2Chain, normalizedCycleMap,
        Finsupp.linearCombination_single]
      rw [(pi2CycleClassLinear x).map_smul, (singularCycleClassLinear 1).map_smul]
      apply congrArg (fun b : (complex X).homology 2 =>
        (inferInstance : Module ℤ ((complex X).homology 2)).smul r b)
      change pi2CycleClass x
        (Quotient.mk _ (basedTriangleSquare (stationaryTriangle x tau) (stationaryTriangle_face x tau))) =
          singularCycleClass 1 (basedTriangleCycle (stationaryTriangle x tau) x)
            (basedTriangleCycle_boundary _ (stationaryTriangle_face x tau))
      simp only [pi2CycleClass_mk, squareCycle_basedTriangleSquare] : (pi2CycleClassLinear x).comp (normalizedPi2Chain x) =
        (singularCycleClassLinear 1).comp (normalizedCycleMap x)) c
    change pi2CycleClass x (normalizedPi2Chain x c).toMul =
      singularCycleClass 1 (normalizedCycleMap x c).val (normalizedCycleMap x c).property at he
    exact he.trans (by
      apply (singularCycleClass_eq_iff 1 _ _ _ _).mpr
      rw [(by
        have he : (LinearMap.ker (boundary (X := X) 1)).subtype.comp (normalizedCycleMap x) =
            normalizedTriangleChain x - (constantTriangleFromEdge x).comp
              ((boundary 1).comp (normalizedTriangleChain x)) := by
          apply Finsupp.lhom_ext
          intro tau r
          change (normalizedCycleMap x (Finsupp.single tau r)).val =
            normalizedTriangleChain x (Finsupp.single tau r) -
              constantTriangleFromEdge x (boundary 1 (normalizedTriangleChain x (Finsupp.single tau r)))
          rw [normalizedCycleMap_single, normalizedTriangleChain_single, boundary_normalizedTriangle_single,
            constantTriangleFromEdge_single]
          simp [basedTriangleCycle, smul_sub, Finsupp.smul_single]
        have hp := DFunLike.congr_fun he c
        change (normalizedCycleMap x c).val = normalizedTriangleChain x c -
          constantTriangleFromEdge x (boundary 1 (normalizedTriangleChain x c)) at hp
        rwa [(show boundary 1 (normalizedTriangleChain x c) = 0 from coherentPrism_preserves_cycles 1 (fun _ => ContinuousMap.const (Domain 1) x)
            (stationaryTriangle x) (stationaryEdgeHomotopy x) (stationaryTriangleHomotopy x)
            (stationaryTriangleHomotopy_face x) c hc), map_zero, sub_zero] at hp : (normalizedCycleMap x c).val = normalizedTriangleChain x c)]
      exact coherentPrism_cycle_difference_bounds 1 (fun _ => ContinuousMap.const (Domain 1) x)
          (stationaryTriangle x) (stationaryEdgeHomotopy x) (stationaryTriangleHomotopy x)
          (stationaryTriangleHomotopy_face x) c hc) : pi2CycleClass x (normalizedPi2Chain x c).toMul = singularCycleClass 1 c hc).trans hq⟩

/-- Surjectivity of the genuine degree-two Hurewicz homomorphism, with the
actual Mathlib integral singular homology as codomain. -/
theorem singularHurewicz2_surjective (x : X) : Function.Surjective (singularHurewicz2 x) := by
  intro q
  obtain ⟨h, hh⟩ := (ModuleCat.epi_iff_surjective (homologyMathlibIso _ 2).hom).mp
    inferInstance q
  obtain ⟨a, ha⟩ := pi2CycleClass_surjective x h <;> aesop

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- A vanishing genuine Hurewicz class forces the actual based homotopy class
to be trivial. Every square is first represented by a pointed triangle; the
stationary normalization detects its class and kills its singular filling. -/
theorem singularHurewicz2_eq_zero_iff (x : X) (q : HomotopyGroup (Fin 2) X x) :
    singularHurewicz2 x q = 0 ↔ q = 1 := by
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := pointed_triangle_pi2_surjective (Additive.ofMul q)
    have hrep : Quotient.mk _ _ = q := congrArg Additive.toMul ha
    rw [← hrep] at hq
    obtain ⟨b, hb⟩ := (singularHurewicz2_mk_eq_zero_iff
      _).mp hq
    have hzero := (show stationaryPi2Chain x (boundary 2 b) = 0 from DFunLike.congr_fun (by
        apply Finsupp.lhom_ext
        intro tau r
        change stationaryPi2Chain x _ = 0
        rw [(by simp : Finsupp.single tau r = r • Finsupp.single tau 1), map_smul, map_smul, stationaryPi2Chain_boundary_single, smul_zero] : (stationaryPi2Chain x).comp (boundary 2) = 0) b)
    rw [hb, squareCycle_basedTriangleSquare, stationaryPi2Chain_basedTriangleCycle] at hzero
    aesop
  · rintro rfl
    exact singularHurewicz2_one x

open CategoryTheory AlgebraicTopology
end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem killsPi2_iff_singularH2_map_eq_zero [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (x : X) (f : C(X, Y)) :
    Whitehead.KillsPi2 f ↔
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)) = 0 :=
  ⟨fun hf => by
    apply ModuleCat.hom_ext
    ext q
    obtain ⟨a, rfl⟩ := singularHurewicz2_surjective x q
    exact singularHurewicz2_pushdown_zero_of_killsPi2 f hf x a, fun hf => by
    apply (Whitehead.killsPi2_iff f).mpr
    intro x q
    apply (singularHurewicz2_eq_zero_iff _ _).mp
    rw [← singularHurewicz2_natural f x q, hf]
    rfl⟩

end FiniteChains.TopologicalSingular
namespace FiniteChains
/-! Cycle lifting in the universal cover, without finiteness assumptions on cells. -/

variable {α J : Type*} [DecidableEq α] (ρ : J → FreeGroup α)

theorem fs_coverSecondBoundary_apply u i :
    coverSecondBoundary _ ρ u i =
      ∑ j ∈ u.support, u j * foxMatrixPres ρ i j := by
  classical
  rw [coverSecondBoundary, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  rfl

/-- A finitely supported chain whose boundary is divisible by `m` differs from a cycle
by `m` times a finitely supported chain. -/
theorem fs_exists_cycle_of_boundary_nsmul (m : ℕ)
    u
    (hu : ∀ i, ∃ w, coverSecondBoundary _ ρ u i = m • w) :
    ∃ u' : J →₀ CoverRing (relSub ρ),
      coverSecondBoundary _ ρ u' = 0 ∧
      ∃ z : J →₀ CoverRing (relSub ρ), u = u' + m • z := by
  classical
  let d := coverSecondBoundary (relSub ρ) ρ
  have hρ  := rel_mem_relSub' ρ
  by_cases hm : m = 0
  · aesop
  choose w hw using hu
  let wf  := Finsupp.ofSupportFinite w (by
    apply (d u).support.finite_toSet.subset
    intro i hi
    by_contra hn
    exact hi ((nsmul_eq_zero_iff_of_ne m hm _).mp ((hw i).symm.trans (by simpa using hn))))
  obtain ⟨z, hz⟩ := exists_coverSecondBoundary_preimage
    _ ρ hρ le_sup_left wf (by
    have hz := coverFirstBoundary_coverSecondBoundary _ ρ hρ u
    rw [(by
    aesop : d u = m • wf), map_nsmul] at hz
    exact (nsmul_eq_zero_iff_of_ne m hm _).mp hz)
  refine ⟨u - m • z, ?_, z, by abel⟩
  aesop

end FiniteChains
namespace FiniteChains.Comb
open MonoidAlgebra
variable {α J : Type u} {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
variable {Q K : Type u} [Group Q]

theorem fs_mapDomain_prodMap_id_apply (Φ : FreeGroup α ⧸ Nsub →* Q)
    (u : _ × J →₀ ℤ) q j :
    Finsupp.mapDomain (Prod.map ⇑Φ id) u (q, j)
      = (MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j)).coeff q := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, h₁, h₂]
      simp [map_add]
  | single p n =>
      obtain ⟨q₀, j₀⟩ := p
      rw [Finsupp.mapDomain_single, fsCoords_single]
      show (Finsupp.single (Φ q₀, j₀) n : Q × J →₀ ℤ) (q, j)
        = (MonoidAlgebra.mapDomain Φ ((Finsupp.single j₀ (MonoidAlgebra.single q₀ n) : J →₀ CoverRing Nsub) j)).coeff q
      by_cases hj : j = j₀
      · subst hj
        rw [Finsupp.single_eq_same, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases hq : Φ q₀ = q
        · simp [hq]
        · simp [hq, Prod.ext_iff]
      · have hne : ((Φ q₀, j₀) : Q × J) ≠ (q, j) := fun hEq => hj (congrArg Prod.snd hEq).symm
        rw [Finsupp.single_eq_of_ne hj, Finsupp.single_apply, if_neg hne]
        simp

/-- **Pushing a two-chain of the cover to the next stage is zero iff its Fox coordinates
die.**  Here `Φ` is the map of deck groups and `g` the (injective) inclusion of the sets of
two-cells. -/
theorem fs_mapDomain_prodMap_eq_zero_iff (Φ : FreeGroup α ⧸ Nsub →* Q) (g : J → K)
    (hg : Function.Injective g) (u : _ × J →₀ ℤ) :
    Finsupp.mapDomain (Prod.map ⇑Φ g) u = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j) = 0 := by
  classical
  rw [(by
    rfl : Prod.map _ g = Prod.map id g ∘ Prod.map _ id), Finsupp.mapDomain_comp]
  constructor
  · intro h j
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [← fs_mapDomain_prodMap_id_apply Φ u q j, (by
      refine Finsupp.mapDomain_injective (Function.Injective.prodMap Function.injective_id hg) ?_
      simp_all : Finsupp.mapDomain _ u = 0)]
    simp
  · intro h
    have h0 : Finsupp.mapDomain (Prod.map ⇑Φ id) u = 0 := by
      refine Finsupp.ext fun p => ?_
      obtain ⟨q, j⟩ := p <;> simp_all [fs_mapDomain_prodMap_id_apply]
    simp_all

variable [DecidableEq α]

/-- The actual cellular two-cycle condition, for arbitrary cell sets. -/
theorem fs_univCover_zero_pi2_iff (ρ : J → FreeGroup α)
    (Φ : PresGroup ρ →* Q) (g : J → K) (hg : Function.Injective g) :
    (∀ u : PresGroup ρ × J →₀ ℤ, bdry2 (univCover ρ) u = 0 →
        Finsupp.mapDomain (Prod.map ⇑Φ g) u = 0) ↔
    ∀ v : J →₀ CoverRing (relSub ρ),
        (∀ i, ∑ j ∈ v.support, v j * foxMatrixPres ρ i j = 0) →
        Finsupp.mapDomain g
          (v.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _)) = 0 := by
  classical
  have hcycle : ∀ u : PresGroup ρ × J →₀ ℤ,
      bdry2 (univCover ρ) u = 0 ↔
      coverSecondBoundary _ ρ (fsCoords _ J u) = 0 := by
    intro u
    rw [fs_coverComplex_bdry2]
    exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
  constructor
  · intro H v hv
    let u := (fsCoords _ J).symm v
    have he : fsCoords _ J u = v := LinearEquiv.apply_symm_apply _ v
    have hz := H u (by
      rw [hcycle, he]
      apply Finsupp.ext
      intro i
      simpa  [fs_coverSecondBoundary_apply] using hv i)
    rw [fs_mapDomain_prodMap_eq_zero_iff Φ g hg] at hz
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg]
    simp_all
  · intro H u hu
    have hz := H _ fun i => by
      simpa  [fs_coverSecondBoundary_apply] using congrArg (fun c => c i) ((hcycle u).mp hu)
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg] at hz
    simp_all [fs_mapDomain_prodMap_eq_zero_iff]

end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-! Chains of presentation complexes with arbitrary generator and relator sets.
The two-cycle condition is imposed on actual cellular universal-cover chains. -/

variable {α J : Type u}

/-- A chain `K = X₀ ⊂ X₁ ⊂ ⋯` of presentation complexes over the presentation `⟨α | ρ⟩`, with
arbitrary cell sets. -/
structure PresChainData (ρ : J → FreeGroup α) where
  /-- The generators of the stage `X_r`. -/
  gen : ℕ → Type u
  /-- The two-cells of the stage `X_r`. -/
  cell : ℕ → Type u
  decGen : ∀ r, DecidableEq (gen r)
  /-- The attaching word of a two-cell of `X_r`. -/
  rel : ∀ r, cell r → FreeGroup _
  /-- The generators of `X_r` are generators of `X_{r+1}`. -/
  genIncl : ∀ r, gen r → gen _
  genIncl_injective : ∀ r, Function.Injective (genIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellIncl : ∀ r, cell r → cell _
  cellIncl_injective : ∀ r, Function.Injective (cellIncl r)
  /-- An old two-cell is attached along the same word. -/
  rel_incl : ∀ r c, rel (r + 1) (cellIncl r c) = FreeGroup.map (genIncl r) (rel r c)
  /-- The generators of `K` are generators of `X₀`. -/
  baseGen : α → gen 0
  baseGen_injective : Function.Injective baseGen
  /-- The two-cells of `K` are two-cells of `X₀`. -/
  baseCell : J → cell 0
  baseCell_injective : Function.Injective baseCell
  /-- The two-cells of `K` are attached along the relators of the presentation. -/
  rel_base : ∀ j, rel 0 (baseCell j) = FreeGroup.map baseGen (ρ j)

/-- A chain of presentation complexes whose first `n` inclusions are zero on `π₂`, the property
used in Section 2. -/
structure PresChainFS (ρ : J → FreeGroup α) n extends PresChainData ρ where
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`.**  In the combinatorial model
  `π₂(X_r)` is the module of cellular two-cycles of the universal cover `X̃_r`, and the
  inclusion lifts to the universal covers as the map of two-cells `(q, c) ↦ (Ψ q, c)`,
  where `Ψ : π₁(X_r) → π₁(X_{r+1})` is the induced map of fundamental groups.  The
  condition is that every cellular two-cycle of `X̃_r` is carried to zero. -/
  zero_pi2 : ∀ r, r < n →
      ∀ u : _ × cell r →₀ ℤ,
        Comb.bdry2 (@Comb.univCover _ _ _ _) u = 0 →
        Finsupp.mapDomain (Prod.map
          ⇑(QuotientGroup.map (relSub (rel r)) (relSub (rel _))
            (FreeGroup.map (genIncl r)) (by
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨c, rfl⟩
              refine Subgroup.mem_comap.2 ?_
              have  :=
                (rel_incl r c).symm
              rw [this]
              apply Subgroup.subset_normalClosure <;> simp))
          (cellIncl r)) u = 0

namespace PresChainFS

variable {ρ : J → FreeGroup α} {n : ℕ} (h : PresChainFS ρ n)

/-- The inclusion of the generators of `K` into those of `X_r`. -/
def gmap (h : PresChainFS ρ n) : ∀ r, α → h.gen r
  | 0 => h.baseGen
  | r + 1 => fun i => h.genIncl r (gmap h r i)

@[simp] theorem gmap_zero : h.gmap 0 = h.baseGen := by simp [gmap]

@[simp] theorem gmap_succ r i : h.gmap _ i = h.genIncl r (h.gmap r i) := by
  rfl

/-- The inclusion of the two-cells of `K` into those of `X_r`. -/
def cmap (h : PresChainFS ρ n) : ∀ r, J → h.cell r
  | 0 => h.baseCell
  | r + 1 => fun j => h.cellIncl r (cmap h r j)

@[simp] theorem cmap_zero : h.cmap 0 = h.baseCell := by simp [cmap]

@[simp] theorem cmap_succ r j : h.cmap _ j = h.cellIncl r (h.cmap r j) := by
  rfl

theorem gmap_injective (h : PresChainFS ρ n) : ∀ r, Function.Injective (h.gmap r)
  | 0 => by exact h.baseGen_injective
  | r + 1 => by
      intro i i' hii
      exact gmap_injective h r (h.genIncl_injective r hii)

theorem cmap_injective (h : PresChainFS ρ n) : ∀ r, Function.Injective (h.cmap r)
  | 0 => by exact h.baseCell_injective
  | r + 1 => by
      intro j j' hjj
      exact cmap_injective h r (h.cellIncl_injective r hjj)

/-- The two-cells of `K` are attached, in `X_r`, along the relators of the presentation. -/
theorem rel_cmap (h : PresChainFS ρ n) : ∀ r j,
    h.rel r (h.cmap r j) = FreeGroup.map (h.gmap r) (ρ j)
  | 0, j => h.rel_base j
  | r + 1, j => by
      rw [cmap_succ, h.rel_incl r _, rel_cmap h r j, FreeGroup.map.comp, (funext (gmap_succ h r) : _ = h.genIncl r ∘ h.gmap r)]

/-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
def psi (r : ℕ) : PresGroup (h.rel r) →* PresGroup (h.rel (r + 1)) :=
  QuotientGroup.map _ _ (FreeGroup.map (h.genIncl r)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [(h.rel_incl r c).symm]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

/-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
def phi (r : ℕ) : PresGroup ρ →* PresGroup (h.rel r) :=
  QuotientGroup.map _ _ (FreeGroup.map (h.gmap r)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [← h.rel_cmap r j]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

@[simp] theorem phi_mk r w :
    h.phi r (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map (h.gmap r) w) := rfl

@[simp] theorem psi_mk r w :
    h.psi r (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map (h.genIncl r) w) := rfl

/-- The Fox boundary matrix of the stage `X_r`. -/
def bdry r (a : h.gen r) (c : h.cell r) :
    MonoidAlgebra ℤ (PresGroup (h.rel r)) :=
  quotRingHom ℤ _ (@fox _ (h.decGen r) a (h.rel r c))

/-- Reading a group-ring element of `ℤ[F]` in `ℤ[π₁(X_r)]` through the inclusion of
generating sets agrees with pushing it to `ℤ[π₁(K)]` and then along `π₁(K) → π₁(X_r)`. -/
theorem quot_freeRingMap r x :
    letI := h.decGen r
    quotRingHom ℤ _ (freeRingMap (h.gmap r) x)
      = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (quotRingHom ℤ _ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [map_add, hx, hy]
  | single w m =>
      show quotRingHom ℤ _
          (MonoidAlgebra.mapDomain _ _) = _
      simp

variable [DecidableEq α]

/-- **The cell-level data of the chain.**  Everything except the two topological
properties is computed from the presentations. -/
def toChainInput :
    ChainInput (foxMatrixPres ρ) n (fun r => PresGroup (h.rel r)) h.gen h.cell where
  phi := h.phi
  psi := h.psi
  phi_succ := fun r => by
    aesop
  genIncl := h.gmap
  cellIncl := h.cmap
  cellIncl_injective := h.cmap_injective
  cellStep := h.cellIncl
  cellStep_injective := h.cellIncl_injective
  bdry := h.bdry
  bdry_old := by
    intro r i j
    letI := h.decGen r
    show quotRingHom ℤ _ _ = _
    rw [h.rel_cmap r j, fox_map _ (h.gmap_injective r) i _, h.quot_freeRingMap r]
    rfl
  bdry_new := by
    intro r a ha j
    letI := h.decGen r
    show quotRingHom ℤ _ _ = 0
    rw [h.rel_cmap r j, fox_map_of_not_mem_range _ ha _, map_zero]
  zero_pi2 := fun r hr u hu => by
    letI := h.decGen r
    exact (Comb.fs_univCover_zero_pi2_iff _ _ _
      (h.cellIncl_injective r)).1 (h.zero_pi2 r hr) u hu

/-- **Cycles lift modulo `m`**: for a chain of presentation complexes this is not a
hypothesis but a theorem, because `H₁` of the universal cover of a stage vanishes. -/
theorem cycleLiftsMod_toChainInput m : CycleLiftsMod h.toChainInput m := by
  intro r _ u hu
  letI := h.decGen r
  obtain ⟨v, hv, z, hz⟩ := fs_exists_cycle_of_boundary_nsmul (h.rel r) m u
    fun i => by simpa  [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres] using hu i
  refine ⟨v, ?_, z, hz⟩
  intro i
  simpa  [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres] using congrArg (fun c => c i) hv

end PresChainFS

/-- **The cell-level chain hypothesis follows from chains of nested presentation
complexes.** -/
theorem hasCellChainsLift_of_presChainsFS [DecidableEq α]
    (ρ : J → FreeGroup α)
    (hchains : ∀ n : ℕ, Nonempty (PresChainFS ρ n)) :
    HasCellChainsLift (foxMatrixPres ρ) := by
  intro n
  obtain ⟨h⟩ := hchains n
  exact ⟨_, fun _ => inferInstance, h.gen, h.cell, h.toChainInput,
    h.cycleLiftsMod_toChainInput⟩

end FiniteChains
