module

public import RequestProject.Bundle01
public import RequestProject.Bundle08
public import RequestProject.Bundle09
public import RequestProject.Bundle04
public import RequestProject.Bundle03
public import RequestProject.Bundle11
public import RequestProject.Bundle00
public import RequestProject.Bundle13

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains
section
variable {α J : Type u}
structure PresChainFS (ρ : J → FreeGroup α) (n : ℕ) where
  /-- The generators of the stage `X_r`. -/
  gen : ℕ → Type u
  /-- The two-cells of the stage `X_r`. -/
  cell : ℕ → Type u
  decGen : ∀ r, DecidableEq (gen r)
  /-- The attaching word of a two-cell of `X_r`. -/
  rel : ∀ r, cell r → FreeGroup (gen r)
  /-- The generators of `X_r` are generators of `X_{r+1}`. -/
  genIncl : ∀ r, gen r → gen (r + 1)
  genIncl_injective : ∀ r, Function.Injective (genIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellIncl : ∀ r, cell r → cell (r + 1)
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
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`.**  In the combinatorial model
  `π₂(X_r)` is the module of cellular two-cycles of the universal cover `X̃_r`, and the
  inclusion lifts to the universal covers as the map of two-cells `(q, c) ↦ (Ψ q, c)`,
  where `Ψ : π₁(X_r) → π₁(X_{r+1})` is the induced map of fundamental groups.  The
  condition is that every cellular two-cycle of `X̃_r` is carried to zero. -/
  zero_pi2 : ∀ r, r < n →
      ∀ u : ((FreeGroup (gen r) ⧸ relSub (rel r)) × cell r) →₀ ℤ,
        Comb.bdry2 (@Comb.univCover _ _ (decGen r) (rel r)) u = 0 →
        Finsupp.mapDomain (Prod.map
          (⇑(QuotientGroup.map (relSub (rel r)) (relSub (rel (r + 1)))
            (FreeGroup.map (genIncl r)) (by
              refine Subgroup.normalClosure_le_normal ?_
              rintro _ ⟨c, rfl⟩
              refine Subgroup.mem_comap.2 ?_
              have : FreeGroup.map (genIncl r) (rel r c) = rel (r + 1) (cellIncl r c) :=
                (rel_incl r c).symm
              rw [this]
              exact Subgroup.subset_normalClosure (Set.mem_range_self _))))
          (cellIncl r)) u = 0

namespace PresChainFS

variable {ρ : J → FreeGroup α} {n : ℕ} (h : PresChainFS ρ n)

/-- The inclusion of the generators of `K` into those of `X_r`. -/
def gmap (h : PresChainFS ρ n) : ∀ r, α → h.gen r
  | 0 => h.baseGen
  | r + 1 => fun i => h.genIncl r (gmap h r i)

@[simp] theorem gmap_zero : h.gmap 0 = h.baseGen := by simp [gmap]

@[simp] theorem gmap_succ r i : h.gmap (r + 1) i = h.genIncl r (h.gmap r i) := by
  simp [gmap]

/-- The inclusion of the two-cells of `K` into those of `X_r`. -/
def cmap (h : PresChainFS ρ n) : ∀ r, J → h.cell r
  | 0 => h.baseCell
  | r + 1 => fun j => h.cellIncl r (cmap h r j)

@[simp] theorem cmap_zero : h.cmap 0 = h.baseCell := by simp [cmap]

@[simp] theorem cmap_succ r j : h.cmap (r + 1) j = h.cellIncl r (h.cmap r j) := by
  simp [cmap]

theorem gmap_injective (h : PresChainFS ρ n) : ∀ r, Function.Injective (h.gmap r)
  | 0 => by simpa using h.baseGen_injective
  | r + 1 => by
      intro i i' hii
      simp at hii
      exact gmap_injective h r (h.genIncl_injective r hii)

theorem cmap_injective (h : PresChainFS ρ n) : ∀ r, Function.Injective (h.cmap r)
  | 0 => by simpa using h.baseCell_injective
  | r + 1 => by
      intro j j' hjj
      simp at hjj
      exact cmap_injective h r (h.cellIncl_injective r hjj)

/-- The two-cells of `K` are attached, in `X_r`, along the relators of the presentation. -/
theorem rel_cmap (h : PresChainFS ρ n) : ∀ (r : ℕ) (j : J),
    h.rel r (h.cmap r j) = FreeGroup.map (h.gmap r) (ρ j)
  | 0, j => h.rel_base j
  | r + 1, j => by
      have hg : h.gmap (r + 1) = h.genIncl r ∘ h.gmap r := funext fun i => gmap_succ h r i
      rw [cmap_succ, h.rel_incl r (h.cmap r j), rel_cmap h r j, FreeGroup.map.comp, hg]

/-- The relators of `X_r` generate its relator subgroup, so an inclusion of generating sets
that carries relators to relators induces a map of the presented groups. -/
theorem relSub_le_comap_step r :
    relSub (h.rel r) ≤ (relSub (h.rel (r + 1))).comap (FreeGroup.map (h.genIncl r)) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨c, rfl⟩
  refine Subgroup.mem_comap.2 ?_
  rw [show FreeGroup.map (h.genIncl r) (h.rel r c) = h.rel (r + 1) (h.cellIncl r c) from
    (h.rel_incl r c).symm]
  exact Subgroup.subset_normalClosure (Set.mem_range_self _)

theorem relSub_le_comap_base r :
    relSub ρ ≤ (relSub (h.rel r)).comap (FreeGroup.map (h.gmap r)) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  refine Subgroup.mem_comap.2 ?_
  rw [← h.rel_cmap r j]
  exact Subgroup.subset_normalClosure (Set.mem_range_self _)

/-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
def psi r : PresGroup (h.rel r) →* PresGroup (h.rel (r + 1)) :=
  QuotientGroup.map _ _ (FreeGroup.map (h.genIncl r)) (h.relSub_le_comap_step r)

/-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
def phi r : PresGroup ρ →* PresGroup (h.rel r) :=
  QuotientGroup.map _ _ (FreeGroup.map (h.gmap r)) (h.relSub_le_comap_base r)

@[simp] theorem phi_mk r w :
    h.phi r (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map (h.gmap r) w) := rfl


theorem psi_comp_phi r : (h.psi r).comp (h.phi r) = h.phi (r + 1) := by aesop

/-- The Fox boundary matrix of the stage `X_r`. -/
def bdry r (a : h.gen r) (c : h.cell r) :
    MonoidAlgebra ℤ (PresGroup (h.rel r)) :=
  quotRingHom ℤ (relSub (h.rel r)) (@fox _ (h.decGen r) a (h.rel r c))

/-- Reading a group-ring element of `ℤ[F]` in `ℤ[π₁(X_r)]` through the inclusion of
generating sets agrees with pushing it to `ℤ[π₁(K)]` and then along `π₁(K) → π₁(X_r)`. -/
theorem quot_freeRingMap (r : ℕ) (x : FreeGroupRing α) :
    letI := h.decGen r
    quotRingHom ℤ (relSub (h.rel r)) (freeRingMap (h.gmap r) x)
      = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (quotRingHom ℤ (relSub ρ) x) := by
  letI := h.decGen r
  induction x using MonoidAlgebra.induction_linear with
  | single w m =>
      show quotRingHom ℤ (relSub (h.rel r))
          (MonoidAlgebra.mapDomain (FreeGroup.map (h.gmap r)) (MonoidAlgebra.single w m)) = _
      rw [MonoidAlgebra.mapDomain_single, quotRingHom_single]
      show _ = MonoidAlgebra.mapDomain (h.phi r) (quotRingHom ℤ (relSub ρ) (MonoidAlgebra.single w m))
      rw [quotRingHom_single, MonoidAlgebra.mapDomain_single, phi_mk]

  | _ => grind
variable [DecidableEq α]

/-- **The cell-level data of the chain.**  Everything except the two topological
properties is computed from the presentations. -/
def toChainInput :
    ChainInput (foxMatrixPres ρ) n (fun r => PresGroup (h.rel r)) h.gen h.cell where
  phi := h.phi
  psi := h.psi
  phi_succ := h.psi_comp_phi
  genIncl := h.gmap
  cellIncl := h.cmap
  cellIncl_injective := h.cmap_injective
  cellStep := h.cellIncl
  cellStep_injective := h.cellIncl_injective
  bdry := h.bdry
  bdry_old := by
    intro r i j
    letI := h.decGen r
    show quotRingHom ℤ (relSub (h.rel r)) (fox (h.gmap r i) (h.rel r (h.cmap r j))) = _
    rw [h.rel_cmap r j, fox_map (h.gmap r) (h.gmap_injective r) i (ρ j), h.quot_freeRingMap r]
    rfl
  bdry_new := by
    intro r a ha j
    letI := h.decGen r
    show quotRingHom ℤ (relSub (h.rel r)) (fox a (h.rel r (h.cmap r j))) = 0
    rw [h.rel_cmap r j, fox_map_of_not_mem_range (h.gmap r) ha (ρ j), map_zero]
  zero_pi2 := fun r hr u hu => by
    letI := h.decGen r
    exact (Comb.fs_univCover_zero_pi2_iff (h.rel r) (h.psi r) (h.cellIncl r)
      (h.cellIncl_injective r)).1 (h.zero_pi2 r hr) u hu

/-- **Cycles lift modulo `m`**: for a chain of presentation complexes this is not a
hypothesis but a theorem, because `H₁` of the universal cover of a stage vanishes. -/
theorem cycleLiftsMod_toChainInput m : CycleLiftsMod h.toChainInput m := by
  intro r _ u hu
  letI := h.decGen r
  obtain ⟨v, hv, z, hz⟩ := fs_exists_cycle_of_boundary_nsmul (h.rel r) m u
    (fun i => by simpa [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres] using hu i)
  refine ⟨v, ?_, z, hz⟩
  intro i
  simpa [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres, Finsupp.zero_apply] using congrArg (fun c => c i) hv

end PresChainFS

/-- **The cell-level chain hypothesis follows from chains of nested presentation
complexes.** -/
theorem hasCellChainsLift_of_presChainsFS [DecidableEq α]
    (ρ : J → FreeGroup α)
    (hchains : ∀ n, Nonempty (PresChainFS ρ n)) :
    HasCellChainsLift (foxMatrixPres ρ) := by
  intro n
  obtain ⟨h⟩ := hchains n
  exact ⟨fun r => PresGroup (h.rel r), fun _ => inferInstance, h.gen, h.cell, h.toChainInput,
    h.cycleLiftsMod_toChainInput⟩
end

section
variable {α J : Type u}
structure PresChainTopFS (ρ : J → FreeGroup α) (n : ℕ) where
  /-- The generators of the stage `X_r`. -/
  gen : ℕ → Type u
  /-- The two-cells of the stage `X_r`. -/
  cell : ℕ → Type u
  decGen : ∀ r, DecidableEq (gen r)
  /-- The attaching word of a two-cell of `X_r`. -/
  rel : ∀ r, cell r → FreeGroup (gen r)
  /-- The generators of `X_r` are generators of `X_{r+1}`. -/
  genIncl : ∀ r, gen r → gen (r + 1)
  genIncl_injective : ∀ r, Function.Injective (genIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellIncl : ∀ r, cell r → cell (r + 1)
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
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`**, in the cellular edge-path model: the
  map of two-chains induced on the universal covers built from homotopy classes of edge paths
  kills every two-cycle. -/
  zero_pi2 : ∀ r, r < n →
      letI := decGen r
      letI := decGen (r + 1)
      Comb.ZeroPi2 (Comb.presInclHom (genIncl r) (genIncl_injective r) (rel r) (rel (r + 1))
        (cellIncl r) (rel_incl r))

namespace PresChainTopFS

variable {ρ : J → FreeGroup α} {n : ℕ} (h : PresChainTopFS ρ n)

/-- **A chain with the cellular hypothesis is a chain in the sense of
`FiniteChains.PresChainFS`**: the two readings of "zero on `π₂`" agree. -/
def toPresChainFS : PresChainFS ρ n where
  gen := h.gen
  cell := h.cell
  decGen := h.decGen
  rel := h.rel
  genIncl := h.genIncl
  genIncl_injective := h.genIncl_injective
  cellIncl := h.cellIncl
  cellIncl_injective := h.cellIncl_injective
  rel_incl := h.rel_incl
  baseGen := h.baseGen
  baseGen_injective := h.baseGen_injective
  baseCell := h.baseCell
  baseCell_injective := h.baseCell_injective
  rel_base := h.rel_base
  zero_pi2 := by
    intro r hr
    letI := h.decGen r
    letI := h.decGen (r + 1)
    exact (Comb.zeroPi2_presInclHom_iff (ρ := h.rel r) (σ := h.rel (r + 1)) (h.genIncl r)
      (h.genIncl_injective r) (h.cellIncl r) (h.rel_incl r)).1 (h.zero_pi2 r hr)

end PresChainTopFS
end

namespace Comb
namespace SpanningTree


variable {K : Complex2.{u}} (T : SpanningTree K)
variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-! ### The letters of a path outside the tree -/

open Classical in
/-- The word in the non-tree edges spelled by an edge path, as a list of letters. -/
def letters : List (K.E × Bool) → List (NonTree T × Bool)
  | [] => []
  | g :: L => if h : T.isTree g.1 then letters L else (⟨g.1, h⟩, g.2) :: letters L

variable {T}


theorem letters_cons_tree {g} (h : T.isTree g.1) L :
    letters T (g :: L) = letters T L := by simp_all [letters]

theorem letters_cons_nontree {g} (h : ¬ T.isTree g.1) L :
    letters T (g :: L) = (⟨g.1, h⟩, g.2) :: letters T L := by simp_all [letters]

/-- The list of non-tree letters spells the word of the path. -/
theorem mk_letters L :
    FreeGroup.mk (letters T L) = pathWord T L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
      by_cases h : T.isTree g.1
      · simp_all [letters_cons_tree, pathWord_cons, germWord_of_isTree]
      · rw [letters_cons_nontree h, pathWord_cons]
        obtain ⟨e, b⟩ := g
        cases b
        · simp_all [germWord, mk_cons_false, FreeGroup.of]
        · rw [mk_cons_true, ih, show germWord T (e, true)
            = FreeGroup.of (⟨e, h⟩ : NonTree T) by simp [germWord, h]]

/-! ### The comparison maps on chains -/

theorem germQ_eq_one_of_isTree {g} (h : T.isTree g.1) : germQ T N g = 1 := by
  show QuotientGroup.mk (germWord T g) = 1
  rw [germWord_of_isTree T h]
  rfl

theorem germQ_true_eq_qof {e} (h : ¬ T.isTree e) :
    germQ T N (e, true) = qof N (⟨e, h⟩ : NonTree T) := by
  show QuotientGroup.mk (germWord T (e, true)) = _
  rw [show germWord T (e, true) = FreeGroup.of (⟨e, h⟩ : NonTree T) by simp [germWord, h]]
  rfl

theorem germQ_false_eq_qof_inv {e} (h : ¬ T.isTree e) :
    germQ T N (e, false) = (qof N (⟨e, h⟩ : NonTree T))⁻¹ := by simp_all [germQ_false_eq_inv, germQ_true_eq_qof]

variable (T)

open Classical in
/-- Deleting the tree edges: the comparison map on one-chains. -/
def piE : ((CovQ T N × K.E) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × NonTree T) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x =>
    if h : T.isTree x.2 then 0 else Finsupp.single (x.1, (⟨x.2, h⟩ : NonTree T)) (1 : ℤ))

/-- Forgetting the vertex of `K`: the comparison map on zero-chains. -/
def piV : ((CovQ T N × K.V) →₀ ℤ) →ₗ[ℤ] ((CovQ T N) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Prod.fst

/-- Putting a vertex of the presentation cover at the root of its tree. -/
def iotaV : ((CovQ T N) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × K.V) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun q => (q, T.root))

variable {T}

omit [N.Normal] in
theorem piE_single_tree {x} (h : T.isTree x.2) n :
    piE T N (Finsupp.single x n) = 0 := by simp_all [piE, Finsupp.linearCombination_single]

omit [N.Normal] in
theorem piE_single_nontree {x} (h : ¬ T.isTree x.2) n :
    piE T N (Finsupp.single x n) = Finsupp.single (x.1, (⟨x.2, h⟩ : NonTree T)) n := by simp_all [piE, Finsupp.linearCombination_single, Finsupp.smul_single]

@[simp] theorem piV_single x n :
    piV T N (Finsupp.single x n) = Finsupp.single x.1 n := by
  rw [piV]
  simp [Finsupp.lmapDomain_apply]

@[simp] theorem iotaV_single q n :
    iotaV T N (Finsupp.single q n) = Finsupp.single (q, T.root) n := by
  rw [iotaV]
  simp [Finsupp.lmapDomain_apply]

/-- **Deleting the tree edges from a lifted path** gives the lift of the word it spells. -/
theorem piE_pathChain_liftK L q :
    piE T N (pathChain (liftK T N L q)) = pathChain (liftPath (letters T L) q) := by
  induction L generalizing q with
  | nil => rfl
  | cons g L ih =>
      obtain ⟨e, b⟩ := g
      by_cases h : T.isTree e
      · have hq : q * germQ T N (e, b) = q := by
          rw [germQ_eq_one_of_isTree (N := N) (g := (e, b)) h, mul_one]
        have hsnd : (liftGerm T N q (e, b)).2 = b := by cases b <;> rfl
        have hfst : (liftGerm T N q (e, b)).1.2 = e := by cases b <;> rfl
        have hz :=
          piE_single_tree (N := N) (x := (liftGerm T N q (e, b)).1) (by rw [hfst]; exact h) 1
        rw [liftK_cons, pathChain_cons, map_add, letters_cons_tree (g := (e, b)) h, hq, ih q,
          hsnd]
        cases b <;> simp [hz]
      · rw [liftK_cons, pathChain_cons, map_add, letters_cons_nontree (g := (e, b)) h]
        cases b
        · have hlift : liftGerm T N q (e, false) =
              ((q * germQ T N (e, false), e), false) := rfl
          rw [hlift]
          simp only [Bool.false_eq_true, if_false, map_neg]
          rw [piE_single_nontree (N := N) (x := (q * germQ T N (e, false), e)) h 1,
            ih (q * germQ T N (e, false)), germQ_false_eq_qof_inv (N := N) h,
            liftPath_cons_false, pathChain_cons]
          simp
        · have hlift : liftGerm T N q (e, true) = ((q, e), true) := rfl
          rw [hlift]
          simp only [if_true]
          rw [piE_single_nontree (N := N) (x := (q, e)) h 1,
            germQ_true_eq_qof (N := N) h, ih (q * qof N ⟨e, h⟩)]
          rw [liftPath_cons_true, pathChain_cons]
          simp

/-! ### The comparison maps are chain maps -/

variable [DecidableEq (NonTree T)]


/-- The chain of a lifted word depends only on the free-group element it spells. -/
theorem pathChain_liftPath_congr {L L'}
    (h : FreeGroup.mk L = FreeGroup.mk L') q :
    pathChain (liftPath (Nsub := N) L q) = pathChain (liftPath (Nsub := N) L' q) := by
  apply (fsCoords N (NonTree T)).injective
  apply Finsupp.ext
  intro i
  rw [fsCoords_pathChain_liftPath_apply, fsCoords_pathChain_liftPath_apply, h]

variable (hN : ∀ f, treeRel T f ∈ N)


/-- **The comparison map is a chain map in degree two**: the two covers have the same
two-cells, and deleting the tree edges from the attaching path of a two-cell of the cover of
`K` gives the attaching path of the corresponding two-cell of the cover of the presentation
complex. -/
theorem piE_bdry2 (u : (CovQ T N × K.F) →₀ ℤ) :
    piE T N (bdry2 (treeCover T N hN) u) = bdry2 (coverComplex N (treeRel T) hN) u := by
  induction u using Finsupp.induction_linear with
  | single x n =>
      obtain ⟨q, f⟩ := x
      rw [bdry2_single, bdry2_single, map_smul]
      show n • piE T N (pathChain (liftK T N (K.att f) q)) = _
      rw [piE_pathChain_liftK]
      congr 1
      refine pathChain_liftPath_congr (N := N) ?_ q
      rw [mk_letters, FreeGroup.mk_toWord]
      rfl

  | _ => simp_all
/-- **The comparison map is a chain map in degree one.** -/
theorem piV_bdry1 (c : (CovQ T N × K.E) →₀ ℤ) :
    piV T N (bdry1 (treeCover T N hN) c) = bdry1 (coverComplex N (treeRel T) hN) (piE T N c) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      obtain ⟨q, e⟩ := x
      rw [bdry1_single]
      by_cases h : T.isTree e
      · rw [piE_single_tree (N := N) (x := (q, e)) h n, map_zero]
        have hg := germQ_eq_one_of_isTree (N := N) (g := (e, true)) h
        rw [map_smul, map_sub, piV_single, piV_single]
        show n • (Finsupp.single (q * germQ T N (e, true)) (1 : ℤ)
          - Finsupp.single q (1 : ℤ)) = 0
        rw [hg, mul_one, sub_self, smul_zero]
      · rw [piE_single_nontree (N := N) (x := (q, e)) h n, bdry1_single]
        rw [map_smul, map_sub, piV_single, piV_single]
        show n • (Finsupp.single (q * germQ T N (e, true)) (1 : ℤ)
          - Finsupp.single q (1 : ℤ)) = _
        rw [germQ_true_eq_qof (N := N) h]

  | _ => simp_all
/-- The augmentations agree. -/
theorem augC_piV (c : (CovQ T N × K.V) →₀ ℤ) :
    augC (coverComplex N (treeRel T) hN) (piV T N c) = augC (treeCover T N hN) c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      obtain ⟨q, a⟩ := x
      rw [piV_single, augC_single, augC_single]

  | _ => simp_all
/-! ### Contracting the tree and lifting the generators -/

variable (T)

/-- The loop of `K` at the root carried by a non-tree edge. -/
def loopPath (ε : NonTree T) : List (K.E × Bool) :=
  conjPath T [((ε : K.E), true)] (K.src (ε : K.E)) (K.tgt (ε : K.E))

/-- Lifting the loops of the generators: a section of the comparison map on one-chains. -/
def sectionE :
    ((CovQ T N × NonTree T) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × K.E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x =>
    pathChain (liftK T N (loopPath T x.2) x.1))

variable {T}

omit [DecidableEq (NonTree T)] in
theorem isPath_loopPath (ε : NonTree T) :
    IsPath K.src K.tgt (loopPath T ε) T.root T.root :=
  conjPath_isLoop T (isPath_single _)

omit [DecidableEq (NonTree T)] in
theorem pathWord_loopPath (ε : NonTree T) : pathWord T (loopPath T ε) = FreeGroup.of ε := by
  rw [loopPath, conjPath, pathWord_append, pathWord_append, pathWord_treePath,
    pathWord_revPath, pathWord_treePath]
  simp [pathWord, germWord, dif_neg ε.2]

omit [N.Normal] [DecidableEq (NonTree T)] in
theorem wordQ_loopPath (ε : NonTree T) : wordQ T N (loopPath T ε) = qof N ε := by
  show QuotientGroup.mk (pathWord T (loopPath T ε)) = _
  rw [pathWord_loopPath]
  rfl

variable (hN : ∀ f, treeRel T f ∈ N)

/-- **Lifting the generators**: the section is a chain homotopy inverse in degree one. -/
theorem bdry1_sectionE (u : (CovQ T N × NonTree T) →₀ ℤ) :
    bdry1 (treeCover T N hN) (sectionE T N u)
      = iotaV T N (bdry1 (coverComplex N (treeRel T) hN) u) := by
  induction u using Finsupp.induction_linear with
  | single x n =>
      obtain ⟨q, ε⟩ := x
      have hpath := liftK_isPath (T := T) (N := N) (isPath_loopPath (T := T) ε) q
      rw [wordQ_loopPath (N := N)] at hpath
      rw [sectionE, Finsupp.linearCombination_single, map_smul, bdry1_single]
      have hb :=
        bdry1_pathChain_of_isPath (X := treeCover T N hN) hpath
      simp_all

  | _ => simp_all
/-! ### One-cycles supported on the tree vanish -/

/-- The coefficient of a boundary at a vertex. -/
theorem bdry1_apply (X : Complex2.{u}) (z : X.E →₀ ℤ) w :
    bdry1 X z w = ∑ x ∈ z.support, z x *
      ((Finsupp.single (X.tgt x) (1 : ℤ)) w - (Finsupp.single (X.src x) (1 : ℤ)) w) := by simp [bdry1, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The non-root vertex whose tree edge is the given tree edge. -/
def treeTop {e} (he : T.isTree e) : K.V :=
  ((T.isTree_iff e).1 he).choose

omit [DecidableEq (NonTree T)] in
theorem treeTop_ne_root {e : K.E} (he : T.isTree e) : treeTop he ≠ T.root :=
  ((T.isTree_iff e).1 he).choose_spec.choose


omit [DecidableEq (NonTree T)] in
/-- The vertex of a tree edge farther from the root is unique. -/
theorem up_edge_unique {a b} (ha : a ≠ T.root) (hb : b ≠ T.root)
    (h : (T.up a ha).1 = (T.up b hb).1) : a = b := by
  by_cases hs : (T.up a ha).2 = (T.up b hb).2
  · have huv := Prod.ext h hs
    have h1 := T.up_src a ha
    have h2 := T.up_src b hb
    rw [huv, h2] at h1
    exact h1.symm
  · exfalso
    have huv : T.up b hb = revGerm (T.up a ha) := by
      refine Prod.ext h.symm ?_
      show (T.up b hb).2 = !(T.up a ha).2
      cases hx : (T.up a ha).2 <;> cases hy : (T.up b hb).2 <;> simp_all
    have hb' : b = T.parent a ha := by
      have h2 := T.up_src b hb
      rw [huv] at h2
      rw [← h2]
      simp [parent]
    have ha' : T.parent b hb = a := by
      show germTgt K.src K.tgt (T.up b hb) = a
      rw [huv]
      simpa using T.up_src a ha
    have h1 := T.ht_parent ha
    have h2 := T.ht_parent hb
    rw [← hb'] at h1
    rw [ha'] at h2
    omega

omit [DecidableEq (NonTree T)] in
theorem treeTop_eq {e : K.E} (he : T.isTree e) {a : K.V} (ha : a ≠ T.root)
    (h : (T.up a ha).1 = e) : treeTop he = a :=
  up_edge_unique (treeTop_ne_root he) ha (((fun {e} he => ((T.isTree_iff e).1 he).choose_spec.choose_spec) he).trans h.symm)

omit [DecidableEq (NonTree T)] in
/-- The endpoints of a tree edge are the vertex it belongs to and its parent. -/
theorem tree_edge_endpoints {e} {a} (ha : a ≠ T.root) (hup : (T.up a ha).1 = e) :
    (K.src e = a ∧ K.tgt e = T.parent a ha) ∨ (K.src e = T.parent a ha ∧ K.tgt e = a) := by
  have hsrc := T.up_src a ha
  have htgt : germTgt K.src K.tgt (T.up a ha) = T.parent a ha := rfl
  cases hb : (T.up a ha).2
  · right
    have hg : T.up a ha = (e, false) := Prod.ext hup hb
    rw [hg] at hsrc htgt
    simp at hsrc htgt
    exact ⟨htgt, hsrc⟩
  · grind [germSrc_true, germTgt_true, Prod.ext]

omit [DecidableEq (NonTree T)] in
theorem parent_ne_self {a} (ha : a ≠ T.root) : T.parent a ha ≠ a := by
  intro h
  have := T.ht_parent ha
  simp_all

omit [DecidableEq (NonTree T)] in
theorem covTgt_of_isTree {e} (he : T.isTree e) q :
    covTgt T N (q, e) = (q, K.tgt e) := by
  show (q * germQ T N (e, true), K.tgt e) = (q, K.tgt e)
  rw [germQ_eq_one_of_isTree (N := N) (g := (e, true)) he, mul_one]

omit [DecidableEq (NonTree T)] [N.Normal] in
theorem treeChain_eq_zero_gen {G : Type u} (tgt : G × K.E → G × K.V)
    (htgt : ∀ x, T.isTree x.2 → tgt x = (x.1, K.tgt x.2)) {z : (G × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : ∀ g v, v ≠ T.root → ∑ x ∈ z.support, z x * ((Finsupp.single (tgt x) (1 : ℤ)) (g, v)
      - (Finsupp.single (x.1, K.src x.2) (1 : ℤ)) (g, v)) = 0) : z = 0 := by
  by_contra hzne
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := z.support.exists_max_image
    (fun x => if h : T.isTree x.2 then T.ht (treeTop h) else 0) (Finsupp.support_nonempty_iff.2 hzne)
  have he₀ := hsupp x₀ hx₀mem
  obtain ⟨a₀, ha₀ne, ha₀up⟩ := (T.isTree_iff x₀.2).1 he₀
  have hg : ∀ x ∈ z.support, ∀ (a : K.V) (ha : a ≠ T.root), (T.up a ha).1 = x.2 →
      (if h : T.isTree x.2 then T.ht (treeTop h) else 0) = T.ht a := fun x hx a ha hup => by
    rw [dif_pos (hsupp x hx), treeTop_eq (hsupp x hx) ha hup]
  have hg₀ := hg x₀ hx₀mem a₀ ha₀ne ha₀up
  have hterm : ∀ x ∈ z.support, x ≠ x₀ →
      z x * ((Finsupp.single (tgt x) (1 : ℤ)) (x₀.1, a₀)
        - (Finsupp.single (x.1, K.src x.2) (1 : ℤ)) (x₀.1, a₀)) = 0 := by
    intro x hx hxne
    have hex := hsupp x hx
    obtain ⟨a, hane, haup⟩ := (T.isTree_iff x.2).1 hex
    have hle : T.ht a ≤ T.ht a₀ := by grind
    have hht := T.ht_parent hane
    have key : ∀ v, (v = K.src x.2 ∨ v = K.tgt x.2) → (x.1, v) ≠ (x₀.1, a₀) := by
      rintro v hv hc
      rw [Prod.mk.injEq] at hc
      rcases tree_edge_endpoints hane haup with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hv with rfl | rfl <;> grind
    rw [htgt x hex, Finsupp.single_eq_of_ne (Ne.symm (key _ (Or.inr rfl))),
      Finsupp.single_eq_of_ne (Ne.symm (key _ (Or.inl rfl))), sub_self, mul_zero]
  have hzero := (hz x₀.1 a₀ ha₀ne).symm.trans (Finset.sum_eq_single_of_mem x₀ hx₀mem hterm)
  have hzx₀ := Finsupp.mem_support_iff.1 hx₀mem
  have hpne := parent_ne_self (T := T) ha₀ne
  rw [htgt x₀ he₀] at hzero
  rcases tree_edge_endpoints ha₀ne ha₀up with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
    rw [hs, ht] at hzero <;>
    simp [Prod.mk.injEq, Ne.symm hpne] at hzero <;> exact hzx₀ (by omega)

omit [DecidableEq (NonTree T)] in
theorem treeChain_eq_zero {z : (CovQ T N × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : bdry1 (treeCover T N hN) z = 0) : z = 0 :=
  treeChain_eq_zero_gen (T := T) (covTgt T N)
    (fun x h => covTgt_of_isTree (N := N) h x.1) hsupp fun g v _ => by
      have h := congrArg (· (g, v)) hz; rw [bdry1_apply] at h
      convert h using 1; rfl

/-! ### Acyclicity -/

omit [N.Normal] in
/-- The coefficient of the comparison map at a non-tree edge. -/
theorem piE_apply (z : (CovQ T N × K.E) →₀ ℤ) q (ε : NonTree T) :
    piE T N z (q, ε) = z (q, (ε : K.E)) := by
  induction z using Finsupp.induction_linear with
  | single x n =>
      by_cases h : T.isTree x.2
      · rw [piE_single_tree (N := N) h n]
        have hne : x ≠ (q, (ε : K.E)) := by grind
        simp [hne]
      · grind [piE_single_nontree, Prod.ext_iff]

  | _ => simp_all
omit [N.Normal] in
theorem support_isTree_of_piE_eq_zero {z : (CovQ T N × K.E) →₀ ℤ} (h : piE T N z = 0) :
    ∀ x ∈ z.support, T.isTree x.2 := by
  intro x hx
  by_contra hnt
  have hval := piE_apply (N := N) z x.1 ⟨x.2, hnt⟩
  simp_all

end SpanningTree
end Comb

namespace Comb
namespace SpanningTree


/-! ### Compatible spanning trees along a chain -/

/-- **A spanning tree of the first stage of a chain extends to all stages**, each tree meeting
the previous stage exactly in the previous tree. -/
theorem exists_compatible_trees (X : ℕ → Complex2.{u}) (inc : ∀ r, Hom (X r) (X (r + 1)))
    (hconn : ∀ r, IsConnected (X r)) (hV : ∀ r, Function.Injective (inc r).onV)
    (hE : ∀ r, Function.Injective (inc r).onE) T₀ :
    ∃ T : ∀ r, SpanningTree (X r), T 0 = T₀ ∧
      ∀ (r : ℕ) (e : (X r).E), (T (r + 1)).isTree ((inc r).onE e) ↔ (T r).isTree e := by
  have step : ∀ (r : ℕ) (Tr : SpanningTree (X r)), ∃ T' : SpanningTree (X (r + 1)),
      ∀ e : (X r).E, T'.isTree ((inc r).onE e) ↔ Tr.isTree e := by
    intro r Tr
    obtain ⟨T', -, hT'⟩ :=
      exists_extension (inc r) (hconn (r + 1)) Tr.root Tr (hV r) (hE r)
    exact ⟨T', hT'⟩
  choose next hnext using step
  refine ⟨fun r => Nat.rec T₀ (fun r Tr => next r Tr) r, rfl, ?_⟩
  simp_all

/-! ### Chains of two-complexes -/

end SpanningTree
end Comb

namespace Comb


/-! ### Cancelling a common prefix and suffix from a homotopy -/

/-- A homotopy between two paths conjugated by a fixed prefix and suffix comes from a homotopy
between the paths themselves. -/
theorem htpy_of_congr_append {X : Complex2.{u}} {a b c d}
    {r s p q}
    (hr : IsPath X.src X.tgt r c a) (hs : IsPath X.src X.tgt s b d)
    (hp : IsPath X.src X.tgt p a b) (hq : IsPath X.src X.tgt q a b)
    (h : Htpy X c d (r ++ p ++ s) (r ++ q ++ s)) : Htpy X a b p q := by
  have key : ∀ l, IsPath X.src X.tgt l a b →
      Htpy X a b (revPath r ++ (r ++ l ++ s) ++ revPath s) l := by
    intro l hl
    have hrl := (isPath_revPath hr).append hr
    have hss := hs.append (isPath_revPath hs)
    have hlss := hl.append hss
    have e1 : revPath r ++ (r ++ l ++ s) ++ revPath s
        = (revPath r ++ r) ++ (l ++ (s ++ revPath s)) := by
      simp [List.append_assoc]
    have h1 :=
      Htpy.append_congr hrl hlss (htpy_revPath_append hr) (Htpy.refl _)
    have h2 :=
      Htpy.append_congr hl hss (Htpy.refl _) (htpy_append_revPath hs)
    rw [e1]
    refine h1.trans ?_
    simpa using h2
  have h' := h.congr_append (isPath_revPath hr) (isPath_revPath hs)
  exact ((key p hp).symm.trans h').trans (key q hq)

namespace SpanningTree

variable {K : Complex2.{u}} (T : SpanningTree K)
variable [DecidableEq (NonTree T)]

/-- The relator subgroup of the collapsed presentation. -/
abbrev relTree : Subgroup (FreeGroup (NonTree T)) := relSub (treeRel T)

/-- The universal cover of `K`, in the algebraic model: the cover attached to the relator
subgroup of the collapsed presentation. -/
abbrev treeUniv : Complex2.{u} :=
  treeCover T (relTree T) (rel_mem_relSub (treeRel T))

/-! ### The element of `π₁(K)` spelled by a vertex of the homotopy-theoretic cover -/

variable {T}

/-- The element of `π₁(K) = ⟨E ∖ T | r⟩` spelled by a homotopy class of edge paths. -/
def uvQ {x₀} : UV K x₀ → CovQ T (relTree T) :=
  Quotient.lift (fun p => wordQ T (relTree T) p.1)
    (fun _ _ h => wordClass_htpy T h)

@[simp] theorem uvQ_mk {x₀ : K.V} (p : PathFrom K x₀) :
    uvQ (T := T) (UV.mk p) = wordQ T (relTree T) p.1 := rfl

omit [DecidableEq (NonTree T)] in
theorem uvQ_extend {x₀ : K.V} {c : UV K x₀} {eb : K.E × Bool}
    (h : endV c = germSrc K.src K.tgt eb) :
    uvQ (T := T) (Comb.extend eb c) = uvQ (T := T) c * germQ T (relTree T) eb := by
  induction c using UV.ind with
  | h p => simp_all [extend_mk, uvQ_mk, extendP_pos, wordQ_append, wordQ_cons, wordQ_nil]

/-! ### The two-chain map is injective: `uvQ` separates classes with the same endpoint -/

omit [DecidableEq (NonTree T)] in
theorem uvQ_conjPath {x₀ b : K.V} {l : List (K.E × Bool)} (hl : IsPath K.src K.tgt l x₀ b) :
    pi1ToPres T (loopOf T hl) = wordQ T (relTree T) l := by
  show wordClass T (conjPath T l x₀ b) = _
  rw [conjPath, wordClass_append, wordClass_append]
  have h₁ : wordClass T (T.treePath x₀) = 1 := by
    show QuotientGroup.mk (pathWord T (T.treePath x₀)) = 1
    rw [pathWord_treePath]; rfl
  have h₂ : wordClass T (revPath (T.treePath b)) = 1 := by
    show QuotientGroup.mk (pathWord T (revPath (T.treePath b))) = 1
    rw [pathWord_revPath, pathWord_treePath]
    simp
  aesop

omit [DecidableEq (NonTree T)] in
/-- **Two homotopy classes of paths with the same endpoint spelling the same element of
`π₁(K)` are equal.**  This is the injectivity half of the computation of `π₁`. -/
theorem uvQ_injective {x₀ : K.V} {c d : UV K x₀} (hq : uvQ (T := T) c = uvQ (T := T) d)
    (he : endV c = endV d) : c = d := by
  induction c using UV.ind with
  | h p =>
    induction d using UV.ind with
    | h q =>
      have hpe : endpt K x₀ p.1 = endpt K x₀ q.1 := he
      have hp := p.2
      have hq' : IsPath K.src K.tgt q.1 x₀ (endpt K x₀ p.1) := by grind
      have hloop : loopOf T hp = loopOf T hq' := by
        refine (pi1EquivPres T).injective ?_
        show pi1ToPres T (loopOf T hp) = pi1ToPres T (loopOf T hq')
        rw [uvQ_conjPath hp, uvQ_conjPath hq']
        exact hq
      have hhtpy := Quotient.exact hloop
      refine Quotient.sound ?_
      exact htpy_of_congr_append (T.treePath_isPath x₀)
        (isPath_revPath (T.treePath_isPath (endpt K x₀ p.1))) hp hq' hhtpy

omit [DecidableEq (NonTree T)] in
/-- **Every element of `π₁(K)` is spelled by a path to every vertex.** -/
theorem exists_uvQ x₀ g a :
    ∃ c : UV K x₀, uvQ (T := T) c = g ∧ endV c = a := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective (s := relTree T) g
  obtain ⟨L, hL, hLw⟩ := exists_loop_spelling T w
  set l := revPath (T.treePath x₀) ++ L ++ T.treePath a with hldef
  have hl :=
    ((isPath_revPath (T.treePath_isPath x₀)).append hL).append (T.treePath_isPath a)
  have hend := endpt_eq_of_isPath hl
  refine ⟨UV.mk ⟨l, by rw [hend]; exact hl⟩, ?_, ?_⟩
  · show wordQ T (relTree T) l = _
    rw [hldef, wordQ_append, wordQ_append, wordQ_treePath]
    have hrev : wordQ T (relTree T) (revPath (T.treePath x₀)) = 1 := by
      show QuotientGroup.mk (pathWord T (revPath (T.treePath x₀))) = 1
      rw [pathWord_revPath, pathWord_treePath]
      simp
    rw [hrev, one_mul, mul_one]
    show QuotientGroup.mk (pathWord T L) = _
    rw [hLw]
  · tauto

/-! ### The cellular map to the algebraic model -/

variable (T)

/-- The map of edges: the edge `(c, e)` of the homotopy-theoretic cover goes to the edge
`(uvQ c, e)` of the algebraic one. -/
def uvEdge {x₀} (E : UE K x₀) : (treeUniv T).E := (uvQ (T := T) E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace {x₀} (F : UF K x₀) : (treeUniv T).F := (uvQ (T := T) F.1.1, F.1.2)

omit [DecidableEq (NonTree T)] in
/-- **The lifts of an edge path in the two models agree.** -/
theorem map_uLiftPath_tree {x₀} : ∀ (L : List (K.E × Bool)) (c : UV K x₀) (w : K.V),
    IsPath K.src K.tgt L (endV c) w →
      (uLiftPath L c).map (fun Eb => (uvEdge T Eb.1, Eb.2))
        = liftK T (relTree T) L (uvQ (T := T) c) := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons eb t ih =>
      intro c w hL
      obtain ⟨e, b⟩ := eb
      cases b with
      | true =>
          have hc := hL.1
          have hnext : IsPath K.src K.tgt t (endV (Comb.extend (e, true) c)) w := by simp_all [endV_extend]
          rw [uLiftPath_cons hc, List.map_cons, liftK_cons,
            ih (Comb.extend (e, true) c) w hnext, uvQ_extend hc]
          congr 1
      | false =>
          have hc := hL.1
          have hnext : IsPath K.src K.tgt t (endV (Comb.extend (e, false) c)) w := by simp_all [endV_extend]
          rw [uLiftPath_cons hc, List.map_cons, liftK_cons,
            ih (Comb.extend (e, false) c) w hnext, uvQ_extend hc]
          congr 1
          show ((uvQ (T := T) (Comb.extend (e, false) c), e), false)
            = SpanningTree.liftGerm T (relTree T) (uvQ (T := T) c) (e, false)
          rw [uvQ_extend hc]
          simp [SpanningTree.liftGerm]

/-- **The homotopy-theoretic universal cover of `K` is the algebraic one.** -/
def treeUnivHom x₀ : Hom (uCover K x₀) (treeUniv T) where
  onV c := (uvQ (T := T) c, endV c)
  onE := uvEdge T
  onF := uvFace T
  src_onE E := by
    show covSrc T (relTree T) (uvQ (T := T) E.1.1, E.1.2) = (uvQ (T := T) E.1.1, endV E.1.1)
    show (uvQ (T := T) E.1.1, K.src E.1.2) = (uvQ (T := T) E.1.1, endV E.1.1)
    rw [E.2]
  tgt_onE E := by
    show covTgt T (relTree T) (uvQ (T := T) E.1.1, E.1.2)
      = (uvQ (T := T) (Comb.extend (E.1.2, true) E.1.1), endV (Comb.extend (E.1.2, true) E.1.1))
    rw [uvQ_extend (eb := (E.1.2, true)) E.2, endV_extend (eb := (E.1.2, true)) E.2]
    rfl
  base_onF F := by
    show (uvQ (T := T) F.1.1, K.base F.1.2) = (uvQ (T := T) F.1.1, endV F.1.1)
    rw [F.2]
  att_onF F := by
    have hbase : endV F.1.1 = K.base F.1.2 := F.2
    have hatt : IsPath K.src K.tgt (K.att F.1.2) (endV F.1.1) (K.base F.1.2) := by
      rw [hbase]; exact K.att_isLoop F.1.2
    show liftK T (relTree T) (K.att F.1.2) (uvQ (T := T) F.1.1)
      = (uLiftPath (K.att F.1.2) F.1.1).map (fun Eb => (uvEdge T Eb.1, Eb.2))
    rw [map_uLiftPath_tree T (K.att F.1.2) F.1.1 (K.base F.1.2) hatt]

/-! ### The map is bijective -/

omit [DecidableEq (NonTree T)] in
theorem uvEdge_injective {x₀} : Function.Injective (uvEdge T (x₀ := x₀)) := by
  rintro ⟨⟨c, e⟩, hc⟩ ⟨⟨d, e'⟩, hd⟩ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 : e = e' := congrArg Prod.snd hEq
  subst h2
  have hend : endV c = endV d := by rw [hc, hd]
  exact Subtype.ext (Prod.ext (uvQ_injective h1 hend) rfl)

theorem uvFace_injective {x₀} : Function.Injective (uvFace T (x₀ := x₀)) := by
  rintro ⟨⟨c, f⟩, hc⟩ ⟨⟨d, f'⟩, hd⟩ hEq
  have h1 := congrArg Prod.fst hEq
  have h2 : f = f' := congrArg Prod.snd hEq
  subst h2
  have hend : endV c = endV d := by rw [hc, hd]
  exact Subtype.ext (Prod.ext (uvQ_injective h1 hend) rfl)

omit [DecidableEq (NonTree T)] in
theorem uvFace_surjective {x₀} :
    Function.Surjective (uvFace T (x₀ := x₀)) := by
  rintro ⟨g, f⟩
  obtain ⟨c, hc, hend⟩ := exists_uvQ x₀ g (K.base f)
  exact ⟨⟨(c, f), hend⟩, by simp [uvFace, hc]⟩

/-! ### `π₂` is the same in the two models -/

/-- **A two-chain of the homotopy-theoretic universal cover of `K` is a cycle exactly when the
corresponding two-chain of the universal cover of the collapsed presentation complex is.**
Collapsing a spanning tree does not change `π₂`. -/
theorem mem_pi2_iff_bdry2_univCover {x₀} (u : (uCover K x₀).F →₀ ℤ) :
    u ∈ Pi2 K x₀ ↔
      bdry2 (univCover (treeRel T)) (chain2 (treeUnivHom T x₀) u) = 0 := by
  have hkey : bdry2 (univCover (treeRel T)) (chain2 (treeUnivHom T x₀) u)
      = piE T (relTree T) (chain1 (treeUnivHom T x₀) (bdry2 (uCover K x₀) u)) := by
    rw [← bdry2_chain2 (treeUnivHom T x₀) u]
    exact (piE_bdry2 (T := T) (N := relTree T) (hN := rel_mem_relSub (treeRel T))
      (chain2 (treeUnivHom T x₀) u)).symm
  constructor
  · intro hu
    have h0 := hu
    rw [hkey, h0, map_zero, map_zero]
  · intro hu
    set z := chain1 (treeUnivHom T x₀) (bdry2 (uCover K x₀) u) with hz
    have hze : piE T (relTree T) z = 0 := by rw [hz, ← hkey]; exact hu
    have hbz : bdry1 (treeUniv T) z = 0 := by
      rw [hz, ← bdry2_chain2 (treeUnivHom T x₀) u]
      exact bdry1_bdry2 _
    have hzero :=
      treeChain_eq_zero (T := T) (N := relTree T) (hN := rel_mem_relSub (treeRel T))
        (support_isTree_of_piE_eq_zero (T := T) (N := relTree T) hze) hbz
    have hinj : Function.Injective (chain1 (treeUnivHom T x₀)) :=
      Finsupp.mapDomain_injective (uvEdge_injective T)
    exact hinj (by rw [← hz, hzero, map_zero])

/-- Every two-chain of the universal cover of the collapsed presentation complex comes from a
two-chain of the homotopy-theoretic universal cover of `K`. -/
theorem chain2_treeUnivHom_surjective {x₀} :
    Function.Surjective (chain2 (treeUnivHom T x₀)) := by
  intro v
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (M := ℤ) (uvFace_surjective T (x₀ := x₀)) v
  exact ⟨u, hu⟩

end SpanningTree
end Comb

namespace Comb
namespace SpanningTree


/-! ### Naturality of the identification of the two models -/

section Naturality

variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
variable [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)]
variable {h : Hom X Y} (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)

omit [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)] in
/-- The element of `π₁` spelled by the image of a path is the image of the element spelled by
the path. -/
theorem uvQ_univLiftV {x₀} c :
    uvQ (T := TY) (univLiftV x₀ h c)
      = presInclGroupHom (nonTreeIncl hiff) (treeRel TX) (treeRel TY) h.onF
          (treeRel_onF hiff) (uvQ (T := TX) c) := by
  induction c using UV.ind with
  | h p =>
      show QuotientGroup.mk (pathWord TY (mapPath h p.1)) = _
      rw [pathWord_mapPath hiff]
      rfl

/-- The identification of the two models of the universal cover is natural in a subcomplex
inclusion: on two-cells it carries the lift of the inclusion to the inclusion of the universal
covers of the collapsed presentation complexes. -/
theorem uvFace_univLiftF hE {x₀} F :
    uvFace TY (univLiftF x₀ h F)
      = (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) (treeRel TX)
          (treeRel TY) h.onF (treeRel_onF hiff)).onF (uvFace TX F) := by
  show ((uvQ (T := TY) (univLiftV x₀ h F.1.1), h.onF F.1.2) : (treeUniv TY).F)
    = Prod.map (presInclGroupHom (nonTreeIncl hiff) (treeRel TX) (treeRel TY) h.onF
        (treeRel_onF hiff)) h.onF (uvQ (T := TX) F.1.1, F.1.2)
  rw [uvQ_univLiftV hiff]
  rfl

/-- The square of two-chains commutes. -/
theorem chain2_treeUnivHom_square hE {x₀}
    (u : (uCover X x₀).F →₀ ℤ) :
    chain2 (treeUnivHom TY (h.onV x₀)) (chain2 (univLift X h x₀) u)
      = chain2 (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
          (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff)) (chain2 (treeUnivHom TX x₀) u) := by
  show Finsupp.mapDomain (uvFace TY) (Finsupp.mapDomain (univLiftF x₀ h) u)
    = Finsupp.mapDomain (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
        (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff)).onF (Finsupp.mapDomain (uvFace TX) u)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  refine congrArg (fun k => Finsupp.mapDomain k u) ?_
  funext F
  exact uvFace_univLiftF hiff hE F

/-- **If a subcomplex inclusion is zero on `π₂`, so is the induced inclusion of the collapsed
presentation complexes.**  This is the dictionary that turns the topological form of condition
(1) of Theorem A into the algebraic one used in Section 2 of the paper. -/
theorem zeroPi2_presInclHom_of_zeroPi2 hE (hzero : ZeroPi2 h) :
    ZeroPi2 (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) (treeRel TX)
      (treeRel TY) h.onF (treeRel_onF hiff)) := by
  refine (Comb.zeroPi2_presInclHom_iff (ρ := treeRel TX) (σ := treeRel TY) (nonTreeIncl hiff)
    (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).2 ?_
  intro v hv
  obtain ⟨u, rfl⟩ := chain2_treeUnivHom_surjective TX (x₀ := TX.root) v
  have hu := (mem_pi2_iff_bdry2_univCover TX u).2 hv
  rw [← chain2_treeUnivHom_square hiff hE u, hzero TX.root u hu, map_zero]

end Naturality

/-! ### Chains of two-complexes with the topological hypothesis -/

namespace ComplexChainTop

variable {K : Complex2.{u}} {T₀ : SpanningTree K} {n : ℕ}

end ComplexChainTop

variable {K : Complex2.{u}} (T₀ : SpanningTree K)
variable [Fintype (NonTree T₀)] [DecidableEq (NonTree T₀)] [Fintype K.F] [DecidableEq K.F]

end SpanningTree

/-! ### The statement without spanning trees -/

end Comb

namespace Comb


variable {D K : Complex2.{u}} {p : Hom D K} {x₀ : K.V} {d₀ : D.V}

/-! ### Endpoints of lifted paths -/

variable (p d₀) in
/-- `LiftsTo p d₀ q v`: the edge path `q` of the base lifts to an edge path from `d₀` to `v`. -/
def LiftsTo (q : List (K.E × Bool)) (v : D.V) : Prop :=
  ∃ m, IsPath D.src D.tgt m d₀ v ∧ mapPath p m = q

theorem exists_liftsTo (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (q : PathFrom K x₀) :
    ∃ v, LiftsTo p d₀ q.1 v := by
  obtain ⟨m, c, hm, hmap⟩ :=
    exists_liftPathAt hcov q.1 d₀ (endpt K x₀ q.1) (by rw [hd]; exact q.2)
  tauto

theorem liftsTo_unique (hcov : IsCovering p) {q} {v w}
    (hv : LiftsTo p d₀ q v) (hw : LiftsTo p d₀ q w) : v = w := by
  obtain ⟨m, hm, hmap⟩ := hv
  obtain ⟨m', hm', hmap'⟩ := hw
  have hmm := liftPath_unique hcov m m' d₀ v w hm hm' (by rw [hmap, hmap'])
  subst hmm
  exact isPath_endpoint_eq hm hm'

/-- The endpoint of a lift only depends on the homotopy class of the path. -/
theorem liftsTo_htpy (hcov : IsCovering p) (hd : p.onV d₀ = x₀) {q q'}
    {v} (hv : LiftsTo p d₀ q v) (h : Htpy K x₀ (endpt K x₀ q) q q') :
    LiftsTo p d₀ q' v := by
  obtain ⟨m, hm, hmap⟩ := hv
  have hpath := isPath_mapPath p hm
  rw [hmap, hd] at hpath
  have hb := endpt_eq_of_isPath hpath
  rw [hb, ← hd] at h
  obtain ⟨m', hm', hmap', -⟩ := lift_htpy hcov hm (by rw [hmap]; exact h)
  exact ⟨m', hm', hmap'⟩

/-! ### The lift on vertices -/

/-- The lift of the universal cover on vertices: the class of a path from `x₀` goes to the
endpoint of the lift of that path at `d₀`. -/
def coverV (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (c : UV K x₀) : D.V :=
  Quotient.liftOn c (fun q => Classical.choose (exists_liftsTo hcov hd q)) (by
    intro q q' hqq'
    exact liftsTo_unique hcov
      (liftsTo_htpy hcov hd (Classical.choose_spec (exists_liftsTo hcov hd q)) hqq')
      (Classical.choose_spec (exists_liftsTo hcov hd q')))

theorem coverV_spec hcov (hd : p.onV d₀ = x₀) q :
    LiftsTo p d₀ q.1 (coverV hcov hd (UV.mk q)) :=
  Classical.choose_spec (exists_liftsTo hcov hd q)

theorem coverV_eq hcov (hd : p.onV d₀ = x₀) {q} {v}
    (h : LiftsTo p d₀ q.1 v) : coverV hcov hd (UV.mk q) = v :=
  liftsTo_unique hcov (coverV_spec hcov hd q) h

theorem coverV_base hcov (hd : p.onV d₀ = x₀) :
    coverV hcov hd (UV.base K x₀) = d₀ :=
  coverV_eq hcov hd ⟨[], rfl, rfl⟩

/-- The lift covers the projection of the universal cover. -/
theorem onV_coverV hcov (hd : p.onV d₀ = x₀) c :
    p.onV (coverV hcov hd c) = endV c := by
  induction c using UV.ind with
  | h q =>
      obtain ⟨m, hm, hmap⟩ := coverV_spec hcov hd q
      have hpath :=
        isPath_mapPath p hm
      rw [hmap, hd] at hpath
      exact (endpt_eq_of_isPath hpath).symm

/-- Extending a class by an oriented edge moves the lift along the lifted edge. -/
theorem coverV_extend hcov (hd : p.onV d₀ = x₀) {c}
    {eb} (h : endV c = germSrc K.src K.tgt eb) {x}
    (hx1 : germSrc D.src D.tgt x = coverV hcov hd c) (hx2 : (p.onE x.1, x.2) = eb) :
    coverV hcov hd (extend eb c) = germTgt D.src D.tgt x := by
  induction c using UV.ind with
  | h q =>
      have h' := h
      obtain ⟨m, hm, hmap⟩ := coverV_spec hcov hd q
      rw [extend_mk]
      refine coverV_eq hcov hd ⟨m ++ [x], hm.append ⟨hx1.symm, rfl⟩, ?_⟩
      rw [extendP_pos h', mapPath_append, hmap]
      show q.1 ++ [(p.onE x.1, x.2)] = q.1 ++ [eb]
      rw [hx2]

/-! ### The lift on edges -/

theorem coverE_cond hcov (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    germSrc K.src K.tgt (ce.1.2, true) = p.onV (coverV hcov hd ce.1.1) := by
  rw [onV_coverV]
  exact ce.2.symm

/-- The lift, at the image of its initial vertex, of the oriented edge underlying an edge of
the universal cover. -/
def coverGerm (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) :
    D.E × Bool :=
  Classical.choose (exists_unique_liftGerm hcov (coverV hcov hd ce.1.1) (coverE_cond hcov hd ce))

theorem coverGerm_spec hcov (hd : p.onV d₀ = x₀) ce :
    germSrc D.src D.tgt (coverGerm hcov hd ce) = coverV hcov hd ce.1.1 ∧
      (p.onE (coverGerm hcov hd ce).1, (coverGerm hcov hd ce).2) = (ce.1.2, true) :=
  (Classical.choose_spec
    (exists_unique_liftGerm hcov (coverV hcov hd ce.1.1) (coverE_cond hcov hd ce))).1

theorem coverGerm_snd hcov (hd : p.onV d₀ = x₀) ce :
    (coverGerm hcov hd ce).2 = true :=
  congrArg Prod.snd (coverGerm_spec hcov hd ce).2

/-- The lift of the universal cover on edges. -/
def coverE (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (ce : UE K x₀) : D.E :=
  (coverGerm hcov hd ce).1

theorem onE_coverE hcov (hd : p.onV d₀ = x₀) ce :
    p.onE (coverE hcov hd ce) = ce.1.2 :=
  congrArg Prod.fst (coverGerm_spec hcov hd ce).2

theorem coverGerm_eq hcov (hd : p.onV d₀ = x₀) ce :
    coverGerm hcov hd ce = (coverE hcov hd ce, true) := by grind [coverE, coverGerm_snd]

theorem src_coverE hcov (hd : p.onV d₀ = x₀) ce :
    D.src (coverE hcov hd ce) = coverV hcov hd ce.1.1 := by
  have h := (coverGerm_spec hcov hd ce).1
  simp_all [coverGerm_eq, germSrc_true]

theorem tgt_coverE hcov (hd : p.onV d₀ = x₀) ce :
    D.tgt (coverE hcov hd ce) = coverV hcov hd (extend (ce.1.2, true) ce.1.1) := by
  have hcond := ce.2
  have h := coverV_extend hcov hd (c := ce.1.1) (eb := (ce.1.2, true)) hcond
    (x := coverGerm hcov hd ce) (coverGerm_spec hcov hd ce).1 (coverGerm_spec hcov hd ce).2
  simp_all [coverGerm_eq, germTgt_true]

/-! ### The lift on two-cells -/

theorem coverF_cond hcov (hd : p.onV d₀ = x₀) (cf : UF K x₀) :
    K.base cf.1.2 = p.onV (coverV hcov hd cf.1.1) := by grind [onV_coverV]

/-- The lift of the universal cover on two-cells. -/
def coverF (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (cf : UF K x₀) : D.F :=
  Classical.choose (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))

theorem onF_coverF hcov (hd : p.onV d₀ = x₀) cf :
    p.onF (coverF hcov hd cf) = cf.1.2 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.1

theorem base_coverF hcov (hd : p.onV d₀ = x₀) cf :
    D.base (coverF hcov hd cf) = coverV hcov hd cf.1.1 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.2

/-! ### Paths -/

/-- The image of an edge path of the universal cover. -/
def mapUP (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (L : List (UE K x₀ × Bool)) :
    List (D.E × Bool) :=
  L.map (fun x => (coverE hcov hd x.1, x.2))

theorem germSrc_mapUP hcov (hd : p.onV d₀ = x₀) x :
    germSrc D.src D.tgt (coverE hcov hd x.1, x.2)
      = coverV hcov hd (germSrc (uCover K x₀).src (uCover K x₀).tgt x) := by
  obtain ⟨ce, b⟩ := x
  cases b with
  | true => exact src_coverE hcov hd ce
  | false => exact tgt_coverE hcov hd ce

theorem germTgt_mapUP hcov (hd : p.onV d₀ = x₀) x :
    germTgt D.src D.tgt (coverE hcov hd x.1, x.2)
      = coverV hcov hd (germTgt (uCover K x₀).src (uCover K x₀).tgt x) := by
  obtain ⟨ce, b⟩ := x
  cases b with
  | true => exact tgt_coverE hcov hd ce
  | false => exact src_coverE hcov hd ce

theorem isPath_mapUP hcov (hd : p.onV d₀ = x₀) :
    ∀ (L : List (UE K x₀ × Bool)) (a b : UV K x₀),
      IsPath (uCover K x₀).src (uCover K x₀).tgt L a b →
        IsPath D.src D.tgt (mapUP hcov hd L) (coverV hcov hd a) (coverV hcov hd b) := by
  intro L
  induction L with
  | nil => tauto
  | cons x L ih =>
      intro a b h
      refine ⟨?_, ?_⟩
      · simp_all [germSrc_mapUP]
      · have := ih (germTgt (uCover K x₀).src (uCover K x₀).tgt x) b h.2
        rwa [← germTgt_mapUP hcov hd x] at this

theorem mapPath_mapUP hcov (hd : p.onV d₀ = x₀) L :
    mapPath p (mapUP hcov hd L) = mapPath (univProj K x₀) L := by
  simp only [mapPath, mapUP, List.map_map, Function.comp_def, onE_coverE]
  rfl

/-! ### The cellular lift -/

/-- **The universal cover maps to every covering.**  The lift of `univProj : uCover K x₀ → K`
along the covering `p : D → K` determined by the choice of a vertex `d₀` over `x₀`. -/
def coverHom (hcov : IsCovering p) (hd : p.onV d₀ = x₀) :
    Hom (uCover K x₀) D where
  onV := coverV hcov hd
  onE := coverE hcov hd
  onF := coverF hcov hd
  src_onE := fun ce => src_coverE hcov hd ce
  tgt_onE := fun ce => tgt_coverE hcov hd ce
  base_onF := fun cf => base_coverF hcov hd cf
  att_onF := fun cf => by
    have hloop := uAtt_isLoop (X := K) (x₀ := x₀) cf
    have hA : IsPath D.src D.tgt (mapUP hcov hd (uAtt cf)) (coverV hcov hd cf.1.1)
        (coverV hcov hd cf.1.1) := isPath_mapUP hcov hd _ _ _ hloop
    have hproj : mapPath p (mapUP hcov hd (uAtt cf)) = K.att (p.onF (coverF hcov hd cf)) := by
      rw [mapPath_mapUP, onF_coverF]
      exact ((univProj K x₀).att_onF cf).symm
    exact (eq_att_of_lift hcov hA (base_coverF hcov hd cf) hproj).symm

/-! ### Acyclic covers force the Cockcroft property -/

end Comb

namespace Comb


/-! ### Uniqueness of lifts along a covering -/

section Unique

variable {X Z W : Complex2.{u}}

theorem mapPath_comp (g : Hom Z W) (h : Hom X Z) (l : List (X.E × Bool)) :
    mapPath g (mapPath h l) = mapPath (g.comp h) l := by
  simp [mapPath, List.map_map, Function.comp_def, Hom.comp]

variable {q : Hom Z W} {A B : Hom X Z}

/-- **Uniqueness of lifts, on vertices.**  Two cellular maps of a connected complex into a
covering with the same composite with the covering which agree at one vertex agree on all
vertices. -/
theorem lift_onV_eq (hq : IsCovering q) (hX : IsConnected X)
    (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e)) {x} (hx : A.onV x = B.onV x) :
    ∀ v, A.onV v = B.onV v := by
  intro v
  obtain ⟨m, hm⟩ := hX x v
  have hA := isPath_mapPath A hm
  have hB : IsPath Z.src Z.tgt (mapPath B m) (A.onV x) (B.onV v) := by simp_all [isPath_mapPath]
  have hmap : mapPath q (mapPath A m) = mapPath q (mapPath B m) := by simp_all [mapPath, List.map_map, Function.comp_def]
  have hlists := liftPath_unique hq (mapPath A m) (mapPath B m) (A.onV x) _ _ hA hB hmap
  rw [← hlists] at hB
  exact isPath_endpoint_eq hA hB

/-- **Uniqueness of lifts, on edges.** -/
theorem lift_onE_eq (hq : IsCovering q) (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ e, A.onE e = B.onE e := by
  intro e
  have h1 : germSrc Z.src Z.tgt (A.onE e, true) = A.onV (X.src e) := A.src_onE e
  have h2 : germSrc Z.src Z.tgt (B.onE e, true) = A.onV (X.src e) := by simp_all [germSrc_true, B.src_onE]
  have h3 : (q.onE (A.onE e, true).1, (A.onE e, true).2)
      = (q.onE (B.onE e, true).1, (B.onE e, true).2) := by rw [hE e]
  exact congrArg Prod.fst (liftGerm_unique hq h1 h2 h3)

/-- **Uniqueness of lifts, on two-cells.** -/
theorem lift_onF_eq (hq : IsCovering q) (hF : ∀ f, q.onF (A.onF f) = q.onF (B.onF f))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ f, A.onF f = B.onF f := by
  intro f
  have hv : W.base (q.onF (A.onF f)) = q.onV (A.onV (X.base f)) := by
    rw [q.base_onF, A.base_onF]
  obtain ⟨g, -, huniq⟩ := exists_unique_liftCell hq (q.onF (A.onF f)) hv
  rw [huniq (A.onF f) ⟨rfl, A.base_onF f⟩,
    huniq (B.onF f) ⟨(hF f).symm, by rw [B.base_onF f, hV]⟩]

end Unique

/-! ### The lifting criterion -/

section Lift

variable {D Y : Complex2.{u}}

theorem mapPath_revPath (f : Hom D Y) (m : List (D.E × Bool)) :
    mapPath f (revPath m) = revPath (mapPath f m) := by simp [mapPath, revPath, revGerm]

/-- A map which kills `π₁` sends any two paths with the same endpoints to homotopic paths. -/
theorem htpy_mapPath_of_pi1Trivial {f} (htriv : Pi1Trivial f)
    {m m'} {a b} (hm : IsPath D.src D.tgt m a b)
    (hm' : IsPath D.src D.tgt m' a b) :
    Htpy Y (f.onV a) (f.onV b) (mapPath f m) (mapPath f m') := by
  have hP := isPath_mapPath f hm
  have hQ := isPath_mapPath f hm'
  have hQrev :=
    isPath_revPath hQ
  have h0 : Htpy Y (f.onV a) (f.onV a) (mapPath f m ++ revPath (mapPath f m')) [] := by
    have hloop :=
      isPath_append_iff.mpr ⟨b, hm, isPath_revPath hm'⟩
    have h := htriv a (m ++ revPath m') hloop
    rwa [mapPath_append, mapPath_revPath] at h
  have hrev :=
    htpy_revPath_append hQ
  have step1 :=
    Htpy.append_congr hP (isPath_append_iff.mpr ⟨f.onV a, hQrev, hQ⟩) (Htpy.refl _) hrev
  have step2 :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨f.onV b, hP, hQrev⟩) hQ h0 (Htpy.refl _)
  grind [List.append_assoc, step1.symm.trans]

variable (f : Hom D Y) (hconn : IsConnected D) (d₀ : D.V)

/-- A chosen edge path from the base vertex. -/
def cPath (v : D.V) : List (D.E × Bool) := (hconn d₀ v).choose

theorem cPath_isPath v : IsPath D.src D.tgt (cPath hconn d₀ v) d₀ v :=
  (hconn d₀ v).choose_spec

/-- The image of a path issued from `d₀`, as a path of `Y` issued from `f d₀`. -/
def pathFromMap {v} {m} (hm : IsPath D.src D.tgt m d₀ v) :
    PathFrom Y (f.onV d₀) :=
  ⟨mapPath f m, by
    have h := isPath_mapPath f hm
    rw [endpt_eq_of_isPath h]
    exact h⟩

/-- **The lift of a `π₁`-trivial map to the universal cover, on vertices**: send `v` to the
class of the image of any path from `d₀` to `v`. -/
def liftV (v : D.V) : UV Y (f.onV d₀) :=
  UV.mk (pathFromMap f d₀ (cPath_isPath hconn d₀ v))

variable {f d₀}

theorem liftV_eq (htriv : Pi1Trivial f) {v : D.V} {m : List (D.E × Bool)}
    (hm : IsPath D.src D.tgt m d₀ v) :
    liftV f hconn d₀ v = UV.mk (pathFromMap f d₀ hm) := by
  refine UV.sound ?_
  show Htpy Y (f.onV d₀) (endpt Y (f.onV d₀) (mapPath f (cPath hconn d₀ v)))
    (mapPath f (cPath hconn d₀ v)) (mapPath f m)
  rw [endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))]
  exact htpy_mapPath_of_pi1Trivial htriv (cPath_isPath hconn d₀ v) hm

@[simp] theorem endV_liftV v : endV (liftV f hconn d₀ v) = f.onV v :=
  endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))


/-- Extending the lift along an oriented edge. -/
theorem liftV_extend (htriv : Pi1Trivial f) eb :
    liftV f hconn d₀ (germTgt D.src D.tgt eb)
      = extend (f.onE eb.1, eb.2) (liftV f hconn d₀ (germSrc D.src D.tgt eb)) := by
  set v := germSrc D.src D.tgt eb with hv
  have hm := cPath_isPath hconn d₀ v
  have hstep :=
    isPath_append_iff.mpr ⟨v, hm, isPath_single eb⟩
  rw [liftV_eq hconn htriv hstep, liftV_eq hconn htriv hm, extend_mk]
  refine congrArg UV.mk (Subtype.ext ?_)
  have hend : endpt Y (f.onV d₀) (mapPath f (cPath hconn d₀ v))
      = germSrc Y.src Y.tgt (f.onE eb.1, eb.2) := by
    rw [endpt_eq_of_isPath (isPath_mapPath f hm), germSrc_onE f eb]
  grind [extendP_pos, mapPath, pathFromMap]

variable (f d₀)

/-- The lift of a `π₁`-trivial map to the universal cover, on edges. -/
def liftE (e : D.E) : UE Y (f.onV d₀) :=
  ⟨(liftV f hconn d₀ (D.src e), f.onE e), by rw [endV_liftV, f.src_onE]⟩

/-- The lift of a `π₁`-trivial map to the universal cover, on two-cells. -/
def liftF (g : D.F) : UF Y (f.onV d₀) :=
  ⟨(liftV f hconn d₀ (D.base g), f.onF g), by rw [endV_liftV, f.base_onF]⟩

variable {f d₀}

theorem uTgt_liftE (htriv : Pi1Trivial f) e :
    uTgt (liftE f hconn d₀ e) = liftV f hconn d₀ (D.tgt e) :=
  (liftV_extend hconn htriv (e, true)).symm

/-- The lift sends edge paths to edge paths of the universal cover. -/
theorem isPath_map_liftE (htriv : Pi1Trivial f) :
    ∀ (m : List (D.E × Bool)) (a b : D.V), IsPath D.src D.tgt m a b →
      IsPath (uCover Y (f.onV d₀)).src (uCover Y (f.onV d₀)).tgt
        (m.map fun eb => (liftE f hconn d₀ eb.1, eb.2))
        (liftV f hconn d₀ a) (liftV f hconn d₀ b) := by
  intro m
  induction m with
  | nil => tauto
  | cons eb t ih =>
      intro a b hab
      obtain ⟨ha, hrest⟩ := hab
      refine ⟨?_, ?_⟩
      · obtain ⟨e, s⟩ := eb
        cases s with
        | true => rw [ha]; rfl
        | false =>
            show liftV f hconn d₀ a = uTgt (liftE f hconn d₀ e)
            rw [uTgt_liftE hconn htriv, ha]
            rfl
      · have hgerm : germTgt (uCover Y (f.onV d₀)).src (uCover Y (f.onV d₀)).tgt
            (liftE f hconn d₀ eb.1, eb.2) = liftV f hconn d₀ (germTgt D.src D.tgt eb) := by
          obtain ⟨e, s⟩ := eb
          cases s with
          | true => exact uTgt_liftE hconn htriv e
          | false => rfl
        rw [hgerm]
        exact ih _ b hrest

/-- **The lifting criterion.**  A cellular map of a connected complex which kills `π₁` lifts
to the universal cover of its target. -/
def liftHom (htriv : Pi1Trivial f) : Hom D (uCover Y (f.onV d₀)) where
  onV := liftV f hconn d₀
  onE := liftE f hconn d₀
  onF := liftF f hconn d₀
  src_onE := fun _ => rfl
  tgt_onE := fun e => uTgt_liftE hconn htriv e
  base_onF := fun _ => rfl
  att_onF := fun g => by
    have hbase : endV (liftV f hconn d₀ (D.base g)) = Y.base (f.onF g) := by
      rw [endV_liftV, f.base_onF]
    have hpath : IsPath (uCover Y (f.onV d₀)).src (uCover Y (f.onV d₀)).tgt
        ((D.att g).map fun eb => (liftE f hconn d₀ eb.1, eb.2))
        (liftV f hconn d₀ (D.base g)) (liftV f hconn d₀ (D.base g)) :=
      isPath_map_liftE hconn htriv (D.att g) _ _ (D.att_isLoop g)
    have hproj : mapPath (univProj Y (f.onV d₀))
        ((D.att g).map fun eb => (liftE f hconn d₀ eb.1, eb.2)) = Y.att (f.onF g) := by
      rw [f.att_onF g]
      simp [mapPath, List.map_map, Function.comp_def, univProj, liftE]
    have := eq_uLiftPath_of_isPath _ _ _ hpath
    rw [hproj] at this
    exact this.symm

theorem univProj_liftHom_onV htriv v :
    (univProj Y (f.onV d₀)).onV ((liftHom hconn htriv).onV v) = f.onV v := endV_liftV hconn v



theorem liftHom_base htriv :
    (liftHom hconn htriv).onV d₀ = UV.base Y (f.onV d₀) := (fun hconn htriv => liftV_eq hconn htriv (m := []) rfl) hconn htriv

end Lift

/-! ### Maps that are zero on `π₂` -/

variable {D K Y : Complex2.{u}}

/-- Composing on the left preserves the triviality of the induced map on `π₁`. -/
theorem Pi1Trivial.comp_left {X Z W : Complex2.{u}} {h : Hom X Z} (g : Hom Z W)
    (hh : Pi1Trivial h) : Pi1Trivial (g.comp h) := by
  intro a m hm
  have := mapPath_htpy g (hh a m hm)
  rwa [mapPath_comp, mapPath_nil] at this

/-- **A map of a complex with a connected acyclic cover which kills `π₁` upstairs is zero on
`π₂`.**  This is step 3 of the proof of Proposition 3.11: the composite `D → K → Y` lifts to
the universal cover of `Y`, so the lift `K̃ → Ỹ` factors through the acyclic complex `D`,
where every two-cycle vanishes. -/
theorem zeroPi2_of_pi1Trivial_comp {p : Hom D K} (hcov : IsCovering p) (hD : IsAcyclic D)
    (hconnD : IsConnected D) (hconnY : IsConnected Y) (f : Hom K Y)
    (htriv : Pi1Trivial (f.comp p)) : ZeroPi2 f := by
  intro x₀ c hc
  obtain ⟨d₀, hd⟩ := hcov.surjV x₀
  subst hd
  set F := coverHom hcov rfl
  set psi : Hom D (uCover Y (f.onV (p.onV d₀))) := liftHom hconnD htriv with hpsi
  set A :=
    univLift K f (p.onV d₀)
  set B := psi.comp F
  have hq : IsCovering (univProj Y (f.onV (p.onV d₀))) := isCovering_univProj hconnY
  have hqE : ∀ e, (univProj Y (f.onV (p.onV d₀))).onE (A.onE e)
      = (univProj Y (f.onV (p.onV d₀))).onE (B.onE e) := by
    intro e
    show f.onE e.1.2 = f.onE (p.onE (coverE hcov rfl e))
    rw [onE_coverE hcov rfl e]
  have hqF : ∀ g, (univProj Y (f.onV (p.onV d₀))).onF (A.onF g)
      = (univProj Y (f.onV (p.onV d₀))).onF (B.onF g) := by
    intro g
    show f.onF g.1.2 = f.onF (p.onF (coverF hcov rfl g))
    rw [onF_coverF hcov rfl g]
  have hbase : A.onV (UV.base K (p.onV d₀)) = B.onV (UV.base K (p.onV d₀)) := by
    have hFbase : F.onV (UV.base K (p.onV d₀)) = d₀ := coverV_base hcov rfl
    show UV.mk (mapPathFrom (p.onV d₀) f ⟨[], rfl⟩) = psi.onV (F.onV (UV.base K (p.onV d₀)))
    rw [hFbase, hpsi, liftHom_base hconnD htriv]
    rfl
  have hV := lift_onV_eq hq isConnected_univCover hqE hbase
  have hFeq := lift_onF_eq hq hqF hV
  have hcycle : bdry2 D (chain2 F c) = 0 := by
    rw [bdry2_chain2 F c]
    have h : bdry2 (uCover K (p.onV d₀)) c = 0 := hc
    rw [h, map_zero]
  have hzero : chain2 F c = 0 := hD.h2 (by rw [hcycle, map_zero])
  have hcomp : chain2 A c = chain2 psi (chain2 F c) := by
    show Finsupp.mapDomain A.onF c = Finsupp.mapDomain psi.onF (Finsupp.mapDomain F.onF c)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun m => Finsupp.mapDomain m c) (funext hFeq)
  simp_all

/-! ### Maps out of an acyclic complex -/

/-! ### The inclusion of the base into the cellular pushout -/

variable {L : Complex2.{u}}

/-- **The inclusion `K ⊆ K ∪_p L` is zero on `π₂`.**  Here `p : D → K` is a connected acyclic
covering, `D ⊆ L` with `π₁(D)` dying in `L`, and `L` is connected. -/
theorem zeroPi2_pushoutInl {p : Hom D K} (i : Hom D L) (hiV : Function.Injective i.onV)
    (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (hcov : IsCovering p)
    (hD : IsAcyclic D) (hconnD : IsConnected D) (hconnK : IsConnected K)
    (hconnL : IsConnected L) (hpi1 : Pi1Trivial i) :
    ZeroPi2 (pushoutInl p i hiV hiE) := by
  intro x₀ c hc
  obtain ⟨d₀, -⟩ := hcov.surjV x₀
  have hconnE :=
    isConnected_pushoutComplex p i hiV hiE hconnK hconnL d₀
  have hcomm :=
    (pushout_comm p i hiV hiE hiF).symm
  have htriv : Pi1Trivial ((pushoutInl p i hiV hiE).comp p) := by
    rw [hcomm]
    exact Pi1Trivial.comp_left _ hpi1
  exact zeroPi2_of_pi1Trivial_comp hcov hD hconnD hconnE _ htriv x₀ c hc

/-! ### The first arrow of the descended chain -/

variable {c : ℕ → Complex2.{u}}

end Comb

namespace Comb


/-! ### Changing the base vertex of the universal cover -/

section Shift

variable {X : Complex2.{u}} {y₀ w₀ : X.V} {q : List (X.E × Bool)}

/-- Prepending a fixed path to a path issued from its endpoint. -/
def shiftP (hq : IsPath X.src X.tgt q y₀ w₀) (p : PathFrom X w₀) : PathFrom X y₀ :=
  ⟨q ++ p.1, by
    have hend : endpt X y₀ (q ++ p.1) = endpt X w₀ p.1 := by grind [endpt_append, endpt_eq_of_isPath]
    rw [hend]
    exact isPath_append_iff.mpr ⟨w₀, hq, p.2⟩⟩

theorem endpt_shiftP (hq : IsPath X.src X.tgt q y₀ w₀) (p : PathFrom X w₀) :
    endpt X y₀ (shiftP hq p).1 = endpt X w₀ p.1 := by
  show endpt X y₀ (q ++ p.1) = endpt X w₀ p.1
  rw [endpt_append, endpt_eq_of_isPath hq]

/-- Changing the base vertex of the universal cover, on vertices. -/
def shiftV (hq : IsPath X.src X.tgt q y₀ w₀) (c : UV X w₀) : UV X y₀ :=
  Quotient.map (shiftP hq) (by
    intro p p' hpp
    show Htpy X y₀ (endpt X y₀ (shiftP hq p).1) (shiftP hq p).1 (shiftP hq p').1
    rw [endpt_shiftP]
    exact Htpy.append_congr hq p.2 (Htpy.refl q) hpp) c


@[simp] theorem endV_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) (c : UV X w₀) :
    endV (shiftV hq c) = endV c := by
  induction c using UV.ind with
  | h p => exact endpt_shiftP hq p

theorem shiftV_base (hq : IsPath X.src X.tgt q y₀ w₀) :
    shiftV hq (UV.base X w₀) = UV.mk ⟨q, by rw [endpt_eq_of_isPath hq]; exact hq⟩ := by
  refine congrArg UV.mk (Subtype.ext ?_)
  exact List.append_nil q

theorem extend_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) (eb : X.E × Bool) (c : UV X w₀) :
    extend eb (shiftV hq c) = shiftV hq (extend eb c) := by
  induction c using UV.ind with
  | h p =>
      have hl : (extendP eb (shiftP hq p)).1 = (shiftP hq (extendP eb p)).1 := by
        by_cases h : endpt X w₀ p.1 = germSrc X.src X.tgt eb
        · have h' : endpt X y₀ (shiftP hq p).1 = germSrc X.src X.tgt eb := by
            rw [endpt_shiftP]; exact h
          rw [extendP_pos h']
          show (q ++ p.1) ++ [eb] = q ++ (extendP eb p).1
          rw [extendP_pos h]
          simp
        · have h' : ¬ endpt X y₀ (shiftP hq p).1 = germSrc X.src X.tgt eb := by
            rw [endpt_shiftP]; exact h
          rw [extendP_neg h']
          show (shiftP hq p).1 = q ++ (extendP eb p).1
          rw [extendP_neg h]
          rfl
      refine Quotient.sound ?_
      show Htpy X y₀ (endpt X y₀ (extendP eb (shiftP hq p)).1) (extendP eb (shiftP hq p)).1
        (shiftP hq (extendP eb p)).1
      rw [hl]
      exact Htpy.refl _

/-- Changing the base vertex of the universal cover, on edges. -/
def shiftE (hq : IsPath X.src X.tgt q y₀ w₀) (E : UE X w₀) : UE X y₀ :=
  ⟨(shiftV hq E.1.1, E.1.2), by rw [endV_shiftV]; exact E.2⟩

/-- Changing the base vertex of the universal cover, on two-cells. -/
def shiftF (hq : IsPath X.src X.tgt q y₀ w₀) (F : UF X w₀) : UF X y₀ :=
  ⟨(shiftV hq F.1.1, F.1.2), by rw [endV_shiftV]; exact F.2⟩

theorem liftGerm_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) {c : UV X w₀} {eb : X.E × Bool}
    (h : endV c = germSrc X.src X.tgt eb) (h' : endV (shiftV hq c) = germSrc X.src X.tgt eb) :
    liftGerm (shiftV hq c) eb h' = (shiftE hq (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact extend_shiftV hq (e, false) c

theorem uLiftPath_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) :
    ∀ (l : List (X.E × Bool)) (c : UV X w₀) (v : X.V), IsPath X.src X.tgt l (endV c) v →
      uLiftPath l (shiftV hq c) = (uLiftPath l c).map (fun Eb => (shiftE hq Eb.1, Eb.2)) := by
  intro l
  induction l with
  | nil => intro c v _; rfl
  | cons eb t ih =>
      intro c v hl
      have h := hl.1
      have h' : endV (shiftV hq c) = germSrc X.src X.tgt eb := by rw [endV_shiftV]; exact h
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, liftGerm_shiftV hq h h',
        extend_shiftV hq eb c, ih (extend eb c) v (by rw [endV_extend h]; exact hl.2)]

/-- **Change of base vertex of the universal cover.**  A path from `y₀` to `w₀` induces a
cellular map `Ũ(X, w₀) → Ũ(X, y₀)` over `X`; it sends the base vertex to the class of the
path.  For a loop this is the deck transformation attached to its class. -/
def shiftHom (hq : IsPath X.src X.tgt q y₀ w₀) :
    Hom (uCover X w₀) (uCover X y₀) where
  onV := shiftV hq
  onE := shiftE hq
  onF := shiftF hq
  src_onE := fun _ => rfl
  tgt_onE := fun E => extend_shiftV hq (E.1.2, true) E.1.1
  base_onF := fun _ => rfl
  att_onF := by
    intro F
    have hbase : endV F.1.1 = X.base F.1.2 := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    exact uLiftPath_shiftV hq (X.att F.1.2) F.1.1 (X.base F.1.2) hatt



end Shift

/-! ### Spherical classes coming from a subcomplex -/

variable {L L' E E' : Complex2.{u}}

/-- The set of spherical classes of `E` **coming from `L`** along `ι : L → E`: the images of
the two-cycles of the universal cover of `L` under all lifts of `ι` to the universal covers.
Letting the lift vary over all lifts (equivalently, over all copies of `L̃` in `Ẽ`) is what
makes the set closed under the deck group of `Ẽ`. -/
def Pi2FromSub (ι : Hom L E) x₀ : Set ((uCover E x₀).F →₀ ℤ) :=
  {d | ∃ (l₀ : L.V) (φ : Hom (uCover L l₀) (uCover E x₀)),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e, ((φ.onE e).1).2 = ι.onE (e.1.2)) ∧
      (∀ f, ((φ.onF f).1).2 = ι.onF (f.1.2)) ∧
      ∃ z ∈ Pi2 L l₀, d = chain2 φ z}

/-- **The last step of the proof of Proposition 3.11.**  Let `j ∘ ι = ι' ∘ k` be a commuting
square of cellular maps in which the upper arrow `k : L → L'` is zero on `π₂`.  Then `j` kills
every spherical class of `E` which lies in the span of the classes coming from `L`. -/
theorem zeroPi2_chain_of_generated (ι : Hom L E) k (ι' : Hom L' E') j
    (hsq : j.comp ι = ι'.comp k) (hconnE' : IsConnected E') (hzero : ZeroPi2 k) {x₀}
    {c : (uCover E x₀).F →₀ ℤ} (hgen : c ∈ Submodule.span ℤ (Pi2FromSub ι x₀)) :
    chain2 (univLift E j x₀) c = 0 := by
  have hsub : Pi2FromSub ι x₀ ≤ (LinearMap.ker (chain2 (univLift E j x₀)) : Submodule ℤ _) := by
    rintro d ⟨l₀, φ, hφV, hφE, hφF, z, hz, rfl⟩
    show chain2 (univLift E j x₀) (chain2 φ z) = 0
    -- the two maps of universal covers to be compared
    set J := univLift E j x₀
    set A := J.comp φ
    set kappa := univLift L k l₀
    -- the base vertex of `A` and a path representing it
    have hbaseV : endV (A.onV (UV.base L l₀)) = ι'.onV (k.onV l₀) := by
      show endV (univLiftV x₀ j (φ.onV (UV.base L l₀))) = ι'.onV (k.onV l₀)
      rw [endV_univLiftV, hφV]
      exact congrArg (fun h => h.onV l₀) hsq
    obtain ⟨tp, htp⟩ := Quotient.exists_rep (A.onV (UV.base L l₀))
    have hqpath : IsPath E'.src E'.tgt tp.1 (j.onV x₀) (ι'.onV (k.onV l₀)) := by
      have h := tp.2
      have hend : endpt E' (j.onV x₀) tp.1 = ι'.onV (k.onV l₀) := by
        rw [← hbaseV, ← htp]; rfl
      rwa [hend] at h
    -- the second map: the canonical lift of `ι'`, followed by the change of base vertex
    set chi :=
      (shiftHom hqpath).comp (univLift L' ι' (k.onV l₀))
    set B := chi.comp kappa
    -- `A` and `B` are lifts of the same map along the universal covering of `E'`
    have hqcov : IsCovering (univProj E' (j.onV x₀)) := isCovering_univProj hconnE'
    have hE : ∀ e, (univProj E' (j.onV x₀)).onE (A.onE e)
        = (univProj E' (j.onV x₀)).onE (B.onE e) := by
      intro e
      show j.onE ((φ.onE e).1).2 = ι'.onE (k.onE (e.1.2))
      rw [hφE e]
      exact congrArg (fun h => h.onE e.1.2) hsq
    have hF : ∀ f, (univProj E' (j.onV x₀)).onF (A.onF f)
        = (univProj E' (j.onV x₀)).onF (B.onF f) := by
      intro f
      show j.onF ((φ.onF f).1).2 = ι'.onF (k.onF (f.1.2))
      rw [hφF f]
      exact congrArg (fun h => h.onF f.1.2) hsq
    have hbase : A.onV (UV.base L l₀) = B.onV (UV.base L l₀) := by
      show A.onV (UV.base L l₀) = shiftV hqpath ((univLift L' ι' (k.onV l₀)).onV
        (kappa.onV (UV.base L l₀)))
      have hk : kappa.onV (UV.base L l₀) = UV.base L' (k.onV l₀) := rfl
      have hi : (univLift L' ι' (k.onV l₀)).onV (UV.base L' (k.onV l₀))
          = UV.base E' (ι'.onV (k.onV l₀)) := rfl
      rw [hk, hi, shiftV_base]
      exact htp.symm
    have hV := lift_onV_eq hqcov isConnected_univCover hE hbase
    have hFeq := lift_onF_eq hqcov hF hV
    -- the upper arrow kills `z`
    have hkz : chain2 kappa z = 0 := hzero l₀ z hz
    have hAB : chain2 A z = chain2 B z :=
      congrArg (fun m => Finsupp.mapDomain m z) (funext hFeq)
    have hBz : chain2 B z = chain2 chi (chain2 kappa z) := by
      show Finsupp.mapDomain (chi.onF ∘ kappa.onF) z
        = Finsupp.mapDomain chi.onF (Finsupp.mapDomain kappa.onF z)
      rw [← Finsupp.mapDomain_comp]
    have hAz : chain2 (univLift E j x₀) (chain2 φ z) = chain2 A z := by
      show Finsupp.mapDomain J.onF (Finsupp.mapDomain φ.onF z)
        = Finsupp.mapDomain (J.onF ∘ φ.onF) z
      rw [← Finsupp.mapDomain_comp]
    rw [hAz, hAB, hBz, hkz, map_zero]
  exact Submodule.span_le.2 hsub hgen

/-- **The arrows of the descended chain are zero on `π₂` once `π₂` is generated from
upstairs.**  If every spherical class of `E` is a combination of classes coming from `L`, and
the upper arrow `k : L → L'` is zero on `π₂`, then the lower arrow `j : E → E'` is zero on
`π₂`. -/
theorem zeroPi2_of_pi2Generated (ι : Hom L E) k (ι' : Hom L' E') j
    (hsq : j.comp ι = ι'.comp k) (hconnE' : IsConnected E') (hzero : ZeroPi2 k)
    (hgen : ∀ x₀, ∀ c ∈ Pi2 E x₀, c ∈ Submodule.span ℤ (Pi2FromSub ι x₀)) :
    ZeroPi2 j :=
  fun x₀ c hc => zeroPi2_chain_of_generated ι k ι' j hsq hconnE' hzero (hgen x₀ c hc)

/-! ### The arrows of the descended chain -/

section Pushout

variable {D K M : Complex2.{u}}

theorem hom_ext {X Y : Complex2.{u}} : ∀ a b : Hom X Y,
    a.onV = b.onV → a.onE = b.onE → a.onF = b.onF → a = b := by
  rintro ⟨a1, a2, a3, p1, p2, p3, p4⟩ ⟨b1, b2, b3, q1, q2, q3, q4⟩ hV hE hF
  simp_all

/-- The factorization through the pushout restricts to the given map on the term upstairs. -/
theorem pushoutLift_comp_pushoutMap (p : Hom D K) (i : Hom D L) (hiV : Function.Injective i.onV)
    (hiE : Function.Injective i.onE) (hiF : Function.Injective i.onF) (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d))
    (hF : ∀ d, g.onF (i.onF d) = f.onF (p.onF d)) :
    (pushoutLift p i hiV hiE f g hV hE).comp (pushoutMap p i hiV hiE hiF) = g := by
  refine hom_ext _ _ (funext fun v => ?_) (funext fun e => ?_) (funext fun c => ?_)
  · show Sum.elim f.onV (fun w : OffV i => g.onV w.1) (pushV p i v) = g.onV v
    by_cases h : ∃ d, i.onV d = v
    · grind [pushV_of_mem]
    · rw [pushV_of_off p i ⟨v, fun d hd => h ⟨d, hd⟩⟩]
      rfl
  · show Sum.elim f.onE (fun w : OffE i => g.onE w.1) (pushE p i e) = g.onE e
    by_cases h : ∃ d, i.onE d = e
    · grind [pushE_of_mem]
    · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
      rfl
  · show Sum.elim f.onF (fun w : OffF i => g.onF w.1) (pushF p i c) = g.onF c
    by_cases h : ∃ d, i.onF d = c
    · grind [pushF_of_mem]
    · rw [pushF_of_off p i ⟨c, fun d hd => h ⟨d, hd⟩⟩]
      rfl

/-- **The square of Proposition 3.11 commutes**: the map of pushouts induced by `L ⊆ L'`
restricted to `L` is the composite `L → L' → K ∪_p L'`. -/
theorem pushoutFunctor_comm (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
    (hjF : Function.Injective j.onF) (hj'V : Function.Injective j'.onV)
    (hj'E : Function.Injective j'.onE) (hj'F : Function.Injective j'.onF)
    (hkj : k.comp j = j') :
    (pushoutFunctor p j j' k hjV hjE hj'V hj'E hj'F hkj).comp (pushoutMap p j hjV hjE hjF)
      = (pushoutMap p j' hj'V hj'E hj'F).comp k := by
  have hV : ∀ d, ((pushoutMap p j' hj'V hj'E hj'F).comp k).onV (j.onV d)
      = (pushoutInl p j' hj'V hj'E).onV (p.onV d) := by
    intro d
    show pushV p j' (k.onV (j.onV d)) = Sum.inl (p.onV d)
    rw [show k.onV (j.onV d) = j'.onV d from congrFun (congrArg Hom.onV hkj) d,
      pushV_of_mem p hj'V]
  have hE : ∀ d, ((pushoutMap p j' hj'V hj'E hj'F).comp k).onE (j.onE d)
      = (pushoutInl p j' hj'V hj'E).onE (p.onE d) := by
    intro d
    show pushE p j' (k.onE (j.onE d)) = Sum.inl (p.onE d)
    rw [show k.onE (j.onE d) = j'.onE d from congrFun (congrArg Hom.onE hkj) d,
      pushE_of_mem p hj'E]
  have hF : ∀ d, ((pushoutMap p j' hj'V hj'E hj'F).comp k).onF (j.onF d)
      = (pushoutInl p j' hj'V hj'E).onF (p.onF d) := by
    intro d
    show pushF p j' (k.onF (j.onF d)) = Sum.inl (p.onF d)
    rw [show k.onF (j.onF d) = j'.onF d from congrFun (congrArg Hom.onF hkj) d,
      pushF_of_mem p hj'F]
  exact pushoutLift_comp_pushoutMap p j hjV hjE hjF _ _ hV hE hF

end Pushout

end Comb

namespace Comb


/-! ### Chains with explicit inclusions -/

/-- The inclusion of the first term of a chain into its `i`-th term. -/
def inclFrom (c : ℕ → Complex2.{u}) (inc : ∀ i, Hom (c i) (c (i + 1))) :
    ∀ i, Hom (c 0) (c i)
  | 0 => Hom.id (c 0)
  | i + 1 => (inc i).comp (inclFrom c inc i)

namespace RelChainW

variable (K : Complex2.{u})

section Functor

variable {L L' : Complex2.{u}} {D' : Complex2.{u}} (q : Hom D' K) (j : Hom D' L) (j' : Hom D' L')
  (k : Hom L L') (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
  (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
  (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j')

include hkj in
theorem pushoutFunctor_injV (hkV : Function.Injective k.onV) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onV := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a, F.onV (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w, F.onV (Sum.inr w) = Sum.inr ⟨k.onV w.1, off_map_V hkV hkj w⟩ :=
    fun w => pushV_of_off q j' ⟨k.onV w.1, off_map_V hkV hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkV (congrArg Subtype.val (Sum.inr_injective h))))

include hkj in
theorem pushoutFunctor_injE (hkE : Function.Injective k.onE) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onE := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a, F.onE (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w, F.onE (Sum.inr w) = Sum.inr ⟨k.onE w.1, off_map_E hkE hkj w⟩ :=
    fun w => pushE_of_off q j' ⟨k.onE w.1, off_map_E hkE hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkE (congrArg Subtype.val (Sum.inr_injective h))))

include hkj in
theorem pushoutFunctor_injF (hkF : Function.Injective k.onF) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onF := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a, F.onF (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w, F.onF (Sum.inr w) = Sum.inr ⟨k.onF w.1, off_map_F hkF hkj w⟩ :=
    fun w => pushF_of_off q j' ⟨k.onF w.1, off_map_F hkF hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkF (congrArg Subtype.val (Sum.inr_injective h))))

end Functor
end RelChainW

/-! ### Non-vacuity: the constant chain -/

/-! ### Assembling Theorem A -/

end Comb

namespace Comb


variable {I J : Type u} [DecidableEq I]
variable (r : J → FreeGroup I)

/-! ### Acyclicity of the presentation complex, read off the exponent-sum matrix -/

theorem bdry2_presComplex_eq_expCol :
    bdry2 (presComplex r) = Finsupp.linearCombination ℤ (expCol r) := by
  refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
  show bdry2 (presComplex r) (Finsupp.single j (1 : ℤ))
    = Finsupp.linearCombination ℤ (expCol r) (Finsupp.single j (1 : ℤ))
  rw [bdry2_pres_single, Finsupp.linearCombination_single, one_smul, expCol_eq_expVec]
  rfl

/-! ### The hypotheses are satisfiable -/

end Comb

namespace Comb


/-! ### Maps out of a simply connected complex -/

/-- A cellular map out of a simply connected complex kills `π₁`. -/
theorem pi1Trivial_of_simplyConnected {X Y : Complex2.{u}} (hX : SimplyConnected X)
    (h : Hom X Y) : Pi1Trivial h := by
  intro a p hp
  simpa using mapPath_htpy h (hX a p hp)

/-! ### Lifting a cellular map to the universal covers, with a prescribed base image -/

section Lifts

variable {L E : Complex2.{u}}

/-- **Every copy of `L̃` inside `Ẽ` is available.**  Given a cellular map `ι : L → E`, a
vertex `l₀` of `L` and a vertex `c` of the universal cover of `E` lying over `ι l₀`, there is
a lift of `ι` to the universal covers taking the base vertex of `L̃(l₀)` to `c`.  (The
universal cover of `L` is simply connected, so the composite `L̃ → L → E` lifts; a change of
base vertex moves the image of the base point to `c`.) -/
theorem exists_lift_univCover (ι : Hom L E) {x₀ : E.V} (l₀ : L.V) (c : UV E x₀)
    (hc : endV c = ι.onV l₀) :
    ∃ φ : Hom (uCover L l₀) (uCover E x₀),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e, ((φ.onE e).1).2 = ι.onE (e.1.2)) ∧
      (∀ f, ((φ.onF f).1).2 = ι.onF (f.1.2)) ∧
      φ.onV (UV.base L l₀) = c := by
  classical
  set f := ι.comp (univProj L l₀)
  have htriv := pi1Trivial_of_simplyConnected simplyConnected_univCover f
  set psi :=
    liftHom (f := f) (d₀ := UV.base L l₀) isConnected_univCover htriv
  -- a path representing `c`
  obtain ⟨tp, htp⟩ := Quotient.exists_rep c
  have hend : endpt E x₀ tp.1 = ι.onV l₀ := by rw [← hc, ← htp]; rfl
  have hq : IsPath E.src E.tgt tp.1 x₀ (ι.onV l₀) := by grind
  refine ⟨(shiftHom hq).comp psi, ?_, ?_, ?_, ?_⟩
  · intro v
    show endV (shiftV hq (psi.onV v)) = ι.onV (endV v)
    rw [endV_shiftV]
    exact univProj_liftHom_onV (f := f) (d₀ := UV.base L l₀) isConnected_univCover htriv v
  · tauto
  · tauto
  · show shiftV hq (psi.onV (UV.base L l₀)) = c
    have h1 : psi.onV (UV.base L l₀) = UV.base E (ι.onV l₀) :=
      liftHom_base (f := f) (d₀ := UV.base L l₀) isConnected_univCover htriv
    rw [h1, shiftV_base, ← htp]
    exact congrArg UV.mk (Subtype.ext rfl)

/-! ### The degree-two chains coming from the copies -/

end Lifts

/-! ### Coverings are onto on cells -/


/-! ### The map `L → K ∪_p L` of Proposition 3.11 is onto on cells -/

section Pushout

variable {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

end Pushout

end Comb

end FiniteChains

/-! Exact Fox expansion for a word of actual lifted loops. This is an
identity of edge chains, not merely of homology classes. Unverified source. -/

namespace FiniteChains.Comb
variable {X : Complex2.{u}} {a : X.V} {I : Type u}
  (N : Subgroup (FreeGroup I)) [N.Normal]
  (p : I → Loop X a) (ψ : (FreeGroup I ⧸ N) →* Pi1 X a)
  (hψ : ∀ i, ψ (qof N i) = Pi1.mk (p i))

def loopCoefficientVertex (g : FreeGroup I ⧸ N) : UV X a :=
  deckV (ψ g) (UV.base X a)

theorem loopCoefficientVertex_end g :
    endV (loopCoefficientVertex N ψ g) = a := by
  rw [loopCoefficientVertex, endV_deckV, endV_base]

include hψ in
theorem extendList_loopCoefficientVertex i g :
    extendList (p i).1 (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * qof N i) := by
  rw [loopCoefficientVertex, extendList_deckV, ← deckV_loop_base, ← hψ,
    ← deckV_mul, ← map_mul]
  rfl

include hψ in
theorem extendList_rev_loopCoefficientVertex i g :
    extendList (revPath (p i).1) (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * (qof N i)⁻¹) := by
  rw [loopCoefficientVertex, extendList_deckV, ← deckV_loop_base (⟨revPath (p i).1, isPath_revPath (p i).2⟩ : Loop X a)]
  change deckV (ψ g) (deckV ((Pi1.mk (p i))⁻¹) (UV.base X a)) = _
  rw [← hψ, ← map_inv, ← deckV_mul, ← map_mul]
  rfl

include hψ in
theorem lifted_loop_reverse_chain i g :
    pathChain (uLiftPath (revPath (p i).1) (loopCoefficientVertex N ψ g)) =
      -pathChain (uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) := by
  have hp : IsPath X.src X.tgt (p i).1
      (endV (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) a := by
    rw [loopCoefficientVertex_end]
    exact (p i).2
  have hl := isPath_uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹)) a hp
  have hcancel : (g * (qof N i)⁻¹) * qof N i = g := by group
  rw [extendList_loopCoefficientVertex N p ψ hψ, hcancel] at hl
  have hr := eq_uLiftPath_of_isPath _ _ _ (isPath_revPath hl)
  have hproj : mapPath (univProj X a)
      (uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) = (p i).1 :=
    map_uLiftPath (p i).1 _ a hp
  rw [mapPath_revPath, hproj] at hr
  rw [← hr, pathChain_revPath]

def loopCoefficientChainMap : ((FreeGroup I ⧸ N) × I →₀ ℤ) →ₗ[ℤ] (UE X a →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x =>
    pathChain (uLiftPath (p x.2).1 (loopCoefficientVertex N ψ x.1)))

include hψ in
/-- Replace each formal generator edge by its actual lifted loop. Negative
letters contribute the reverse path at the preceding sheet, exactly as Fox
differentiation requires. -/
theorem loopCoefficientChainMap_liftPath l g :
    loopCoefficientChainMap N p ψ (pathChain (liftPath (Nsub := N) l g)) =
      pathChain (uLiftPath (wordPath p l) (loopCoefficientVertex N ψ g)) := by
  induction l generalizing g with
  | nil => rfl
  | cons ib l ih =>
      obtain ⟨i, b⟩ := ib
      cases b with
      | true =>
          have hp : IsPath X.src X.tgt (p i).1 (endV (loopCoefficientVertex N ψ g)) a := by grind [loopCoefficientVertex_end]
          rw [liftPath_cons_true, pathChain_cons, wordPath_cons, germLoopPath_pos,
            uLiftPath_append _ _ _ a hp, pathChain_append,
            extendList_loopCoefficientVertex N p ψ hψ, map_add, ih]
          simp [↓reduceIte, loopCoefficientChainMap,
            Finsupp.linearCombination_single, one_smul]
      | false =>
          have hp : IsPath X.src X.tgt (revPath (p i).1)
              (endV (loopCoefficientVertex N ψ g)) a := by
            rw [loopCoefficientVertex_end]
            exact isPath_revPath (p i).2
          rw [liftPath_cons_false, pathChain_cons, wordPath_cons, germLoopPath_neg,
            uLiftPath_append _ _ _ a hp, pathChain_append,
            extendList_rev_loopCoefficientVertex N p ψ hψ, map_add, ih,
            lifted_loop_reverse_chain N p ψ hψ]
          simp [Bool.false_eq_true, ↓reduceIte, map_neg,
            loopCoefficientChainMap, Finsupp.linearCombination_single, one_smul]

variable [Fintype I] [DecidableEq I]

include hψ in
/-- The full coefficient vector is the projected Fox gradient of the word;
the result keeps each individual translated generator-loop chain. -/
theorem lifted_wordPath_fox l :
    pathChain (uLiftPath (wordPath p l) (UV.base X a)) =
      loopCoefficientChainMap N p ψ
        ((coords N I).symm (fun i => proj N (fox i (FreeGroup.mk l)))) := by
  have hcoords : coords N I (pathChain (liftPath (Nsub := N) l 1)) =
      fun i => proj N (fox i (FreeGroup.mk l)) := by
    simpa [show (MonoidAlgebra.single (1 : FreeGroup I ⧸ N) (1 : ℤ)) = 1 from rfl,
      one_mul] using coords_pathChain_liftPath (Nsub := N) l (1 : FreeGroup I ⧸ N)
  grind [LinearEquiv.symm_apply_apply, loopCoefficientChainMap_liftPath, loopCoefficientVertex, deckV_one]

end FiniteChains.Comb

/-! Genuine copies of the acyclic cover inside the universal cover of
K∪D L, with explicit supported H1 fillings and H2 vanishing. The same
statements hold after every actual deck translation. Unverified source. -/



namespace FiniteChains.Comb

section EmbeddedHomology
variable {D X : Complex2.{u}} (f : Hom D X)
  (hV : Function.Injective f.onV) (hE : Function.Injective f.onE)
  (hF : Function.Injective f.onF) (hD : IsAcyclic D)

include hV hE hD in
theorem embedded_one_cycle_filling (z : X.E →₀ ℤ)
    (hs : ∀ e ∉ Set.range f.onE, z e = 0) (hz : bdry1 X z = 0) :
    ∃ y, (∀ g ∉ Set.range f.onF, y g = 0) ∧ bdry2 X y = z := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onE hE z).mpr hs
  change bdry1 X (chain1 f c) = 0 at hz
  have hc : bdry1 D c = 0 := by
    apply Finsupp.mapDomain_injective hV
    change chain0 f (bdry1 D c) = Finsupp.mapDomain f.onV 0
    rw [← bdry1_chain1, hz]
    rfl
  obtain ⟨d, hd⟩ := hD.h1 c hc
  refine ⟨chain2 f d, ?_, ?_⟩
  · intro g hg
    exact Finsupp.mapDomain_notin_range d g hg
  · rw [bdry2_chain2, hd]
    rfl

include hE hF hD in
theorem embedded_two_cycle_zero (z : X.F →₀ ℤ)
    (hs : ∀ e ∉ Set.range f.onF, z e = 0) (hz : bdry2 X z = 0) : z = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onF hF z).mpr hs
  change bdry2 X (chain2 f c) = 0 at hz
  have hc : bdry2 D c = 0 := by
    apply Finsupp.mapDomain_injective hE
    change chain1 f (bdry2 D c) = Finsupp.mapDomain f.onE 0
    rw [← bdry2_chain2, hz]
    rfl
  have hc0 := hD.h2 (hc.trans (map_zero _).symm)
  simp_all
end EmbeddedHomology

namespace PushoutOldCover
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

def oldMap : Hom D (pushoutComplex p i hiV hiE) := (pushoutInl p i hiV hiE).comp p


def oldLift : Hom D (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :=
  liftHom (f := oldMap p i hiV hiE) (d₀ := d₀) hconn
    ((by
       change Pi1Trivial ((pushoutInl p i hiV hiE).comp p)
       rw [← pushout_comm p i hiV hiE hiF]
       exact Pi1Trivial.comp_left _ ht))

theorem oldLift_read d :
    EdgeLabels.vertexRead (PushoutSheets.labels p hp a hr i hiV hiE)
      (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) (Sum.inl (p.onV d₀))
      ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) =
      (RegularCoverLabels.sheet p hp a hr d₀)⁻¹ * RegularCoverLabels.sheet p hp a hr d := by
  change EdgeLabels.read (PushoutSheets.labels p hp a hr i hiV hiE)
    (mapPath (oldMap p i hiV hiE) (cPath hconn d₀ d)) = _
  rw [oldMap, ← mapPath_comp, EdgeLabels.read_mapPath]
  exact RegularCoverLabels.read_projected_path p hp a hr he (cPath_isPath hconn d₀ d)

include hp hr he in
theorem oldLift_injective_V : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onV := by
  intro d e h
  have hv : p.onV d = p.onV e := by
    have h' := congrArg endV h
    erw [endV_liftV, endV_liftV] at h'
    exact Sum.inl.inj h'
  have hs := congrArg (EdgeLabels.vertexRead (PushoutSheets.labels p hp a hr i hiV hiE)
    (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) (Sum.inl (p.onV d₀))) h
  rw [oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht d,
    oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht e] at hs
  exact RegularCoverLabels.sheet_fibre_injective p hp a hr hv (mul_left_cancel hs)

include hp hr he in
theorem oldLift_injective_E : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onE := by
  intro e f h
  have hs := oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e => e.val.1) h)
  have hp' := Sum.inl.inj
    (congrArg (fun e => e.val.2) h)
  have hg := liftGerm_unique hp (x := (e, true)) (y := (f, true)) rfl hs.symm
    (congrArg (fun e => (e, true)) hp')
  simp_all

include hp hr he in
theorem oldLift_injective_F : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onF := by
  intro e f h
  have hs := oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e => e.val.1) h)
  have hp' := Sum.inl.inj
    (congrArg (fun e => e.val.2) h)
  apply hp.cell.1
  exact Subtype.ext (Prod.ext hp' hs)

def translatedOldLift (g : Pi1 (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :
    Hom D (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :=
  ((univDeck _ _).cellHom g).comp (oldLift p i hiV hiE hiF hconn d₀ ht)

include hp hr he in
theorem translatedOldLift_injective_E g :
    Function.Injective (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onE := by
  intro x y h
  apply oldLift_injective_E p hp a hr he i hiV hiE hiF hconn d₀ ht
  have h' := congrArg ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulE g⁻¹) h
  change (univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulE g⁻¹
      ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulE g
        ((oldLift p i hiV hiE hiF hconn d₀ ht).onE x)) =
    (univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulE g⁻¹
      ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulE g
        ((oldLift p i hiV hiE hiF hconn d₀ ht).onE y)) at h'
  simpa only [← DeckAction.mul_smulE, inv_mul_cancel, DeckAction.one_smulE] using h'

include hp hr he in
theorem translatedOldLift_injective_F g :
    Function.Injective (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF := by
  intro x y h
  apply oldLift_injective_F p hp a hr he i hiV hiE hiF hconn d₀ ht
  have h' := congrArg ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulF g⁻¹) h
  change (univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulF g⁻¹
      ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulF g
        ((oldLift p i hiV hiE hiF hconn d₀ ht).onF x)) =
    (univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulF g⁻¹
      ((univDeck (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).smulF g
        ((oldLift p i hiV hiE hiF hconn d₀ ht).onF y)) at h'
  simpa only [← DeckAction.mul_smulF, inv_mul_cancel, DeckAction.one_smulF] using h'

end PushoutOldCover
end FiniteChains.Comb

/-! Homology of the actual union of embedded acyclic copies.  Copies may
have many different names, but copies meeting at a vertex have identical
cell images.  Finite-support label filters give global H1 fillings and H2
vanishing without assuming a decomposition of cycles. Unverified source. -/

namespace FiniteChains.Comb.AcyclicCopies
variable {D X : Complex2.{u}} {G : Type v} (φ : G → Hom D X)
  (hV : ∀ g, Function.Injective (φ g).onV)
  (hE : ∀ g, Function.Injective (φ g).onE)
  (hF : ∀ g, Function.Injective (φ g).onF)
  (hD : IsAcyclic D)
  (hmeet : ∀ g h d e, (φ g).onV d = (φ h).onV e →
    Set.range (φ g).onV = Set.range (φ h).onV ∧
    Set.range (φ g).onE = Set.range (φ h).onE ∧
    Set.range (φ g).onF = Set.range (φ h).onF)

def vertexSet (g : G) : Set X.V := Set.range (φ g).onV
def oldEdge (e : X.E) : Prop := ∃ g, e ∈ Set.range (φ g).onE
def oldFace (f : X.F) : Prop := ∃ g, f ∈ Set.range (φ g).onF

/-- A component label is the literal vertex set of its copy.  This removes
duplicate names for copies without choosing representatives. -/
def label (v : X.V) : Set X.V :=
  {w | ∃ g, v ∈ vertexSet φ g ∧ w ∈ vertexSet φ g}

include hmeet in
theorem label_on_vertex g d :
    label φ ((φ g).onV d) = vertexSet φ g := by
  ext w
  constructor
  · rintro ⟨h, ⟨e, he⟩, hw⟩
    have hv := (hmeet g h d e he.symm).1
    change w ∈ Set.range (φ g).onV
    rw [hv]
    exact hw
  · intro hw
    exact ⟨g, ⟨d, rfl⟩, hw⟩

include hmeet in
theorem label_on_edge g e :
    label φ (X.src ((φ g).onE e)) = vertexSet φ g := by
  rw [(φ g).src_onE]
  exact label_on_vertex φ hmeet g (D.src e)

include hmeet in
theorem label_on_face g f :
    label φ (X.base ((φ g).onF f)) = vertexSet φ g := by
  rw [(φ g).base_onF]
  exact label_on_vertex φ hmeet g (D.base f)

include hmeet in
theorem edge_range_of_label g e (he : oldEdge φ e)
    (hl : label φ (X.src e) = vertexSet φ g) : e ∈ Set.range (φ g).onE := by
  obtain ⟨h, d, rfl⟩ := he
  have hv :=
    (label_on_edge φ hmeet h d).symm.trans hl
  have hm : (φ h).onV (D.src d) ∈ vertexSet φ g := by
    rw [← hv]
    exact ⟨D.src d, rfl⟩
  obtain ⟨v, hvg⟩ := hm
  grind

include hmeet in
theorem face_range_of_label g f (hf : oldFace φ f)
    (hl : label φ (X.base f) = vertexSet φ g) : f ∈ Set.range (φ g).onF := by
  obtain ⟨h, d, rfl⟩ := hf
  have hv :=
    (label_on_face φ hmeet h d).symm.trans hl
  have hm : (φ h).onV (D.base d) ∈ vertexSet φ g := by
    rw [← hv]
    exact ⟨D.base d, rfl⟩
  obtain ⟨v, hvg⟩ := hm
  grind

include hmeet in
theorem boundary1_label e (he : oldEdge φ e) v
    (hv : bdry1 X (Finsupp.single e 1) v ≠ 0) :
    label φ v = label φ (X.src e) := by
  obtain ⟨g, d, rfl⟩ := he
  by_cases ht : v = X.tgt ((φ g).onE d)
  · rw [ht, (φ g).tgt_onE, label_on_vertex φ hmeet,
      label_on_edge φ hmeet]
  · by_cases hs : v = X.src ((φ g).onE d)
    · rw [hs]
    · simp_all

include hmeet in
theorem boundary2_label f (hf : oldFace φ f) e
    (he : bdry2 X (Finsupp.single f 1) e ≠ 0) :
    label φ (X.src e) = label φ (X.base f) := by
  obtain ⟨g, d, rfl⟩ := hf
  have hm : e ∈ Set.range (φ g).onE := by
    by_contra hn
    apply he
    rw [bdry2_single, one_smul, (φ g).att_onF, pathChain_map]
    exact Finsupp.mapDomain_notin_range (pathChain (D.att d)) e hn
  obtain ⟨l, rfl⟩ := hm
  rw [label_on_edge φ hmeet, label_on_face φ hmeet]

include hmeet in
theorem boundary1_filter (c : X.E →₀ ℤ)
    (hc : ∀ e ∈ c.support, oldEdge φ e) s :
    bdry1 X (c.filter (fun e => label φ (X.src e) = s)) =
      (bdry1 X c).filter (fun v => label φ v = s) :=
  supported_label_boundary (bdry1 X) (fun e => label φ (X.src e)) (label φ)
    (oldEdge φ) (boundary1_label φ hmeet) c hc s

include hmeet in
theorem boundary2_filter (c : X.F →₀ ℤ)
    (hc : ∀ f ∈ c.support, oldFace φ f) s :
    bdry2 X (c.filter (fun f => label φ (X.base f) = s)) =
      (bdry2 X c).filter (fun e => label φ (X.src e) = s) :=
  supported_label_boundary (bdry2 X) (fun f => label φ (X.base f))
    (fun e => label φ (X.src e)) (oldFace φ) (boundary2_label φ hmeet) c hc s

include hV hE hD hmeet in
/-- The support of every nonzero labelled summand lies in one actual copy. -/
theorem edge_filter_filling (c : X.E →₀ ℤ)
    (hc : ∀ e ∈ c.support, oldEdge φ e) (hz : bdry1 X c = 0)
    s (hs : s ∈ c.support.image (fun e => label φ (X.src e))) :
    ∃ y, (∀ f ∈ y.support, oldFace φ f) ∧
      bdry2 X y = c.filter (fun e => label φ (X.src e) = s) := by
  obtain ⟨e, he, hes⟩ := Finset.mem_image.mp hs
  obtain ⟨g, d, hd⟩ := hc e he
  have hsg : s = vertexSet φ g := by
    rw [← hes, ← hd]
    exact label_on_edge φ hmeet g d
  have hsupp : ∀ e ∉ Set.range (φ g).onE,
      (c.filter (fun e => label φ (X.src e) = s)) e = 0 := by
    intro e hn
    by_cases he : c e = 0
    · simp [Finsupp.filter_apply, he]
    · have hold := hc e (Finsupp.mem_support_iff.mpr he)
      have hl : label φ (X.src e) ≠ s := by
        intro hl
        exact hn (edge_range_of_label φ hmeet g e hold (hl.trans hsg))
      simp [hl]
  have hcycle : bdry1 X (c.filter (fun e => label φ (X.src e) = s)) = 0 := by
    rw [boundary1_filter φ hmeet c hc, hz, Finsupp.filter_zero]
  obtain ⟨y, hy, hb⟩ := embedded_one_cycle_filling (φ g) (hV g) (hE g) hD _ hsupp hcycle
  refine ⟨y, ?_, hb⟩
  intro f hf
  refine ⟨g, ?_⟩
  grind

include hV hE hD hmeet in
/-- Exact H1 filling in the union. The family of copies can be arbitrary;
only the finitely many labels met by the given chain are summed. -/
theorem one_cycle_filling (c : X.E →₀ ℤ)
    (hc : ∀ e ∈ c.support, oldEdge φ e) (hz : bdry1 X c = 0) :
    ∃ y : X.F →₀ ℤ, (∀ f ∈ y.support, oldFace φ f) ∧ bdry2 X y = c := by
  let S := c.support.image (fun e => label φ (X.src e))
  choose y hy hb using fun s : {s : Set X.V // s ∈ S} =>
    edge_filter_filling φ hV hE hD hmeet c hc hz s.1 s.2
  refine ⟨∑ s : {s : Set X.V // s ∈ S}, y s, ?_, ?_⟩
  · intro f hf
    by_contra hn
    have hz' : (∑ s : {s : Set X.V // s ∈ S}, y s) f = 0 := by
      simp
      apply Finset.sum_eq_zero
      intro s _
      by_contra hs
      exact hn (hy s f (Finsupp.mem_support_iff.mpr hs))
    exact (Finsupp.mem_support_iff.mp hf) hz'
  · rw [map_sum]
    simp_rw [hb]
    exact (Finset.sum_coe_sort S (fun s : Set X.V =>
      c.filter (fun e => label φ (X.src e) = s))).trans
        (finsupp_sum_label_filters (fun e => label φ (X.src e)) c)

include hE hF hD hmeet in
/-- H2 vanishes in the same actual union, coefficient by coefficient. -/
theorem two_cycle_zero (c : X.F →₀ ℤ)
    (hc : ∀ f ∈ c.support, oldFace φ f) (hz : bdry2 X c = 0) : c = 0 := by
  ext f
  by_cases hf : c f = 0
  · exact hf
  · obtain ⟨g, d, hd⟩ := hc f (Finsupp.mem_support_iff.mpr hf)
    let c' := c.filter (fun f => label φ (X.base f) = vertexSet φ g)
    have hsupp : ∀ f ∉ Set.range (φ g).onF, c' f = 0 := by
      intro f hn
      by_cases hf : c f = 0
      · grind [Finsupp.filter_apply]
      · have hold := hc f (Finsupp.mem_support_iff.mpr hf)
        have hl : label φ (X.base f) ≠ vertexSet φ g :=
          fun hl => hn (face_range_of_label φ hmeet g f hold hl)
        simp [c', hl]
    have hcycle : bdry2 X c' = 0 := by
      rw [show c' = c.filter (fun f => label φ (X.base f) = vertexSet φ g) from rfl,
        boundary2_filter φ hmeet c hc, hz, Finsupp.filter_zero]
    have hc' := embedded_two_cycle_zero (φ g) (hE g) (hF g) hD c' hsupp hcycle
    have hl : label φ (X.base f) = vertexSet φ g := by grind [label_on_face]
    have hcoeff := congrArg (fun z => z f) hc'
    simpa [c', Finsupp.filter_apply, hl] using hcoeff

end FiniteChains.Comb.AcyclicCopies

/-! The inverse image of an acyclic subcomplex whose fundamental group is
killed has vanishing H1 and H2 in an actual universal cover.  The proof
constructs all its deck translates and decomposes finite-support chains.
Unverified source. -/

namespace FiniteChains.Comb.AcyclicLiftedSubcomplex
variable {D X : Complex2.{u}} (i : Hom D X)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)
  (hX : IsConnected X)

def lift : Hom D (uCover X (i.onV d₀)) := liftHom (f := i) (d₀ := d₀) hconn ht
def copy (g : Pi1 X (i.onV d₀)) : Hom D (uCover X (i.onV d₀)) :=
  ((univDeck X (i.onV d₀)).cellHom g).comp (lift i hconn d₀ ht)

theorem projection_V g d :
    endV ((copy i hconn d₀ ht g).onV d) = i.onV d := by
  change endV (deckV g (liftV i hconn d₀ d)) = _
  simp_all

include hiV in
theorem copy_injective_V g :
    Function.Injective (copy i hconn d₀ ht g).onV := by
  intro d e h
  grind [projection_V]

include hiE in
theorem copy_injective_E g :
    Function.Injective (copy i hconn d₀ ht g).onE := by
  intro d e h
  exact hiE (congrArg (fun e => e.val.2) h)

include hiV hX in
theorem copy_ranges_eq_of_meet g h d e
    (hm : (copy i hconn d₀ ht g).onV d = (copy i hconn d₀ ht h).onV e) :
    Set.range (copy i hconn d₀ ht g).onV = Set.range (copy i hconn d₀ ht h).onV ∧
    Set.range (copy i hconn d₀ ht g).onE = Set.range (copy i hconn d₀ ht h).onE ∧
    Set.range (copy i hconn d₀ ht g).onF = Set.range (copy i hconn d₀ ht h).onF := by
  have hde : d = e := by grind [projection_V]
  subst e
  have hE : ∀ e, (univProj X (i.onV d₀)).onE ((copy i hconn d₀ ht g).onE e) =
      (univProj X (i.onV d₀)).onE ((copy i hconn d₀ ht h).onE e) := fun _ => rfl
  have hF : ∀ f, (univProj X (i.onV d₀)).onF ((copy i hconn d₀ ht g).onF f) =
      (univProj X (i.onV d₀)).onF ((copy i hconn d₀ ht h).onF f) := fun _ => rfl
  have hV := lift_onV_eq (isCovering_univProj (X := X) (x₀ := i.onV d₀) hX) hconn hE hm
  exact ⟨congrArg Set.range (funext hV),
    congrArg Set.range (funext (lift_onE_eq (isCovering_univProj (X := X)
      (x₀ := i.onV d₀) hX) hE hV)),
    congrArg Set.range (funext (lift_onF_eq (isCovering_univProj (X := X)
      (x₀ := i.onV d₀) hX) hF hV))⟩

theorem vertices_covered v d (hv : endV v = i.onV d) :
    ∃ g, (copy i hconn d₀ ht g).onV d = v := by
  have hend : endV ((lift i hconn d₀ ht).onV d) = endV v := by
    rw [hv]
    exact endV_liftV (f := i) (d₀ := d₀) hconn d
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := X) (x₀ := i.onV d₀)).simply_transitive
    ((lift i hconn d₀ ht).onV d) v hend
  exact ⟨g, hg⟩

theorem edges_covered e d (he : e.val.2 = i.onE d) :
    ∃ g, (copy i hconn d₀ ht g).onE d = e := by
  have hv : endV e.val.1 = i.onV (D.src d) := by
    rw [e.property, he, i.src_onE]
  obtain ⟨g, hg⟩ := vertices_covered i hconn d₀ ht e.val.1 (D.src d) hv
  refine ⟨g, Subtype.ext (Prod.ext ?_ he.symm)⟩
  exact ((copy i hconn d₀ ht g).src_onE d).trans hg

include hiV hiE hconn ht hX in
theorem one_cycle_filling (hD : IsAcyclic D) (z : UE X (i.onV d₀) →₀ ℤ)
    (hs : ∀ e ∈ z.support, e.val.2 ∈ Set.range i.onE) (hz : bdry1 (uCover X (i.onV d₀)) z = 0) :
    ∃ y : UF X (i.onV d₀) →₀ ℤ,
      (∀ f ∈ y.support, f.val.2 ∈ Set.range i.onF) ∧ bdry2 (uCover X (i.onV d₀)) y = z := by
  have hs' : ∀ e ∈ z.support, AcyclicCopies.oldEdge (copy i hconn d₀ ht) e := by
    intro e he
    obtain ⟨d, hd⟩ := hs e he
    obtain ⟨g, hg⟩ := edges_covered i hconn d₀ ht e d hd.symm
    exact ⟨g, d, hg⟩
  obtain ⟨y, hy, hb⟩ := AcyclicCopies.one_cycle_filling (copy i hconn d₀ ht)
    (copy_injective_V i hiV hconn d₀ ht) (copy_injective_E i hiE hconn d₀ ht) hD
    (copy_ranges_eq_of_meet i hiV hconn d₀ ht hX) z hs' hz
  refine ⟨y, ?_, hb⟩
  intro f hf
  obtain ⟨g, d, rfl⟩ := hy f hf
  exact ⟨d, rfl⟩

end FiniteChains.Comb.AcyclicLiftedSubcomplex

/-! The actual old copies cover every old cell. Two copies meeting at a
vertex agree after a genuine deck transformation of D, on all cells.
These facts supply the component partition for supported descent chains.
Unverified source. -/



namespace FiniteChains.Comb.PushoutOldCover
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

theorem translated_projection_V
    g d :
    endV ((translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d) = Sum.inl (p.onV d) := by
  erw [endV_deckV, endV_liftV]
  rfl


include hp in
theorem old_vertices_covered
    v k
    (hv : endV v = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onV d = v := by
  obtain ⟨d, hd⟩ := hp.surjV k
  have hend : endV ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) = endV v := by
    rw [hv]
    erw [endV_liftV]
    exact congrArg Sum.inl hd
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := pushoutComplex p i hiV hiE)
    (x₀ := Sum.inl (p.onV d₀))).simply_transitive
      ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) v hend
  exact ⟨g, d, hg⟩

include hp in
theorem old_faces_covered
    f k
    (hf' : f.val.2 = Sum.inl k) :
    ∃ g d, (translatedOldLift p i hiV hiE hiF hconn d₀ ht g).onF d = f := by
  have hv : endV f.val.1 = Sum.inl (K.base k) := by rw [f.property, hf']; rfl
  obtain ⟨g, d, hd⟩ := old_vertices_covered p hp i hiV hiE hiF hconn d₀ ht f.val.1 (K.base k) hv
  have hbase : K.base k = p.onV d := by grind [translated_projection_V, Sum.inl.inj]
  obtain ⟨l, ⟨hlp, hl⟩, _⟩ := exists_unique_liftCell hp k hbase
  refine ⟨g, l, Subtype.ext (Prod.ext ?_ ?_)⟩
  · aesop
  · aesop

include hp hr he hf hiF hconn ht in
theorem old_two_cycle_zero (hEconn : IsConnected (pushoutComplex p i hiV hiE)) (hD : IsAcyclic D)
    (z : (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).F →₀ ℤ)
    (hs : ∀ f ∈ z.support, ∃ k, f.val.2 = Sum.inl k)
    (hz : bdry2 (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) z = 0) : z = 0 := by
  let φ := translatedOldLift p i hiV hiE hiF hconn d₀ ht
  have hmeet : ∀ g h d e, (φ g).onV d = (φ h).onV e →
      Set.range (φ g).onV = Set.range (φ h).onV ∧ Set.range (φ g).onE = Set.range (φ h).onE ∧
      Set.range (φ g).onF = Set.range (φ h).onF := fun g h d e hmt => by
    obtain ⟨q, hq, _⟩ := hr.simply_transitive d e (by grind [translated_projection_V, Sum.inl.inj])
    let G := (φ h).comp (a.cellHom q)
    have hcov := isCovering_univProj (X := pushoutComplex p i hiV hiE) (x₀ := Sum.inl (p.onV d₀)) hEconn
    have hE' l : (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onE ((φ g).onE l) =
        (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onE (G.onE l) := by
      change Sum.inl (p.onE l) = Sum.inl (p.onE (a.smulE q l)); rw [he]
    have hF' l : (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onF ((φ g).onF l) =
        (univProj (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))).onF (G.onF l) := by
      change Sum.inl (p.onF l) = Sum.inl (p.onF (a.smulF q l)); rw [hf]
    have hV := lift_onV_eq hcov hconn hE' (show (φ g).onV d = G.onV d by
      change (φ g).onV d = (φ h).onV (a.smulV q d); rw [hq]; exact hmt)
    have hE := lift_onE_eq hcov hE' hV
    have hF := lift_onF_eq hcov hF' hV
    refine ⟨Set.ext fun v => ⟨by rintro ⟨d, rfl⟩; exact ⟨a.smulV q d, (hV d).symm⟩,
        by rintro ⟨d, rfl⟩; exact ⟨a.smulV q⁻¹ d, by simpa [G, Hom.comp, DeckAction.cellHom, ← a.mul_smulV, a.one_smulV] using hV (a.smulV q⁻¹ d)⟩⟩,
      Set.ext fun e => ⟨by rintro ⟨d, rfl⟩; exact ⟨a.smulE q d, (hE d).symm⟩,
        by rintro ⟨d, rfl⟩; exact ⟨a.smulE q⁻¹ d, by simpa [G, Hom.comp, DeckAction.cellHom, ← a.mul_smulE, a.one_smulE] using hE (a.smulE q⁻¹ d)⟩⟩,
      Set.ext fun f => ⟨by rintro ⟨d, rfl⟩; exact ⟨a.smulF q d, (hF d).symm⟩,
        by rintro ⟨d, rfl⟩; exact ⟨a.smulF q⁻¹ d, by simpa [G, Hom.comp, DeckAction.cellHom, ← a.mul_smulF, a.one_smulF] using hF (a.smulF q⁻¹ d)⟩⟩⟩
  exact AcyclicCopies.two_cycle_zero φ
    (translatedOldLift_injective_E p hp a hr he i hiV hiE hiF hconn d₀ ht)
    (translatedOldLift_injective_F p hp a hr he i hiV hiE hiF hconn d₀ ht) hD hmeet z
    (fun f hf' => let ⟨k, hk⟩ := hs f hf'; old_faces_covered p hp i hiV hiE hiF hconn d₀ ht f k hk) hz

end FiniteChains.Comb.PushoutOldCover

/-! Actual components of the pullback of a universal cover to L, described
without choosing coset representatives.  The label keeps the L-vertex as
well as its universal-cover image, which matters when a pushout identifies
distinct old vertices. Unverified source. -/


namespace FiniteChains.Comb.UniversalCopy
variable {L E : Complex2.{u}} (f : Hom L E) (a : L.V)

def map (g : Pi1 E (f.onV a)) : Hom (uCover L a) (uCover E (f.onV a)) :=
  ((univDeck E (f.onV a)).cellHom g).comp (univLift L f a)

theorem projection_V g v :
    endV ((map f a g).onV v) = f.onV (endV v) := by
  change endV (deckV g (univLiftV a f v)) = _
  simp_all

theorem projection_E g e :
    ((map f a g).onE e).val.2 = f.onE e.val.2 := rfl

theorem projection_F g e :
    ((map f a g).onF e).val.2 = f.onF e.val.2 := rfl

def vertexPair (g : Pi1 E (f.onV a)) (v : UV L a) : UV E (f.onV a) × L.V :=
  ((map f a g).onV v, endV v)

def vertices (g : Pi1 E (f.onV a)) : Set (UV E (f.onV a) × L.V) :=
  Set.range (vertexPair f a g)

def label (v : UV E (f.onV a) × L.V) : Set (UV E (f.onV a) × L.V) :=
  {w | ∃ g, v ∈ vertices f a g ∧ w ∈ vertices f a g}

theorem identified_of_meet (hE : IsConnected E)
    g h v w
    (hm : vertexPair f a g v = vertexPair f a h w) :
    ∃ k,
      (∀ x, (map f a g).onV x = (map f a h).onV (deckV k x)) ∧
      (∀ e, (map f a g).onE e = (map f a h).onE (deckE k e)) ∧
      (∀ t, (map f a g).onF t = (map f a h).onF (deckF k t)) := by
  have hend := congrArg Prod.snd hm
  obtain ⟨k, hk, _⟩ := (isRegular_univProj (X := L) (x₀ := a)).simply_transitive v w hend
  let F := map f a g
  let H := (map f a h).comp ((univDeck L a).cellHom k)
  have hprojE : ∀ e, (univProj E (f.onV a)).onE (F.onE e) =
      (univProj E (f.onV a)).onE (H.onE e) := fun _ => rfl
  have hprojF : ∀ t, (univProj E (f.onV a)).onF (F.onF t) =
      (univProj E (f.onV a)).onF (H.onF t) := fun _ => rfl
  have hb : F.onV v = H.onV v := by
    change (map f a g).onV v = (map f a h).onV (deckV k v)
    change deckV k v = w at hk
    rw [hk]
    exact congrArg Prod.fst hm
  have hV := lift_onV_eq (isCovering_univProj hE) isConnected_univCover hprojE hb
  exact ⟨k, hV, lift_onE_eq (isCovering_univProj hE) hprojE hV,
    lift_onF_eq (isCovering_univProj hE) hprojF hV⟩

theorem vertices_eq_of_meet (hE : IsConnected E)
    g h v w
    (hm : vertexPair f a g v = vertexPair f a h w) : vertices f a g = vertices f a h := by
  obtain ⟨k, hV, _, _⟩ := identified_of_meet f a hE g h v w hm
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨deckV k x, Prod.ext (hV x).symm (endV_deckV k x)⟩
  · rintro ⟨x, rfl⟩
    refine ⟨deckV k⁻¹ x, Prod.ext ?_ (endV_deckV k⁻¹ x)⟩
    simpa [← deckV_mul, mul_inv_cancel, deckV_one, vertexPair, map] using hV (deckV k⁻¹ x)

theorem label_on_pair (hE : IsConnected E) g v :
    label f a (vertexPair f a g v) = vertices f a g := by
  ext z
  constructor
  · rintro ⟨h, ⟨w, hw⟩, hz⟩
    rw [vertices_eq_of_meet f a hE g h v w hw.symm]
    exact hz
  · intro hz
    exact ⟨g, ⟨v, rfl⟩, hz⟩

theorem vertices_nonempty g : (vertices f a g).Nonempty :=
  ⟨vertexPair f a g (UV.base L a), ⟨UV.base L a, rfl⟩⟩

theorem vertices_covered (hL : IsConnected L) v l
    (hv : endV v = f.onV l) : ∃ g x, vertexPair f a g x = (v, l) := by
  obtain ⟨x, hx⟩ := endV_surjective (x₀ := a) hL l
  have hproj : endV (univLiftV a f x) = endV v := by simp_all
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := E) (x₀ := f.onV a)).simply_transitive _ _ hproj
  aesop

theorem faces_covered (hL : IsConnected L) t l
    (ht : t.val.2 = f.onF l) :
    ∃ (g : Pi1 E (f.onV a)) (x : UF L a), (map f a g).onF x = t ∧ x.val.2 = l := by
  have hv : endV t.val.1 = f.onV (L.base l) := by
    rw [t.property, ht, f.base_onF]
  obtain ⟨g, x, hx⟩ := vertices_covered f a hL t.val.1 (L.base l) hv
  let t' : UF L a := ⟨(x, l), congrArg Prod.snd hx⟩
  refine ⟨g, t', ?_, rfl⟩
  apply Subtype.ext
  have hv' :=
    congrArg (fun z => z.1) hx
  exact Prod.ext hv' ht.symm

theorem face_range_of_label (hE : IsConnected E) (hL : IsConnected L)
    g t l
    (ht : t.val.2 = f.onF l)
    (hl : label f a (t.val.1, L.base l) = vertices f a g) :
    t ∈ Set.range (map f a g).onF := by
  obtain ⟨h, x, hx, hxl⟩ := faces_covered f a hL t l ht
  have hp : vertexPair f a h x.val.1 = (t.val.1, L.base l) := by
    apply Prod.ext
    · aesop
    · exact x.property.trans (congrArg L.base hxl)
  have hvg : vertices f a h = vertices f a g := by grind [label_on_pair]
  have hmem : vertexPair f a h x.val.1 ∈ vertices f a g := by
    rw [← hvg]
    exact ⟨x.val.1, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨k, _, _, hkF⟩ := identified_of_meet f a hE h g x.val.1 y hy.symm
  aesop

theorem map_injective_E (hE : Function.Injective (univLift L f a).onE)
    g : Function.Injective (map f a g).onE := by
  intro e t h
  apply hE
  have hh := congrArg ((univDeck E (f.onV a)).smulE g⁻¹) h
  change (univDeck E (f.onV a)).smulE g⁻¹
      ((univDeck E (f.onV a)).smulE g ((univLift L f a).onE e)) =
    (univDeck E (f.onV a)).smulE g⁻¹
      ((univDeck E (f.onV a)).smulE g ((univLift L f a).onE t)) at hh
  simpa [← DeckAction.mul_smulE, inv_mul_cancel, DeckAction.one_smulE] using hh

theorem map_injective_F (hF : Function.Injective (univLift L f a).onF)
    g : Function.Injective (map f a g).onF := by
  intro e t h
  apply hF
  have hh := congrArg ((univDeck E (f.onV a)).smulF g⁻¹) h
  change (univDeck E (f.onV a)).smulF g⁻¹
      ((univDeck E (f.onV a)).smulF g ((univLift L f a).onF e)) =
    (univDeck E (f.onV a)).smulF g⁻¹
      ((univDeck E (f.onV a)).smulF g ((univLift L f a).onF t)) at hh
  simpa [← DeckAction.mul_smulF, inv_mul_cancel, DeckAction.one_smulF] using hh

theorem cycle_image_mem g (c : UF L a →₀ ℤ)
    (hc : bdry2 (uCover L a) c = 0) : chain2 (map f a g) c ∈ Pi2FromSub f (f.onV a) :=
  ⟨a, map f a g, projection_V f a g, projection_E f a g,
    projection_F f a g, c, hc, rfl⟩

end FiniteChains.Comb.UniversalCopy

/-! Outside K every lifted cell has exactly one L-cell label.  The labels
below make the relative boundary block diagonal over the actual lifted
copies of L. No cycle-generation statement is assumed. Unverified source. -/


namespace FiniteChains.Comb.PushoutRelativeCopies
variable {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (a : L.V)

abbrev target := pushoutComplex p i hiV hiE
abbrev root := (pushoutMap p i hiV hiE hiF).onV a

def oldEdge (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a)) : Prop :=
  ∃ k, e.val.2 = Sum.inl k
def oldFace (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a)) : Prop :=
  ∃ k, t.val.2 = Sum.inl k

def edgeLabel (e : UE (target p i hiV hiE) (root p i hiV hiE hiF a)) :
    Set (UV (target p i hiV hiE) (root p i hiV hiE hiF a) × L.V) :=
  match e.val.2 with
  | Sum.inl _ => ∅
  | Sum.inr l => UniversalCopy.label (pushoutMap p i hiV hiE hiF) a (e.val.1, L.src l.val)

def faceLabel (t : UF (target p i hiV hiE) (root p i hiV hiE hiF a)) :
    Set (UV (target p i hiV hiE) (root p i hiV hiE hiF a) × L.V) :=
  match t.val.2 with
  | Sum.inl _ => ∅
  | Sum.inr l => UniversalCopy.label (pushoutMap p i hiV hiE hiF) a (t.val.1, L.base l.val)

theorem oldEdge_map_iff g e :
    oldEdge p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e) ↔
      e.val.2 ∈ Set.range i.onE := by
  by_cases h : ∃ d, i.onE d = e.val.2
  · obtain ⟨d, hd⟩ := h
    have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e).val.2 =
        Sum.inl (p.onE d) := by
      change pushE p i e.val.2 = _
      rw [← hd, pushE_of_mem p hiE]
    exact ⟨fun _ => ⟨d, hd⟩, fun _ => ⟨p.onE d, hp'⟩⟩
  · have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e).val.2 =
        Sum.inr (⟨e.val.2, fun d hd => h ⟨d, hd⟩⟩ : OffE i) := by
      exact pushE_of_off p i ⟨e.val.2, fun d hd => h ⟨d, hd⟩⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [hp'] at hk
      exact (Sum.inr_ne_inl hk).elim
    · tauto

theorem oldFace_map_iff g t :
    oldFace p i hiV hiE hiF a ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t) ↔
      t.val.2 ∈ Set.range i.onF := by
  by_cases h : ∃ d, i.onF d = t.val.2
  · obtain ⟨d, hd⟩ := h
    have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t).val.2 =
        Sum.inl (p.onF d) := by
      change pushF p i t.val.2 = _
      rw [← hd, pushF_of_mem p hiF]
    exact ⟨fun _ => ⟨d, hd⟩, fun _ => ⟨p.onF d, hp'⟩⟩
  · have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t).val.2 =
        Sum.inr (⟨t.val.2, fun d hd => h ⟨d, hd⟩⟩ : OffF i) := by
      exact pushF_of_off p i ⟨t.val.2, fun d hd => h ⟨d, hd⟩⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [hp'] at hk
      exact (Sum.inr_ne_inl hk).elim
    · tauto

theorem edgeLabel_on_copy (hT : IsConnected (target p i hiV hiE))
    g e
    (he : ¬ oldEdge p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e)) :
    edgeLabel p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e) =
        UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  have hn := fun d hd =>
    he ((oldEdge_map_iff p i hiV hiE hiF a g e).mpr ⟨d, hd⟩)
  have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE e).val.2 =
      Sum.inr (⟨e.val.2, hn⟩ : OffE i) := by
    exact pushE_of_off p i ⟨e.val.2, hn⟩
  unfold edgeLabel
  rw [hp']
  change UniversalCopy.label _ a
    ((UniversalCopy.map _ a g).onV e.val.1, L.src e.val.2) = _
  rw [← e.property]
  exact UniversalCopy.label_on_pair _ a hT g e.val.1

theorem faceLabel_on_copy (hT : IsConnected (target p i hiV hiE))
    g t
    (ht : ¬ oldFace p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t)) :
    faceLabel p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t) =
        UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  have hn := fun d hd =>
    ht ((oldFace_map_iff p i hiV hiE hiF a g t).mpr ⟨d, hd⟩)
  have hp' : ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF t).val.2 =
      Sum.inr (⟨t.val.2, hn⟩ : OffF i) := by
    exact pushF_of_off p i ⟨t.val.2, hn⟩
  unfold faceLabel
  rw [hp']
  change UniversalCopy.label _ a
    ((UniversalCopy.map _ a g).onV t.val.1, L.base t.val.2) = _
  rw [← t.property]
  exact UniversalCopy.label_on_pair _ a hT g t.val.1

theorem old_face_boundary_old t
    (ht : oldFace p i hiV hiE hiF a t)
    e
    (he : ¬ oldEdge p i hiV hiE hiF a e) :
    bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a)) (Finsupp.single t 1) e = 0 := by
  obtain ⟨k, hk⟩ := ht
  have hb : endV t.val.1 = (pushoutInl p i hiV hiE).onV (K.base k) := by
    rw [t.property, hk]
    rfl
  obtain ⟨φ, hV, hE, hF, hbase⟩ :=
    exists_lift_univCover (pushoutInl p i hiV hiE) (K.base k) t.val.1 hb
  let k' : UF K (K.base k) := ⟨(UV.base K (K.base k), k), rfl⟩
  have hkt : φ.onF k' = t := by
    apply Subtype.ext
    apply Prod.ext
    · exact (φ.base_onF k').trans hbase
    · aesop
  have hnot : e ∉ Set.range φ.onE := by
    rintro ⟨d, rfl⟩
    exact he ⟨d.val.2, hE d⟩
  have hb' := bdry2_chain2 φ (Finsupp.single k' 1)
  have hs : chain2 φ (Finsupp.single k' 1) = Finsupp.single t 1 := by
    change Finsupp.mapDomain φ.onF (Finsupp.single k' 1) = _
    rw [Finsupp.mapDomain_single, hkt]
  rw [← hs, hb']
  exact Finsupp.mapDomain_notin_range _ e hnot

def relativeBoundary :
    (UF (target p i hiV hiE) (root p i hiV hiE hiF a) →₀ ℤ) →ₗ[ℤ]
      (UE (target p i hiV hiE) (root p i hiV hiE hiF a) →₀ ℤ) where
  toFun c := (bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a)) c).filter
    (fun e => ¬ oldEdge p i hiV hiE hiF a e)
  map_add' c d := by rw [map_add, Finsupp.filter_add]
  map_smul' n c := by rw [map_smul, Finsupp.filter_smul]; rfl

theorem relative_boundary_label (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t
    e
    (he : relativeBoundary p i hiV hiE hiF a (Finsupp.single t 1) e ≠ 0) :
    edgeLabel p i hiV hiE hiF a e = faceLabel p i hiV hiE hiF a t := by
  have heoff : ¬ oldEdge p i hiV hiE hiF a e := by
    intro heold
    apply he
    simp [relativeBoundary, heold]
  have hb : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF a))
      (Finsupp.single t 1) e ≠ 0 := by
    erw [Finsupp.filter_apply, if_pos heoff] at he
    exact he
  have htoff := fun ht =>
    hb (old_face_boundary_old p i hiV hiE hiF a t ht e heoff)
  obtain ⟨l, hl⟩ : ∃ l, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => tauto
    | inr l => exact ⟨l, rfl⟩
  have hlf : t.val.2 = (pushoutMap p i hiV hiE hiF).onF l.val := by
    rw [hl]
    exact (pushF_of_off p i l).symm
  obtain ⟨g, x, hx, _⟩ := UniversalCopy.faces_covered (pushoutMap p i hiV hiE hiF) a hL t l.val hlf
  have hmem : e ∈ Set.range (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE := by
    by_contra hn
    apply hb
    rw [← hx, bdry2_single, one_smul,
      (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).att_onF, pathChain_map]
    exact Finsupp.mapDomain_notin_range _ e hn
  obtain ⟨y, hy⟩ := hmem
  have hyoff : ¬ oldEdge p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onE y) := by rwa [hy]
  have hxoff : ¬ oldFace p i hiV hiE hiF a
      ((UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF x) := by rwa [hx]
  grind [edgeLabel_on_copy, faceLabel_on_copy]

theorem relative_boundary_filter (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    (c : UF (target p i hiV hiE) (root p i hiV hiE hiF a) →₀ ℤ)
    s :
    relativeBoundary p i hiV hiE hiF a
      (c.filter (fun t => faceLabel p i hiV hiE hiF a t = s)) =
    (relativeBoundary p i hiV hiE hiF a c).filter
      (fun e => edgeLabel p i hiV hiE hiF a e = s) :=
  supported_label_boundary (relativeBoundary p i hiV hiE hiF a)
    (faceLabel p i hiV hiE hiF a) (edgeLabel p i hiV hiE hiF a) (fun _ => True)
    (fun t _ e => relative_boundary_label p i hiV hiE hiF a hT hL t e) c (fun _ _ => trivial) s

theorem faceLabel_empty_of_old
    t
    (ht : oldFace p i hiV hiE hiF a t) : faceLabel p i hiV hiE hiF a t = ∅ := by
  obtain ⟨k, hk⟩ := ht
  simp [faceLabel, hk]

theorem faceLabel_of_not_old (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t
    (ht : ¬ oldFace p i hiV hiE hiF a t) :
    ∃ g, faceLabel p i hiV hiE hiF a t =
      UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g := by
  obtain ⟨l, hl⟩ : ∃ l, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => tauto
    | inr l => exact ⟨l, rfl⟩
  have hlf :=
    hl.trans (pushF_of_off p i l).symm
  obtain ⟨g, x, hx, _⟩ := UniversalCopy.faces_covered (pushoutMap p i hiV hiE hiF) a hL t l.val hlf
  grind [faceLabel_on_copy]

theorem faceLabel_empty_iff (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    t :
    faceLabel p i hiV hiE hiF a t = ∅ ↔ oldFace p i hiV hiE hiF a t := by
  constructor
  · grind [faceLabel_of_not_old, UniversalCopy.vertices_nonempty, Set.not_nonempty_empty]
  · simp_all [faceLabel_empty_of_old]

theorem face_range_of_label (hT : IsConnected (target p i hiV hiE)) (hL : IsConnected L)
    g
    t
    (hl : faceLabel p i hiV hiE hiF a t =
      UniversalCopy.vertices (pushoutMap p i hiV hiE hiF) a g) :
    t ∈ Set.range (UniversalCopy.map (pushoutMap p i hiV hiE hiF) a g).onF := by
  have htoff : ¬ oldFace p i hiV hiE hiF a t := by grind [faceLabel_empty_of_old, UniversalCopy.vertices_nonempty, Set.not_nonempty_empty]
  obtain ⟨l, he⟩ : ∃ l, t.val.2 = Sum.inr l := by
    cases hh : t.val.2 with
    | inl k => tauto
    | inr l => exact ⟨l, rfl⟩
  apply UniversalCopy.face_range_of_label (pushoutMap p i hiV hiE hiF) a hT hL g t l.val
  · exact he.trans (pushF_of_off p i l).symm
  · simp_all [faceLabel]

end FiniteChains.Comb.PushoutRelativeCopies

/-! Actual regular-cover descent in degree two. Every universal-cover
two-cycle is a finite sum of images of genuine cycles in copies of the
universal cover of L. The component filters, fillings and old H2 vanishing
are all constructed in the imported files. Unverified source. -/


namespace FiniteChains.Comb.PushoutRelativeCopies
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hDconn : IsConnected D) (hL : IsConnected L)
  (d₀ : D.V) (ht : Pi1Trivial i) (hD : IsAcyclic D)
  (hT : IsConnected (target p i hiV hiE))

def oldFaceChains : Submodule ℤ
    (UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ) where
  carrier := {c | ∀ f, ¬ oldFace p i hiV hiE hiF (i.onV d₀) f → c f = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hc hd f hf := by simp only [Finsupp.add_apply, hc f hf, hd f hf, add_zero]
  smul_mem' n c hc f hf := by simp only [Finsupp.smul_apply, hc f hf, smul_zero]

include hp hr he hf hDconn ht hD hT in
theorem oldFaceChains_cycle_zero
    (c : UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ)
    (hc : c ∈ oldFaceChains p i hiV hiE hiF d₀)
    (hz : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0) : c = 0 := by
  have hzero : ∀ z,
      (∀ f ∈ z.support, ∃ k, f.val.2 = Sum.inl k) →
        bdry2 (uCover (target p i hiV hiE) (pushV p i (i.onV d₀))) z = 0 → z = 0 := by
    rw [pushV_of_mem p hiV]
    exact PushoutOldCover.old_two_cycle_zero p hp a hr he hf i hiV hiE hiF
      hDconn d₀ ht hT hD
  apply hzero c _ hz
  intro f hf'
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hf') (hc f hn)

include hp hr he hf hDconn hL ht hD hT in
theorem cycle_mem_span_at_core
    (c : UF (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀)) →₀ ℤ)
    (hc : bdry2 (uCover (target p i hiV hiE) (root p i hiV hiE hiF (i.onV d₀))) c = 0) :
    c ∈ Submodule.span ℤ
      (Pi2FromSub (pushoutMap p i hiV hiE hiF) (root p i hiV hiE hiF (i.onV d₀))) := by
  let q := pushoutMap p i hiV hiE hiF
  let rt := root p i hiV hiE hiF (i.onV d₀)
  let T := target p i hiV hiE
  let label := faceLabel p i hiV hiE hiF (i.onV d₀)
  let S := c.support.image label
  let W := oldFaceChains p i hiV hiE hiF d₀
  let P := Submodule.span ℤ (Pi2FromSub q rt)
  have hpiece (s : {s // s ∈ S}) :
      ∃ z : UF T rt →₀ ℤ, z ∈ P ∧ bdry2 (uCover T rt) z = 0 ∧ c.filter (fun f => label f = s.val) - z ∈ W := by
    by_cases hs : s.val = ∅
    · refine ⟨0, P.zero_mem, map_zero _, ?_⟩
      rw [sub_zero]; intro f hf'
      have hn : label f ≠ s.val := by grind [faceLabel_empty_iff]
      simp [hn]
    · obtain ⟨f, _, hfs⟩ := Finset.mem_image.mp s.property
      have hfoff : ¬ oldFace p i hiV hiE hiF (i.onV d₀) f := fun hh =>
        hs (hfs.symm.trans (faceLabel_empty_of_old p i hiV hiE hiF (i.onV d₀) f hh))
      obtain ⟨g, hg⟩ := faceLabel_of_not_old p i hiV hiE hiF (i.onV d₀) hT hL f hfoff
      let φ := UniversalCopy.map q (i.onV d₀) g
      let φ2 : (UF L (i.onV d₀) →₀ ℤ) →ₗ[ℤ] (UF T rt →₀ ℤ) := chain2 φ
      let d := c.filter (fun f => label f = UniversalCopy.vertices q (i.onV d₀) g)
      have hφE := UniversalCopy.map_injective_E q (i.onV d₀)
        (PushoutSheets.univLift_edges_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht) g
      have hφF := UniversalCopy.map_injective_F q (i.onV d₀)
        (PushoutSheets.univLift_faces_injective p hp a hr he i hiV hiE hiF hDconn hL d₀ ht) g
      obtain ⟨b, hb⟩ := (Finsupp.mem_range_mapDomain_iff φ.onF hφF d).mpr fun f hf' => by
        have hn : label f ≠ UniversalCopy.vertices q (i.onV d₀) g := fun hl =>
          hf' (face_range_of_label p i hiV hiE hiF (i.onV d₀) hT hL g f hl)
        simp [d, hn]
      change UF L (i.onV d₀) →₀ ℤ at b
      have hb' : φ2 b = d := hb
      have hdr : relativeBoundary p i hiV hiE hiF (i.onV d₀) d = 0 := by
        rw [show d = c.filter (fun f => label f = UniversalCopy.vertices q (i.onV d₀) g) from rfl,
          relative_boundary_filter p i hiV hiE hiF (i.onV d₀) hT hL]
        rw [show relativeBoundary p i hiV hiE hiF (i.onV d₀) c = 0 by
          change (bdry2 (uCover T rt) c).filter _ = 0; rw [hc, Finsupp.filter_zero], Finsupp.filter_zero]
      have hbs : ∀ e ∈ (Comb.bdry2 (uCover L (i.onV d₀)) b).support, e.val.2 ∈ Set.range i.onE := fun e he' => by
        by_contra hn
        have hnot : ¬ oldEdge p i hiV hiE hiF (i.onV d₀) (φ.onE e) :=
          fun hh => hn ((oldEdge_map_iff p i hiV hiE hiF (i.onV d₀) g e).mp hh)
        have hh := congrArg (fun z => z (φ.onE e)) hdr
        have hbd : bdry2 (uCover T rt) d = chain1 φ (bdry2 (uCover L (i.onV d₀)) b) :=
          (congrArg (bdry2 (uCover T rt)) hb'.symm).trans (bdry2_chain2 φ b)
        change ((bdry2 (uCover T rt) d).filter (fun e => ¬ oldEdge p i hiV hiE hiF (i.onV d₀) e)) (φ.onE e) = 0 at hh
        rw [Finsupp.filter_apply, if_pos hnot, hbd] at hh
        exact (Finsupp.mem_support_iff.mp he') ((Finsupp.mapDomain_apply_of_injective hφE _ e).symm.trans hh)
      obtain ⟨w, hw, hwb⟩ := AcyclicLiftedSubcomplex.one_cycle_filling i hiV hiE hDconn d₀ ht hL hD
        (bdry2 (uCover L (i.onV d₀)) b) hbs (bdry1_bdry2 (X := uCover L (i.onV d₀)) b)
      have hcycle : bdry2 (uCover L (i.onV d₀)) (b - w) = 0 := by rw [map_sub, hwb, sub_self]
      refine ⟨φ2 (b - w), Submodule.subset_span (UniversalCopy.cycle_image_mem q (i.onV d₀) g (b - w) hcycle),
        by change bdry2 (uCover T rt) (chain2 φ (b - w)) = 0; rw [bdry2_chain2, hcycle, map_zero], ?_⟩
      have hsg : s.val = UniversalCopy.vertices q (i.onV d₀) g := hfs.symm.trans hg
      rw [show c.filter (fun f => label f = s.val) = d by simp [d, hsg],
        show d - φ2 (b - w) = φ2 w by rw [map_sub, hb']; abel]
      intro f hf'; by_contra hn
      obtain ⟨t, ht', htf⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hn))
      exact hf' (htf ▸ (oldFace_map_iff p i hiV hiE hiF (i.onV d₀) g t).mpr (hw t ht'))
  choose z hz hzc hzd using hpiece
  let zsum := ∑ s : {s // s ∈ S}, z s
  have hzb : bdry2 (uCover T rt) zsum = 0 := by simp [zsum, map_sum, hzc]
  have hdiff : c - zsum ∈ W := by
    have hh := W.sum_mem (fun s (_ : s ∈ (Finset.univ : Finset {s // s ∈ S})) => hzd s)
    rw [Finset.sum_sub_distrib, (Finset.sum_coe_sort S fun s => c.filter (fun f => label f = s)).trans
      (finsupp_sum_label_filters label c)] at hh
    exact hh
  rw [sub_eq_zero.mp (oldFaceChains_cycle_zero p hp a hr he hf i hiV hiE hiF hDconn d₀ ht hD hT _ hdiff
    (by rw [map_sub, hc, hzb, sub_self]))]
  exact P.sum_mem fun s _ => hz s

end FiniteChains.Comb.PushoutRelativeCopies

