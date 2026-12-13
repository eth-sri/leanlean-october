module

public import RequestProject.ExtensionAlgebra
public import RequestProject.TreeCoordinates

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains

section

open MonoidAlgebra
variable {β : Type*} {K : Type*} (σ : K → FreeGroup β)

/-! ### Cycles lift modulo `m`: a theorem, not a citation -/

/-- The relators lie in the relator subgroup. -/
theorem rel_mem_relSub' j : σ j ∈ relSub σ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

/-- A group ring over `ℤ` has no additive torsion. -/
theorem nsmul_eq_zero_iff_of_ne {G : Type*} m (hm : m ≠ 0) (x : MonoidAlgebra ℤ G) :
    m • x = 0 ↔ x = 0 := by
  simp_all

end

variable {α J : Type*} [DecidableEq α] (ρ : J → FreeGroup α)

/-! Cycle lifting in the universal cover, without finiteness assumptions on cells. -/

theorem fs_coverSecondBoundary_apply u i :
    coverSecondBoundary (relSub ρ) ρ u i =
      ∑ j ∈ u.support, u j * foxMatrixPres ρ i j := by
  rw [coverSecondBoundary, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  rfl

/-- A finitely supported chain whose boundary is divisible by `m` differs from a cycle
by `m` times a finitely supported chain. -/
theorem fs_exists_cycle_of_boundary_nsmul (m : ℕ)
    u
    (hu : ∀ i, ∃ w, coverSecondBoundary (relSub ρ) ρ u i = m • w) :
    ∃ u' : J →₀ CoverRing (relSub ρ),
      coverSecondBoundary (relSub ρ) ρ u' = 0 ∧
      ∃ z : J →₀ CoverRing (relSub ρ), u = u' + m • z := by
  let d := coverSecondBoundary (relSub ρ) ρ
  have hρ := rel_mem_relSub' ρ
  by_cases hm : m = 0
  · subst m
    refine ⟨u, ?_, 0, by simp⟩
    apply Finsupp.ext
    intro i
    obtain ⟨w, hw⟩ := hu i
    simpa using hw
  choose w hw using hu
  have hs : (Function.support w).Finite := by
    apply (d u).support.finite_toSet.subset
    intro i hi
    by_contra hn
    have hz : d u i = 0 := by simpa using hn
    have he := (hw i).symm.trans hz
    exact hi ((nsmul_eq_zero_iff_of_ne m hm (w i)).mp he)
  let wf := Finsupp.ofSupportFinite w hs
  have hd : d u = m • wf := by
    apply Finsupp.ext
    intro i
    exact hw i
  have hwc : coverFirstBoundary (relSub ρ) wf = 0 := by
    have hz := coverFirstBoundary_coverSecondBoundary (relSub ρ) ρ hρ u
    erw [hd, map_nsmul] at hz
    exact (nsmul_eq_zero_iff_of_ne m hm _).mp hz
  obtain ⟨z, hz⟩ := exists_coverSecondBoundary_preimage
    (relSub ρ) ρ hρ le_sup_left wf hwc
  refine ⟨u - m • z, ?_, z, by abel⟩
  erw [map_sub, map_nsmul, hz, hd, sub_self]

end FiniteChains

namespace FiniteChains.Comb

open MonoidAlgebra
variable {α J : Type u} {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal] {Q K : Type u} [Group Q]

theorem fs_mapDomain_prodMap_id_apply (Φ : (FreeGroup α ⧸ Nsub) →* Q)
    u q j :
    Finsupp.mapDomain (Prod.map (⇑Φ) id) u (q, j)
      = (MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j)).coeff q := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, h₁, h₂]
      simp [map_add]
  | single p n =>
      obtain ⟨q₀, j₀⟩ := p
      rw [Finsupp.mapDomain_single, fsCoords_single]
      show (Finsupp.single (Φ q₀, j₀) n) (q, j)
        = (MonoidAlgebra.mapDomain Φ ((Finsupp.single j₀ (MonoidAlgebra.single q₀ n)) j)).coeff q
      by_cases hj : j = j₀
      · simp_all [Finsupp.single_eq_same, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff]
      · simp_all

/-- **Pushing a two-chain of the cover to the next stage is zero iff its Fox coordinates
die.**  Here `Φ` is the map of deck groups and `g` the (injective) inclusion of the sets of
two-cells. -/
theorem fs_mapDomain_prodMap_eq_zero_iff (Φ : (FreeGroup α ⧸ Nsub) →* Q) (g : J → K)
    (hg : Function.Injective g) u :
    Finsupp.mapDomain (Prod.map (⇑Φ) g) u = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j) = 0 := by
  have hfac : (Prod.map (⇑Φ) g) = (Prod.map id g) ∘ (Prod.map (⇑Φ) id) := by
    funext p; rfl
  have hinj : Function.Injective (Prod.map (id : Q → Q) g) :=
    Function.Injective.prodMap Function.injective_id hg
  rw [hfac, Finsupp.mapDomain_comp]
  constructor
  · intro h j
    have h0 : Finsupp.mapDomain (Prod.map (⇑Φ) id) u = 0 := by
      refine Finsupp.mapDomain_injective hinj ?_
      rw [h, Finsupp.mapDomain_zero]
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [← fs_mapDomain_prodMap_id_apply, h0]
    simp
  · intro h
    have h0 : Finsupp.mapDomain (Prod.map (⇑Φ) id) u = 0 := by
      refine Finsupp.ext fun p => ?_
      obtain ⟨q, j⟩ := p
      rw [fs_mapDomain_prodMap_id_apply, h]
      simp
    rw [h0, Finsupp.mapDomain_zero]

variable [DecidableEq α] in
/-- The actual cellular two-cycle condition, for arbitrary cell sets. -/
theorem fs_univCover_zero_pi2_iff (ρ : J → FreeGroup α)
    (Φ : PresGroup ρ →* Q) (g : J → K) (hg : Function.Injective g) :
    (∀ u : ((PresGroup ρ) × J) →₀ ℤ, bdry2 (univCover ρ) u = 0 →
        Finsupp.mapDomain (Prod.map (⇑Φ) g) u = 0) ↔
    (∀ v : J →₀ CoverRing (relSub ρ),
        (∀ i, ∑ j ∈ v.support, v j * foxMatrixPres ρ i j = 0) →
        Finsupp.mapDomain g
          (v.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _)) = 0) := by
  have hcycle : ∀ u : ((PresGroup ρ) × J) →₀ ℤ,
      bdry2 (univCover ρ) u = 0 ↔
      coverSecondBoundary (relSub ρ) ρ (fsCoords (relSub ρ) J u) = 0 := by
    intro u
    rw [fs_coverComplex_bdry2]
    exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
  constructor
  · intro H v hv
    let u := (fsCoords (relSub ρ) J).symm v
    have he : fsCoords (relSub ρ) J u = v := LinearEquiv.apply_symm_apply _ v
    have hc : bdry2 (univCover ρ) u = 0 := by
      rw [hcycle, he]
      apply Finsupp.ext
      intro i
      simpa only [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hv i
    have hz := H u hc
    rw [fs_mapDomain_prodMap_eq_zero_iff Φ g hg] at hz
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg]
    simpa only [he] using hz
  · intro H u hu
    have hc := (hcycle u).mp hu
    have hz := H (fsCoords (relSub ρ) J u) (fun i => by
      have hi := congrArg (fun c => c i) hc
      simpa only [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hi)
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg] at hz
    exact (fs_mapDomain_prodMap_eq_zero_iff Φ g hg u).mpr hz

end FiniteChains.Comb

namespace FiniteChains

section

open MonoidAlgebra
variable {α J : Type u}

/-! Chains of presentation complexes with arbitrary generator and relator sets.
The two-cycle condition is imposed on actual cellular universal-cover chains. -/

/-- A chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of presentation complexes over the presentation
`⟨α | ρ⟩`, with arbitrary cell sets, together with the topological property used in Section 2:
the inclusions are zero on `π₂`. -/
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
        Comb.bdry2 (@Comb.univCover _ (decGen r) _ (rel r)) u = 0 →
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
  | 0 => h.baseGen_injective
  | r + 1 => by
      intro i i' hii <;> exact gmap_injective h r (h.genIncl_injective r hii)

theorem cmap_injective (h : PresChainFS ρ n) : ∀ r, Function.Injective (h.cmap r)
  | 0 => h.baseCell_injective
  | r + 1 => by
      intro j j' hjj <;> exact cmap_injective h r (h.cellIncl_injective r hjj)

/-- The two-cells of `K` are attached, in `X_r`, along the relators of the presentation. -/
theorem rel_cmap (h : PresChainFS ρ n) : ∀ r j,
    h.rel r (h.cmap r j) = FreeGroup.map (h.gmap r) (ρ j)
  | 0, j => h.rel_base j
  | r + 1, j => by
      have hg : h.gmap (r + 1) = h.genIncl r ∘ h.gmap r := funext fun i => gmap_succ h r i
      simp_all [cmap_succ, h.rel_incl, rel_cmap, FreeGroup.map.comp]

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
  rw [← h.rel_cmap]
  exact Subgroup.subset_normalClosure (Set.mem_range_self _)

/-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
def psi r :=
  QuotientGroup.map _ _ (FreeGroup.map (h.genIncl r)) (h.relSub_le_comap_step r)

/-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
def phi r :=
  QuotientGroup.map _ _ (FreeGroup.map (h.gmap r)) (h.relSub_le_comap_base r)

@[simp] theorem phi_mk r w :
    h.phi r (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map (h.gmap r) w) := rfl

@[simp] theorem psi_mk r w :
    h.psi r (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map (h.genIncl r) w) := rfl

theorem psi_comp_phi r : (h.psi r).comp (h.phi r) = h.phi (r + 1) := by
  aesop

/-- **The `π₂`-condition in Fox coordinates.**  The topological hypothesis of the
chain — the inclusion is zero on `π₂` — says, in the coordinates used throughout
Section 2, that a Fox cycle over `ℤ[π₁(X_r)]` has zero image in the chain module of
`X_{r+1}`.  The two forms are equivalent by
`FiniteChains.Comb.fs_univCover_zero_pi2_iff`. -/
theorem zero_pi2_coords r (hr : r < n)
    u
    (hu : ∀ a : h.gen r, ∑ c ∈ u.support, u c *
        quotRingHom ℤ (relSub (h.rel r)) (@fox _ (h.decGen r) a (h.rel r c)) = 0) :
    Finsupp.mapDomain (h.cellIncl r)
      (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)) (map_zero _) u) = 0 := by
  letI := h.decGen r
  exact (Comb.fs_univCover_zero_pi2_iff (h.rel r) (h.psi r) (h.cellIncl r) (h.cellIncl_injective r)).1 (h.zero_pi2 r hr) u hu

/-- The Fox boundary matrix of the stage `X_r`. -/
def bdry r a c :=
  quotRingHom ℤ (relSub (h.rel r)) (@fox _ (h.decGen r) a (h.rel r c))

/-- Reading a group-ring element of `ℤ[F]` in `ℤ[π₁(X_r)]` through the inclusion of
generating sets agrees with pushing it to `ℤ[π₁(K)]` and then along `π₁(K) → π₁(X_r)`. -/
theorem quot_freeRingMap r x :
    letI := h.decGen r
    quotRingHom ℤ (relSub (h.rel r)) (freeRingMap (h.gmap r) x)
      = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (quotRingHom ℤ (relSub ρ) x) := by
  letI := h.decGen r
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w m =>
      show quotRingHom ℤ (relSub (h.rel r))
          (MonoidAlgebra.mapDomain (FreeGroup.map (h.gmap r)) (MonoidAlgebra.single w m)) = _
      simp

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
    rw [h.rel_cmap, fox_map (h.gmap r) (h.gmap_injective r) i (ρ j), h.quot_freeRingMap]
    rfl
  bdry_new := by
    intro r a ha j
    letI := h.decGen r
    show quotRingHom ℤ (relSub (h.rel r)) (fox a (h.rel r (h.cmap r j))) = 0
    rw [h.rel_cmap, fox_map_of_not_mem_range (h.gmap r) ha (ρ j), map_zero]
  zero_pi2 := fun r hr u hu => h.zero_pi2_coords r hr u hu

/-- **Cycles lift modulo `m`**: for a chain of presentation complexes this is not a
hypothesis but a theorem, because `H₁` of the universal cover of a stage vanishes. -/
theorem cycleLiftsMod_toChainInput m : CycleLiftsMod h.toChainInput m := by
  intro r _ u hu
  letI := h.decGen r
  obtain ⟨v, hv, z, hz⟩ := fs_exists_cycle_of_boundary_nsmul (h.rel r) m u
    fun i => by simpa only [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres] using hu i
  refine ⟨v, ?_, z, hz⟩
  intro i
  have hi := congrArg (fun c => c i) hv
  simpa only [fs_coverSecondBoundary_apply, toChainInput, bdry, foxMatrixPres, Finsupp.zero_apply] using hi

end PresChainFS

/-- **The cell-level chain hypothesis follows from chains of nested presentation
complexes.** -/
theorem hasCellChainsLift_of_presChainsFS [DecidableEq α]
    (ρ : J → FreeGroup α)
    (hchains : ∀ n : ℕ, Nonempty (PresChainFS ρ n)) :
    HasCellChainsLift (foxMatrixPres ρ) := by
  intro n
  obtain ⟨h⟩ := hchains n
  exact ⟨fun r => PresGroup (h.rel r), fun _ => inferInstance, h.gen, h.cell, h.toChainInput,
    h.cycleLiftsMod_toChainInput⟩

end

variable {α J : Type u}

/-! Arbitrary presentation chains in the cellular edge-path model. -/

/-- A chain `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of presentation complexes over `⟨α | ρ⟩` whose inclusions
are zero on `π₂` in the cellular edge-path sense (`FiniteChains.Comb.ZeroPi2`). -/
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

variable {ρ : J → FreeGroup α} {n : ℕ} (h : PresChainTopFS ρ n) in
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
    exact (Comb.zeroPi2_presInclHom_iff (ρ := h.rel r) (h.genIncl r)
      (h.genIncl_injective r) (h.cellIncl r) (h.rel_incl r)).1 (h.zero_pi2 r hr)

end PresChainTopFS

end FiniteChains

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

end FiniteChains.Comb

namespace FiniteChains.PresInclusionFS

section

open BlockFamily
variable {A B J K : Type} (ρ : J → FreeGroup A) (τ : K → FreeGroup B) (g : A → B) (f : J → K)
  (hg : Function.Injective g) (hf : Function.Injective f)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

/-! Literal labelled presentation inclusions as actual supported structural
maps. -/

def groupHom : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.map _ _ (FreeGroup.map g) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply Subgroup.mem_comap.mpr
    rw [← hrel]
    exact Subgroup.subset_normalClosure ⟨f j, rfl⟩)

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ τ g f hrel)

theorem coefficients_proj x :
    coefficients ρ τ g f hrel (proj (relSub ρ) x) =
      proj (relSub τ) (freeRingMap g x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [coefficients]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (groupHom ρ τ g f hrel)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub τ))
          (Finsupp.mapDomain (FreeGroup.map g) (Finsupp.single w a))
      simp only [Finsupp.mapDomain_single]
      rfl

variable [DecidableEq A] [DecidableEq B]

include hg in
theorem gradient j :
    coverFoxGradient (relSub τ) (τ (f j)) =
      Finsupp.mapDomain g ((coverFoxGradient (relSub ρ) (ρ j)).mapRange
        (coefficients ρ τ g f hrel) (map_zero _)) := by
  ext b : 1
  rw [hrel]
  by_cases hb : b ∈ Set.range g
  · obtain ⟨a, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply_of_injective hg]
    change proj _ (fox (g a) (FreeGroup.map g (ρ j))) =
      coefficients ρ τ g f hrel (proj _ (fox a (ρ j)))
    rw [fox_map g hg, coefficients_proj]
  · rw [Finsupp.mapDomain_notin_range _ b hb]
    change proj _ (fox b (FreeGroup.map g (ρ j))) = 0
    rw [fox_map_of_not_mem_range g fun a h => hb ⟨a, h.symm⟩, map_zero]

def cells (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :=
  Finsupp.mapDomain f (x.mapRange (coefficients ρ τ g f hrel) (map_zero _))

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cells_single j a :
    cells ρ τ g f hrel (Finsupp.single j a) =
      Finsupp.single (f j) (coefficients ρ τ g f hrel a) := by
  simp [cells]

include hg in
theorem boundary x :
    coverSecondBoundary (relSub τ) τ (cells ρ τ g f hrel x) =
      Finsupp.mapDomain g ((coverSecondBoundary (relSub ρ) ρ x).mapRange
        (coefficients ρ τ g f hrel) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [cells]
  | add x y hx hy =>
      simp only [cells, Finsupp.mapRange_add', Finsupp.mapDomain_add, map_add] at *
      rw [hx, hy]
  | single j a =>
      rw [cells_single, coverSecondBoundary_single, coverSecondBoundary_single,
        gradient ρ τ g f hg hrel j]
      have hmap : (a • coverFoxGradient (relSub ρ) (ρ j)).mapRange
          (coefficients ρ τ g f hrel) (map_zero _) =
        coefficients ρ τ g f hrel a •
          (coverFoxGradient (relSub ρ) (ρ j)).mapRange
            (coefficients ρ τ g f hrel) (map_zero _) := by
        ext i : 1
        simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
        exact map_mul ..
      rw [hmap, Finsupp.mapDomain_smul]

def mor : PresMorFS ρ τ where
  hom := groupHom ρ τ g f hrel
  cells := cells ρ τ g f hrel
  cells_add := by intro x y; simp [cells, Finsupp.mapRange_add', Finsupp.mapDomain_add]
  cells_smul := by
    intro a x
    have h : (a • x).mapRange (coefficients ρ τ g f hrel) (map_zero _) =
        coefficients ρ τ g f hrel a • x.mapRange (coefficients ρ τ g f hrel) (map_zero _) := by
      ext j : 1
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
      exact map_mul ..
    change Finsupp.mapDomain f _ = _
    rw [h, Finsupp.mapDomain_smul]
    rfl
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    rw [boundary ρ τ g f hg hrel, hx]
    simp
  cells_aug := by
    intro x hx k
    by_cases hk : k ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hk
      erw [Finsupp.mapDomain_apply_of_injective hf]
      change augPres τ (MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ τ g f hrel) (x j)) = 0
      exact (augQ_mapDomain (groupHom ρ τ g f hrel) (x j)).trans (hx j)
    · erw [Finsupp.mapDomain_notin_range _ k hk, map_zero]

end

section
variable {A B D E J K L M : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B) (σ : L → FreeGroup D) (υ : M → FreeGroup E)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hρτ : ∀ j, τ (f j) = FreeGroup.map g (ρ j)) (a : A → D) (c : J → L) (ha : Function.Injective a)
  (hc : Function.Injective c) (hρσ : ∀ j, σ (c j) = FreeGroup.map a (ρ j)) (b : B → E) (d : K → M)
  (hb : Function.Injective b) (hd : Function.Injective d)
  (hτυ : ∀ k, υ (d k) = FreeGroup.map b (τ k)) (k : D → E) (l : L → M) (hk : Function.Injective k)
  (hl : Function.Injective l) (hσυ : ∀ z, υ (l z) = FreeGroup.map k (σ z))
  (hgen : ∀ x, k (a x) = b (g x)) (hcell : ∀ j, l (c j) = d (f j))

/-! Composition and relabelling for literal supported presentation maps. -/

include hgen in
omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E] in
theorem square_group :
    (groupHom σ υ k l hσυ).comp (groupHom ρ σ a c hρσ) =
    (groupHom τ υ b d hτυ).comp (groupHom ρ τ g f hρτ) := by
  apply MonoidHom.ext
  intro z
  induction z using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk (FreeGroup.map k (FreeGroup.map a w)) =
        QuotientGroup.mk (FreeGroup.map b (FreeGroup.map g w))
      have hm : (FreeGroup.map k).comp (FreeGroup.map a) =
          (FreeGroup.map b).comp (FreeGroup.map g) := by
        aesop
      exact congrArg (fun h : FreeGroup A →* FreeGroup E =>
        QuotientGroup.mk (h w)) hm

include hgen hcell in
theorem square_cells x :
    (mor σ υ k l hk hl hσυ).cells ((mor ρ σ a c ha hc hρσ).cells x) =
    (mor τ υ b d hb hd hτυ).cells ((mor ρ τ g f hg hf hρτ).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single j r =>
      change cells σ υ k l hσυ (cells ρ σ a c hρσ (Finsupp.single j r)) =
        cells τ υ b d hτυ (cells ρ τ g f hρτ (Finsupp.single j r))
      rw [cells_single, cells_single, cells_single, cells_single, hcell]
      congr 1
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
        square_group ρ τ σ υ g f hρτ a c hρσ b d hτυ k l hσυ hgen]

end

variable {A B J K : Type} [DecidableEq A] [DecidableEq B] (ρ : J → FreeGroup A)
  (τ : K → FreeGroup B)

section
variable (g : A ≃ B) (f : J ≃ K) (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

include hrel in
omit [DecidableEq A] [DecidableEq B] in
theorem inverse_rel k :
    ρ (f.symm k) = FreeGroup.map g.symm (τ k) := by
  have hk : τ k = FreeGroup.map g (ρ (f.symm k)) := by
    grind
  rw [hk]
  have hm : (FreeGroup.map g.symm).comp (FreeGroup.map g) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp
  exact (congrArg (fun h : FreeGroup A →* FreeGroup A => h (ρ (f.symm k))) hm).symm

theorem relabel_cells_inverse x :
    (mor ρ τ g f g.injective f.injective hrel).cells
      ((mor τ ρ g.symm f.symm g.symm.injective f.symm.injective
        (inverse_rel ρ τ g f hrel)).cells x) = x := by
  have hm : (groupHom ρ τ g f hrel).comp
      (groupHom τ ρ g.symm f.symm (inverse_rel ρ τ g f hrel)) = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with
    | H w =>
        change QuotientGroup.mk (FreeGroup.map g (FreeGroup.map g.symm w)) = QuotientGroup.mk w
        have hw : (FreeGroup.map g).comp (FreeGroup.map g.symm) = MonoidHom.id _ := by
          apply FreeGroup.ext_hom
          intro b
          simp
        exact congrArg (fun h : FreeGroup B →* FreeGroup B =>
          QuotientGroup.mk (h w)) hw
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp_all [PresMorFS.cells_add]
  | single j r =>
      change cells ρ τ g f hrel (cells τ ρ g.symm f.symm
        (inverse_rel ρ τ g f hrel) (Finsupp.single j r)) = _
      rw [cells_single, cells_single, Equiv.apply_symm_apply]
      congr 1
      erw [BlockMor.mapDomainRingHom_comp', hm]
      simp

theorem relabel_generates : FSGenerates (mor ρ τ g f g.injective f.injective hrel) := by
  intro x hx
  let inv := mor τ ρ g.symm f.symm g.symm.injective f.symm.injective
    (inverse_rel ρ τ g f hrel)
  apply Submodule.subset_span
  exact ⟨inv.cells x, inv.cells_cycle x hx, (relabel_cells_inverse ρ τ g f hrel x).symm⟩

end

variable (g : A → B) (hg : Function.Injective g) (f : J ≃ K)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j)) in
theorem paddingRelabel_generates : FSGenerates (mor ρ τ g f hg f.injective hrel) := by
  let σ := FreePadding.rel ρ g
  have hσ : ∀ j, τ (f j) = FreeGroup.map (Equiv.refl B) (σ j) := by
    intro j
    simpa [σ, FreePadding.rel] using hrel j
  let pad := FreePadding.structuralMap ρ g hg
  let relabel := mor σ τ (Equiv.refl B) f (Equiv.refl B).injective f.injective hσ
  have hc : ∀ x, (mor ρ τ g f hg f.injective hrel).cells x = relabel.cells (pad.cells x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
    | single j r =>
        change cells ρ τ g f hrel (Finsupp.single j r) =
          cells σ τ (Equiv.refl B) f hσ
            ((Finsupp.single j r).mapRange (FreePadding.coefficients ρ g) (map_zero _))
        rw [Finsupp.mapRange_single, cells_single, cells_single]
        congr 1
        have hh : groupHom ρ τ g f hrel =
            (groupHom σ τ (Equiv.refl B) f hσ).comp (FreePadding.groupHom ρ g) := by
          apply MonoidHom.ext
          intro z
          induction z using QuotientGroup.induction_on with
          | H w => change QuotientGroup.mk (FreeGroup.map g w) =
              QuotientGroup.mk (FreeGroup.map (Equiv.refl B) (FreeGroup.map g w)); simp
        change MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ τ g f hrel) r =
          MonoidAlgebra.mapDomainRingHom ℤ (groupHom σ τ (Equiv.refl B) f hσ)
            (MonoidAlgebra.mapDomainRingHom ℤ (FreePadding.groupHom ρ g) r)
        rw [BlockMor.mapDomainRingHom_comp', ← hh]
  have hgen := (relabel_generates σ τ (Equiv.refl B) f hσ).comp
    (FreePadding.structuralMap_generates ρ g hg)
  intro x hx
  have hs := hgen x hx
  apply Submodule.span_mono _ hs
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, hy, (hc y).symm⟩

end FiniteChains.PresInclusionFS

namespace FiniteChains.Comb.PresGeneratorRelabel

variable {A B J : Type u} [DecidableEq A] [DecidableEq B] (e : A ≃ B) (ρ : J → FreeGroup A)
  (σ : J → FreeGroup B) (hrel : ∀ j, σ j = FreeGroup.map e (ρ j))

/-! Literal cellular isomorphisms for a bijective change of generator
labels, with two-cell labels fixed. -/

def forward :=
  presInclHom e e.injective ρ σ id hrel

omit [DecidableEq A] [DecidableEq B] in
include hrel in
theorem inverse_rel j : ρ j = FreeGroup.map e.symm (σ j) := by
  simp_all [FreeGroup.map.comp]

def backward :=
  presInclHom e.symm e.symm.injective σ ρ id (inverse_rel e ρ σ hrel)

theorem backward_forward_V x :
    (backward e ρ σ hrel).onV ((forward e ρ σ hrel).onV x) = x :=
  Subsingleton.elim ..

theorem backward_forward_E x :
    (backward e ρ σ hrel).onE ((forward e ρ σ hrel).onE x) = x :=
  e.symm_apply_apply x

theorem backward_forward_F x :
    (backward e ρ σ hrel).onF ((forward e ρ σ hrel).onF x) = x := rfl

end FiniteChains.Comb.PresGeneratorRelabel
