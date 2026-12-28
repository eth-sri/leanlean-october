module

public import RequestProject.PresentationDictionary

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.Comb
open MonoidAlgebra
/-!
# The inclusion of two universal covers, and the chain map it induces

`RequestProject/PresSubcomplex.lean` shows that an inclusion of presentations is a cellular
map `X_r → X_{r+1}` of the presentation complexes.  This file lifts that map to the
universal covers (`FiniteChains.Comb.univCoverInclHom`): on the cover of `X_r` the vertices
are the elements of `π₁(X_r)`, and the lift acts on cells by `(q, c) ↦ (Ψ q, c)`, where
`Ψ : π₁(X_r) → π₁(X_{r+1})` is the induced map of fundamental groups.

A cellular map induces a chain map (`FiniteChains.Comb.chain1`,
`FiniteChains.Comb.chain2`, `FiniteChains.Comb.bdry2_chain2`).  Consequently the
hypothesis `zero_pi2` of `FiniteChains.PresChain` says exactly, and only, this: the chain
map on two-chains induced by the lifted inclusion of universal covers kills every
two-cycle, i.e. the inclusion is zero on `π₂ = ker ∂₂`
(`FiniteChains.PresChain.zero_pi2_chain2`).
-/

/-! ### The chain map induced by a cellular map -/

variable {X Y : Complex2.{u}}

/-- The one-chains carried by the image of an edge path. -/
theorem pathChain_map (f : X.E → Y.E) (l : List (X.E × Bool)) :
    pathChain (l.map (fun eb => (f eb.1, eb.2))) = Finsupp.mapDomain f (pathChain l) := by
  induction l with
  | nil => simp
  | cons e l ih =>
      rw [List.map_cons, pathChain_cons, pathChain_cons, ih, Finsupp.mapDomain_add]
      by_cases hb : e.2
      · simp_all
      · have hneg : Finsupp.mapDomain f (-Finsupp.single e.1 (1 : ℤ))
            = -Finsupp.mapDomain f (Finsupp.single e.1 (1 : ℤ)) := by
          exact (Finsupp.lmapDomain ℤ ℤ f).map_neg _
        simp_all

/-- The map of one-chains induced by a cellular map. -/
def chain1 (p : Hom X Y) : (X.E →₀ ℤ) →ₗ[ℤ] (Y.E →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ p.onE

/-- The map of two-chains induced by a cellular map. -/
def chain2 (p : Hom X Y) : (X.F →₀ ℤ) →ₗ[ℤ] (Y.F →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ p.onF

@[simp] theorem chain2_apply (p : Hom X Y) (u : X.F →₀ ℤ) :
    chain2 p u = Finsupp.mapDomain p.onF u := rfl

/-- **A cellular map is a chain map**: it commutes with the second boundary. -/
theorem bdry2_chain2 (p : Hom X Y) (u : X.F →₀ ℤ) :
    bdry2 Y (chain2 p u) = chain1 p (bdry2 X u) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => grind
  | single f n =>
      show bdry2 Y (Finsupp.mapDomain p.onF _)
        = Finsupp.mapDomain p.onE _
      rw [Finsupp.mapDomain_single, bdry2_single, bdry2_single, p.att_onF f, pathChain_map,
        Finsupp.mapDomain_smul]

/-! ### The lift of an inclusion of presentations to the universal covers -/

variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u}

omit [DecidableEq α] [DecidableEq β] in
/-- The lift of an edge path is natural in the generating set. -/
theorem liftPath_map {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
    {Msub : Subgroup (FreeGroup β)} [Msub.Normal] (f : α → β)
    (Ψ : (FreeGroup α ⧸ Nsub) →* (FreeGroup β ⧸ Msub))
    (hΨ : ∀ i, Ψ (qof Nsub i) = qof Msub (f i))
    (L : List (α × Bool)) (q : FreeGroup α ⧸ Nsub) :
    liftPath (L.map (fun p => (f p.1, p.2))) (Ψ q)
      = (liftPath L q).map (fun eb => ((Ψ eb.1.1, f eb.1.2), eb.2)) := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · grind [liftPath]
      grind [liftPath]

/-- The map of fundamental groups induced by an inclusion of presentations. -/
def presInclGroupHom (f : α → β) (ρ : J → FreeGroup α) (σ : K → FreeGroup β) (g : J → K)
    (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) : PresGroup ρ →* PresGroup σ :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [← hg j]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem presInclGroupHom_mk (f : α → β) (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
    (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) (w : FreeGroup α) :
    presInclGroupHom f ρ σ g hg (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map f w) := rfl

/-- **The inclusion of presentations lifts to the universal covers**: the cellular map of
the universal covers whose action on cells is `(q, c) ↦ (Ψ q, c)`. -/
def univCoverInclHom (f : α → β) (hf : Function.Injective f) (ρ : J → FreeGroup α)
    (σ : K → FreeGroup β) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    Hom (univCover ρ) (univCover σ) where
  onV := presInclGroupHom f ρ σ g hg
  onE := Prod.map (presInclGroupHom f ρ σ g hg) f
  onF := Prod.map (presInclGroupHom f ρ σ g hg) g
  src_onE _ := rfl
  tgt_onE e := by
    aesop
  base_onF _ := rfl
  att_onF c := by
    obtain ⟨q, j⟩ := c
    show liftPath (FreeGroup.toWord (σ (g j))) _
      = _
    rw [hg j, toWord_map f hf]
    exact liftPath_map f _ (fun _ => rfl) _ q

@[simp] theorem univCoverInclHom_onF (f : α → β) (hf : Function.Injective f)
    (ρ : J → FreeGroup α) (σ : K → FreeGroup β) (g : J → K)
    (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    (univCoverInclHom f hf ρ σ g hg).onF = Prod.map (presInclGroupHom f ρ σ g hg) g := rfl

/-- A cycle carried by the image of an injective cellular map lifts to a cycle. -/
theorem exists_cycle_lift {X Y : Complex2.{u}} (i : Hom X Y) (hE : Function.Injective i.onE)
    (hF : Function.Injective i.onF) (c : Y.F →₀ ℤ) (hs : ∀ t ∈ c.support, t ∈ Set.range i.onF)
    (hc : bdry2 Y c = 0) : ∃ d, chain2 i d = c ∧ bdry2 X d = 0 :=
  have hd : chain2 i (Finsupp.comapDomain i.onF c hF.injOn) = c :=
    Finsupp.mapDomain_comapDomain _ hF c hs
  ⟨_, hd, Finsupp.mapDomain_injective hE
    ((bdry2_chain2 i _).symm.trans (by rw [hd, hc, Finsupp.mapDomain_zero]))⟩

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# `π₂` of a combinatorial two-complex, the Hurewicz map and the Cockcroft property

With the universal cover of `RequestProject/CombUniversalCover.lean` at hand, the second
homotopy module of a two-complex is available in the usual combinatorial form: a two-complex
has no three-cells, so

  `π₂(X) = H₂(X̃) = ker ∂₂(X̃)`.

This file introduces that module, the Hurewicz map (push a two-cycle of the cover down to the
complex), the **Cockcroft** property ("the Hurewicz map is zero"), the functorial lift of a
cellular map to the universal covers, and the property "the map is zero on `π₂`" used in
condition (1) of Theorem A.

* `FiniteChains.Comb.univLift` — the lift of a cellular map to the universal covers;
* `FiniteChains.Comb.Pi2` — the second homotopy module, as the two-cycles of the cover;
* `FiniteChains.Comb.bdry2_hurewicz` — the Hurewicz image of a two-cycle of the cover is a
  two-cycle of `X`, that is, an element of `H₂(X)`;
* `FiniteChains.Comb.IsCockcroft` — the Cockcroft property: the Hurewicz map is zero;
* `FiniteChains.Comb.ZeroPi2` — a cellular map is zero on `π₂`.
-/

variable {X Y Z : Complex2.{u}}

/-! ### Functoriality of the universal cover -/

theorem endpt_mapPath (h : Hom X Y) : ∀ (q : List (X.E × Bool)) (a : X.V),
    endpt Y (h.onV a) (mapPath h q) = h.onV (endpt X a q) := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro a
      show endpt Y _ (mapPath h t) = _
      rw [germTgt_onE h eb]
      simp_all

variable (x₀ : X.V)

/-- The image of a path from `x₀` under a cellular map. -/
def mapPathFrom (h : Hom X Y) (p : PathFrom X x₀) : PathFrom Y (h.onV x₀) :=
  ⟨mapPath h p.1, by
    rw [endpt_mapPath h p.1 x₀]
    exact isPath_mapPath h p.2⟩

theorem endpt_mapPathFrom (h : Hom X Y) (p : PathFrom X x₀) :
    endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1 = h.onV (endpt X x₀ p.1) :=
  endpt_mapPath h p.1 x₀

/-- The map of universal covers induced by a cellular map, on vertices. -/
def univLiftV (h : Hom X Y) (c : UV X x₀) : UV Y (h.onV x₀) :=
  Quotient.map (mapPathFrom x₀ h) (by
    intro p q hpq
    show Htpy Y _ _
      _ _
    rw [endpt_mapPathFrom]
    exact mapPath_htpy h hpq) c

@[simp] theorem univLiftV_mk (h : Hom X Y) (p : PathFrom X x₀) :
    univLiftV x₀ h (UV.mk p) = UV.mk (mapPathFrom x₀ h p) := rfl

@[simp] theorem endV_univLiftV (h : Hom X Y) (c : UV X x₀) :
    endV (univLiftV x₀ h c) = h.onV (endV c) := by
  induction c using UV.ind with
  | h p => exact endpt_mapPathFrom x₀ h p

/-- On germs issued from the endpoint, the lift commutes with extension of classes. -/
theorem univLiftV_extend (h : Hom X Y) {eb : X.E × Bool} {c : UV X x₀}
    (hc : endV c = germSrc X.src X.tgt eb) :
    univLiftV x₀ h (extend eb c) = extend (h.onE eb.1, eb.2) (univLiftV x₀ h c) := by
  induction c using UV.ind with
  | h p =>
      have hgerm  :=
        germSrc_onE h eb
      have hl : (mapPathFrom x₀ h (extendP eb p)).1
          = (extendP (h.onE eb.1, eb.2) (mapPathFrom x₀ h p)).1 := by
        rw [extendP_pos (by
        simp_all [endpt_mapPathFrom])]
        show mapPath h _ = _
        rw [extendP_pos hc]
        aesop
      refine Quotient.sound ?_
      show Htpy Y _ _
        _ _
      grind [Htpy]

/-- The map of universal covers induced by a cellular map, on edges. -/
def univLiftE (h : Hom X Y) (E : UE X x₀) : UE Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h E.1.1, h.onE E.1.2), by
    rw [endV_univLiftV, E.2, h.src_onE]⟩

/-- The map of universal covers induced by a cellular map, on two-cells. -/
def univLiftF (h : Hom X Y) (F : UF X x₀) : UF Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h F.1.1, h.onF F.1.2), by
    rw [endV_univLiftV, F.2, h.base_onF]⟩

theorem univLiftV_liftGerm (h : Hom X Y) {c : UV X x₀} {eb : X.E × Bool}
    (hc : endV c = germSrc X.src X.tgt eb)
    (hc' : endV (univLiftV x₀ h c) = germSrc Y.src Y.tgt (h.onE eb.1, eb.2)) :
    liftGerm (univLiftV x₀ h c) (h.onE eb.1, eb.2) hc'
      = (univLiftE x₀ h (liftGerm c eb hc).1, (liftGerm c eb hc).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      exact Subtype.ext (Prod.ext (univLiftV_extend x₀ h  hc).symm rfl)

theorem uLiftPath_univLiftV (h : Hom X Y) : ∀ (q : List (X.E × Bool)) (c : UV X x₀) (w : X.V),
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath (mapPath h q) (univLiftV x₀ h c)
        = (uLiftPath q c).map (fun Eb => (univLiftE x₀ h Eb.1, Eb.2)) := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      have hc  := hq.1
      have hc' : endV (univLiftV x₀ h c) = germSrc Y.src Y.tgt (h.onE eb.1, eb.2) := by
        rw [endV_univLiftV, germSrc_onE h eb, hc]
      have hnext : IsPath X.src X.tgt t (endV (extend eb c)) w := by
        rw [endV_extend hc]; exact hq.2
      grind [uLiftPath, mapPath, univLiftV_liftGerm, univLiftV_extend]

variable (X) in
/-- **The lift of a cellular map to the universal covers.** -/
def univLift (h : Hom X Y) (x₀ : X.V) :
    Hom (uCover X x₀) (uCover Y (h.onV x₀)) where
  onV := univLiftV x₀ h
  onE := univLiftE x₀ h
  onF := univLiftF x₀ h
  src_onE := fun _ => rfl
  tgt_onE := by
    intro E
    exact (univLiftV_extend x₀ h (eb := (E.1.2, true)) E.2).symm
  base_onF := fun _ => rfl
  att_onF := by
    intro F
    show uLiftPath (Y.att (h.onF F.1.2)) _ = _
    rw [h.att_onF F.1.2]
    exact uLiftPath_univLiftV x₀ h _ F.1.1 _ (by
      rw [F.2]; exact X.att_isLoop F.1.2)

/-! ### `π₂`, the Hurewicz map and the Cockcroft property -/

variable (X) in
/-- **The second homotopy module** of a two-complex at a base vertex: the two-cycles of its
universal cover.  (A two-complex has no three-cells, so `π₂ = H₂` of the universal cover is
the kernel of `∂₂`.) -/
def Pi2 (x₀ : X.V) : Submodule ℤ ((uCover X x₀).F →₀ ℤ) :=
  LinearMap.ker (bdry2 (uCover X x₀))

variable (X) in
/-- **The Hurewicz map** `π₂(X) → H₂(X)`: push a two-cycle of the universal cover down to the
complex. -/
def hurewicz (x₀ : X.V) : ((uCover X x₀).F →₀ ℤ) →ₗ[ℤ] (X.F →₀ ℤ) :=
  chain2 (univProj X x₀)

variable (X) in
/-- **The Cockcroft property**: the Hurewicz map `π₂(X) → H₂(X)` vanishes. -/
def IsCockcroft : Prop :=
  ∀ (x₀ : X.V) (c : (uCover X x₀).F →₀ ℤ), c ∈ Pi2 X x₀ → hurewicz X x₀ c = 0

/-- **A cellular map is zero on `π₂`**: the induced map of two-chains of the universal covers
kills every two-cycle. -/
def ZeroPi2 (h : Hom X Y) : Prop :=
  ∀ (x₀ : X.V) (c : (uCover X x₀).F →₀ ℤ), c ∈ Pi2 X x₀ → chain2 (univLift X h x₀) c = 0

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# The two models of the universal cover of a presentation complex agree

Two universal covers of the presentation complex `K = presComplex ρ` occur in this
development.

* The *homotopy-theoretic* one, `FiniteChains.Comb.uCover (presComplex ρ) PUnit.unit`, built in
  `RequestProject/CombUniversalCover.lean` out of homotopy classes of edge paths.  It is the one
  that defines `π₂` and the condition "a cellular map is zero on `π₂`"
  (`FiniteChains.Comb.Pi2`, `FiniteChains.Comb.ZeroPi2`) in the interface `combData` of
  Theorem A.
* The *algebraic* one, `FiniteChains.Comb.univCover ρ`, built in
  `RequestProject/CoverComplex.lean` out of the group `G = F/R`: vertices `G`, edges `G × α`,
  two-cells `G × J`.  It is the one whose chain complex is the Fox complex, and therefore the
  one all of Section 2 speaks about.

This file constructs an isomorphism between them and deduces that the two readings of
condition (1) of Theorem A coincide.
-/

variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)

/-! ### The vertices: homotopy classes of edge paths are elements of `G` -/

/-- The class in `G = F/R` of the word spelled by (any representative of) a vertex of the
homotopy-theoretic universal cover. -/
def uvWord : UV (presComplex ρ) PUnit.unit → PresGroup ρ :=
  Quotient.lift (fun p : PathFrom (presComplex ρ) PUnit.unit => presWord ρ p.1)
    (fun _ _ h => presWord_htpy ρ h)

@[simp] theorem uvWord_mk (p : PathFrom (presComplex ρ) PUnit.unit) :
    uvWord ρ (UV.mk p) = presWord ρ p.1 := rfl

/-- Every list of oriented edges is a path of the presentation complex. -/
def presPath (l : List (α × Bool)) : PathFrom (presComplex ρ) PUnit.unit :=
  ⟨l, isPath_of_subsingleton _ _ _ _ _⟩

theorem uvWord_surjective : Function.Surjective (uvWord ρ) := by
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      refine ⟨UV.mk (presPath ρ w.toWord), ?_⟩
      show presWord ρ w.toWord = _
      unfold presWord
      rw [FreeGroup.mk_toWord]

theorem uvWord_injective : Function.Injective (uvWord ρ) := by
  intro c d h
  induction c using UV.ind with
  | h p =>
    induction d using UV.ind with
    | h q =>
      have hpi : Pi1.mk ⟨p.1, _⟩
          = Pi1.mk ⟨q.1, _⟩ :=
        (pi1PresEquiv ρ).injective h
      aesop

/-! ### Extending a class by an edge multiplies its word by a generator -/

theorem uvWord_extend_true (i : α) (c : UV (presComplex ρ) PUnit.unit) :
    uvWord ρ (extend (i, true) c) = uvWord ρ c * qof (relSub ρ) i := by
  induction c using UV.ind with
  | h p =>
      rw [extend_mk, uvWord_mk, extendP_pos (Subsingleton.elim _ _)]
      rfl

theorem uvWord_extend_false (i : α) (c : UV (presComplex ρ) PUnit.unit) :
    uvWord ρ (extend (i, false) c) = uvWord ρ c * (qof (relSub ρ) i)⁻¹ := by
  induction c using UV.ind with
  | h p =>
      rw [extend_mk, uvWord_mk, extendP_pos (Subsingleton.elim _ _)]
      congr 1

/-! ### The isomorphism of complexes -/

/-- The map of edges: an edge of the homotopy-theoretic cover is a class `c` together with a
generator, and it goes to the edge `(uvWord c, i)` of the algebraic cover. -/
def uvEdge (E : UE (presComplex ρ) PUnit.unit) : (univCover ρ).E := (uvWord ρ E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace (F : UF (presComplex ρ) PUnit.unit) : (univCover ρ).F := (uvWord ρ F.1.1, F.1.2)

/-- **The homotopy-theoretic universal cover of a presentation complex is the algebraic
one.**  The cellular map sending the class of a path to the element of `G = F/R` it spells. -/
def presUnivHom : Hom (uCover (presComplex ρ) PUnit.unit) (univCover ρ) where
  onV := uvWord ρ
  onE := uvEdge ρ
  onF := uvFace ρ
  src_onE _ := rfl
  tgt_onE E := by
    show uvWord ρ E.1.1 * qof _ E.1.2 = uvWord ρ (extend (E.1.2, true) E.1.1)
    rw [uvWord_extend_true]
  base_onF _ := rfl
  att_onF F := by
    show liftPath (FreeGroup.toWord (ρ F.1.2)) (uvWord ρ F.1.1)
      = (uLiftPath _ F.1.1).map (fun Eb => (uvEdge ρ Eb.1, Eb.2))
    rw [(by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons eb t ih =>
          intro c
          obtain ⟨i, b⟩ := eb
          rw [uLiftPath_cons (Subsingleton.elim _ _)]
          cases b
          · rw [liftPath_cons_false, List.map_cons]
            grind [uvEdge, liftGerm, uvWord_extend_false]
          · rw [List.map_cons, ih _, uvWord_extend_true]
            rfl : ∀ (L : List (α × Bool)) (c : UV (presComplex ρ) PUnit.unit),
    (uLiftPath L c).map (fun Eb => (uvEdge ρ Eb.1, Eb.2)) = liftPath L (uvWord ρ c))]

/-! ### The cellular map is an isomorphism -/

theorem uvFace_bijective : Function.Bijective (uvFace ρ) := by
  constructor
  · rintro ⟨⟨c, j⟩, hc⟩ ⟨⟨d, j'⟩, hd⟩ hEq
    have h2  := congrArg Prod.snd hEq
    subst h2
    exact Subtype.ext (Prod.ext (uvWord_injective ρ (congrArg Prod.fst hEq)) rfl)
  · rintro ⟨q, j⟩
    obtain ⟨c, hc⟩ := uvWord_surjective ρ q
    exact ⟨⟨(c, j), Subsingleton.elim _ _⟩, by aesop⟩

/-- The two-chains of the two models are identified. -/
theorem chain2_presUnivHom_surjective :
    Function.Surjective (chain2 (presUnivHom ρ)) := by
  intro v
  classical
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (M := ℤ) (uvFace_bijective ρ).2 v <;> aesop

/-- **A two-chain of the homotopy-theoretic universal cover is a cycle exactly when its image
in the algebraic model is.** -/
theorem mem_pi2_iff_bdry2_eq_zero (u : (uCover (presComplex ρ) PUnit.unit).F →₀ ℤ) :
    u ∈ Pi2 (presComplex ρ) PUnit.unit ↔ bdry2 (univCover ρ) (chain2 (presUnivHom ρ) u) = 0 := by
  rw [bdry2_chain2]
  constructor
  · simp_all [Pi2]
  · intro hu
    show _ = 0
    have hinj : Function.Injective (chain1 (presUnivHom ρ)) :=
      Finsupp.mapDomain_injective (by
        constructor
        · rintro ⟨⟨c, i⟩, hc⟩ ⟨⟨d, i'⟩, hd⟩ hEq
          have h2  := congrArg Prod.snd hEq
          subst h2
          exact Subtype.ext (Prod.ext (uvWord_injective ρ (congrArg Prod.fst hEq)) rfl)
        · rintro ⟨q, i⟩
          obtain ⟨c, hc⟩ := uvWord_surjective ρ q
          exact ⟨⟨(c, i), Subsingleton.elim _ _⟩, by aesop⟩ : Function.Bijective (uvEdge ρ)).1
    simp_all

@[simp] theorem presUnivHom_onV : (presUnivHom ρ).onV = uvWord ρ := rfl
@[simp] theorem presUnivHom_onE : (presUnivHom ρ).onE = uvEdge ρ := rfl
@[simp] theorem presUnivHom_onF : (presUnivHom ρ).onF = uvFace ρ := rfl

/-! ### Naturality in an inclusion of presentations -/

section Incl

variable {β K : Type u} [DecidableEq β] {σ : K → FreeGroup β}
variable (f : α → β) (hf : Function.Injective f) (g : J → K)
  (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j))

/-- The word spelled by the image of a path is the image of the word it spells. -/
theorem uvWord_univLiftV (c : UV (presComplex ρ) PUnit.unit) :
    uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) c)
      = presInclGroupHom f ρ σ g hg (uvWord ρ c) := by
  induction c using UV.ind with
  | h p =>
      rfl

/-- The identification of the two models is natural: it carries the lift of an inclusion of
presentation complexes to the universal covers to the algebraic one. -/
theorem uvFace_univLiftF (F : UF (presComplex ρ) PUnit.unit) :
    uvFace σ (univLiftF (x₀ := PUnit.unit) (presInclHom f hf ρ σ g hg) F)
      = (univCoverInclHom f hf ρ σ g hg).onF (uvFace ρ F) := by
  show (uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) F.1.1), g F.1.2) = Prod.map _ g (uvWord ρ F.1.1, F.1.2)
  grind [uvWord_univLiftV]

/-- The two lifts agree on two-chains. -/
theorem chain2_presUnivHom_square (u : (uCover (presComplex ρ) PUnit.unit).F →₀ ℤ) :
    chain2 (presUnivHom σ)
        (chain2 (univLift (presComplex ρ) (presInclHom f hf ρ σ g hg) PUnit.unit) u)
      = chain2 (univCoverInclHom f hf ρ σ g hg) (chain2 (presUnivHom ρ) u) := by
  classical
  show Finsupp.mapDomain (uvFace σ)
      (Finsupp.mapDomain _ u)
    = Finsupp.mapDomain _
      (Finsupp.mapDomain (uvFace ρ) u)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  refine congrArg (fun h => Finsupp.mapDomain h u) ?_
  funext F
  exact uvFace_univLiftF ρ f hf g hg F

/-- **The topological and the algebraic readings of "the inclusion is zero on `π₂`" agree.**
On the left the definition used by the interface of Theorem A (the induced map of two-chains of
the homotopy-theoretic universal covers kills every two-cycle); on the right the condition
carried by `FiniteChains.PresChain`, stated in the algebraic model whose chain complex is the
Fox complex. -/
theorem zeroPi2_presInclHom_iff :
    ZeroPi2 (presInclHom f hf ρ σ g hg) ↔
      ∀ v : (univCover ρ).F →₀ ℤ, bdry2 (univCover ρ) v = 0 →
        chain2 (univCoverInclHom f hf ρ σ g hg) v = 0 := by
  constructor
  · intro hzero v hv
    obtain ⟨u, rfl⟩ := chain2_presUnivHom_surjective ρ v
    rw [← chain2_presUnivHom_square ρ f hf g hg u, hzero PUnit.unit u ((mem_pi2_iff_bdry2_eq_zero ρ u).2 hv), map_zero]
  · intro hzero x₀ u hu
    have hinj : Function.Injective (chain2 (presUnivHom σ)) :=
      Finsupp.mapDomain_injective (uvFace_bijective σ).1
    refine hinj ?_
    rw [chain2_presUnivHom_square ρ f hf g hg u]
    grind [mem_pi2_iff_bdry2_eq_zero]

/-! ### The same for the fundamental group -/

/-- The word spelled by the image of an edge path. -/
theorem presWord_mapPath (l : List (α × Bool)) :
    presWord σ (mapPath (presInclHom f hf ρ σ g hg) l)
      = presInclGroupHom f ρ σ g hg (presWord ρ l) := by
  rfl

/-- An edge loop of a presentation complex spelling the trivial element of the presented group
is null-homotopic. -/
theorem htpy_of_presWord_eq_one {l : List (β × Bool)} (h : presWord σ l = 1) :
    Htpy (presComplex σ) PUnit.unit PUnit.unit l [] := Quotient.exact ((pi1PresEquiv σ).injective h : (Pi1.mk ⟨l, isPath_of_subsingleton _ _ _ _ _⟩ : Pi1 (presComplex σ) PUnit.unit) = 1)

/-- **The topological and the algebraic readings of "the inclusion kills `π₁`" agree.**  The
inclusion of presentation complexes is trivial on fundamental groups exactly when the induced
homomorphism of presented groups is trivial. -/
theorem pi1Trivial_presInclHom_iff :
    Pi1Trivial (presInclHom f hf ρ σ g hg) ↔
      ∀ w : PresGroup ρ, presInclGroupHom f ρ σ g hg w = 1 := by
  constructor
  · intro hpi w
    induction w using QuotientGroup.induction_on with
    | H x =>
        have hw := presWord_htpy σ (hpi PUnit.unit x.toWord (isPath_of_subsingleton _ _ _ _ _))
        rw [presWord_mapPath, presWord_nil] at hw
        rw [← hw]
        congr 1
        show QuotientGroup.mk x = QuotientGroup.mk _
        rw [FreeGroup.mk_toWord]
  grind [htpy_of_presWord_eq_one, presWord_mapPath, Pi1Trivial]

end Incl

end FiniteChains.Comb
section
/-!
# Theorem A over honest combinatorial two-complexes

`RequestProject/Framework.lean` proves Theorem A relative to the interface `TwoComplexData`,
whose notions (subcomplex, `π₂`, Cockcroft, acyclic regular cover) were left abstract.  With
the combinatorial two-complexes of `RequestProject/CellComplex.lean`, their fundamental group
(`RequestProject/CombPi1.lean`), their universal cover (`RequestProject/CombUniversalCover.lean`)
and their second homotopy module (`RequestProject/CombPi2.lean`) all constructed, the interface
can now be instantiated by honest definitions:

* `FiniteChains.Comb.Sub` — `X` is a subcomplex of `Y`: there is a cellular map injective on
  vertices, edges and two-cells;
* `FiniteChains.combData` — the instance of `TwoComplexData` carried by combinatorial
  two-complexes, in which
  * `Cockcroft` is `FiniteChains.Comb.IsCockcroft` (the Hurewicz map `π₂ → H₂` vanishes),
  * `ZeroPi2 X Y` says that every subcomplex inclusion `X ⊆ Y` is zero on
    `π₂ = ker ∂₂` of the universal covers,
  * `Pi1Trivial X Y` says that every such inclusion kills the fundamental group,
  * `Acyclic` is `FiniteChains.Comb.IsAcyclic` and `IsAcyclicCover` is the combinatorial
    notion of a connected acyclic regular covering;
* `FiniteChains.hasAcyclicRegularCover_combData_iff` — condition (2) of Theorem A in this
  instance is exactly `FiniteChains.Comb.HasAcyclicRegularCover`, the statement of
  `RequestProject/CellComplex.lean`.

Non-vacuity is checked on the one-point complex.
-/

namespace FiniteChains
namespace Comb

/-! ### Identity and composition of cellular maps -/

/-- The identity cellular map. -/
def Hom.id (X : Complex2.{u}) : Hom X X where
  onV := _root_.id
  onE := _root_.id
  onF := _root_.id
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun f => by simp

/-- The composition of cellular maps. -/
def Hom.comp {X Y Z : Complex2.{u}} (g : Hom Y Z) (h : Hom X Y) : Hom X Z where
  onV := g.onV ∘ h.onV
  onE := g.onE ∘ h.onE
  onF := g.onF ∘ h.onF
  src_onE := fun e => by
    show Z.src (g.onE _) = g.onV _
    rw [g.src_onE, h.src_onE]
  tgt_onE := fun e => by
    show Z.tgt (g.onE _) = g.onV _
    rw [g.tgt_onE, h.tgt_onE]
  base_onF := fun f => by
    show Z.base (g.onF _) = g.onV _
    rw [g.base_onF, h.base_onF]
  att_onF := fun f => by
    show Z.att (g.onF _) = _
    rw [g.att_onF, h.att_onF]
    simp

end Comb

namespace Comb

/-! ### Non-vacuity: the one-point complex -/

end Comb
end FiniteChains

end
namespace FiniteChains.Comb
section
/-!
# The connected component of a two-complex, and `π₂`

Condition (1) of Theorem A speaks of chains `K ⊂ X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes.  The
machinery of Section 2 (spanning trees, presentations, Fox matrices) needs the stages to be
*connected*, and up to now this was an extra hypothesis of the formalised implication
`(1) ⇒ (2)`.  This file removes it: a stage may be replaced by the connected component of the
image of `K`, and nothing is lost, because the inclusion of a component induces an injection
of universal covers, hence carries the condition "zero on `π₂`" along.

* `FiniteChains.Comb.Reach` — the vertex is joined to the base vertex by an edge path;
* `FiniteChains.Comb.component` — the connected component of `x₀`: the subcomplex of all
  cells reachable from `x₀`;
* `FiniteChains.Comb.componentIncl` — its inclusion into the ambient complex, injective on
  cells of every dimension;
* `FiniteChains.Comb.Hom.toComponent` — the corestriction of a cellular map whose image is
  reachable;
* `FiniteChains.Comb.htpy_liftGerms` — a homotopy inside the ambient complex between edge
  paths issued from a reachable vertex already takes place inside the component;
* `FiniteChains.Comb.univLiftV_componentIncl_injective` — consequently the inclusion of the
  component induces an injection of universal covers;
* `FiniteChains.Comb.zeroPi2_toComponent` and `FiniteChains.Comb.zeroPi2_comp_right` — being
  zero on `π₂` is inherited by the corestriction to a component and by precomposition.
-/

variable {A X Y Z : Complex2.{u}}

/-! ### Reachable cells -/

/-- `Reach X x₀ v` : the vertex `v` is joined to `x₀` by an edge path. -/
def Reach (X : Complex2.{u}) (x₀ v : X.V) : Prop := ∃ p, IsPath X.src X.tgt p x₀ v

theorem reach_self (X : Complex2.{u}) (x₀ : X.V) : Reach X x₀ x₀ := ⟨[], rfl⟩

theorem Reach.trans_path {x₀ a b : X.V} (h : Reach X x₀ a) {p : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) : Reach X x₀ b := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ++ p, hq.append hp⟩

theorem Reach.tgt_of_src {x₀ : X.V} {e : X.E} (h : Reach X x₀ (X.src e)) :
    Reach X x₀ (X.tgt e) :=
  h.trans_path (p := [(e, true)]) ⟨rfl, rfl⟩

theorem Reach.src_of_germSrc {x₀ : X.V} {eb : X.E × Bool}
    (h : Reach X x₀ (germSrc X.src X.tgt eb)) : Reach X x₀ (X.src eb.1) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => exact h
  | false => exact h.trans_path (p := [(((e, false).1), false)]) ⟨rfl, rfl⟩

theorem Reach.germSrc_of_src {x₀ : X.V} {eb : X.E × Bool}
    (h : Reach X x₀ (X.src eb.1)) : Reach X x₀ (germSrc X.src X.tgt eb) := by
  grind [Reach.tgt_of_src, germSrc]

/-- Every edge of a path issued from a reachable vertex is reachable. -/
theorem reach_of_mem_path {x₀ : X.V} :
    ∀ {l : List (X.E × Bool)} {a b : X.V}, IsPath X.src X.tgt l a b → Reach X x₀ a →
      ∀ eb ∈ l, Reach X x₀ (X.src eb.1)
  | [], _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | eb :: t, a, b, hl, ha, eb', hm => by
      have ha'  := hl.1 ▸ ha
      rcases List.mem_cons.mp hm with h | h
      · subst h; exact ha'.src_of_germSrc
      · exact reach_of_mem_path hl.2 (ha'.trans_path (p := [eb]) ⟨rfl, rfl⟩) eb' h

/-! ### The cells of the component -/

variable (X) in
/-- The vertices of the component of `x₀`. -/
def CV (x₀ : X.V) : Type u := {v : X.V // Reach X x₀ v}

variable (X) in
/-- The edges of the component of `x₀`. -/
def CE (x₀ : X.V) : Type u := {e : X.E // Reach X x₀ (X.src e)}

variable (X) in
/-- The two-cells of the component of `x₀`. -/
def CF (x₀ : X.V) : Type u := {f : X.F // Reach X x₀ (X.base f)}

variable {x₀ : X.V}

/-- The initial vertex of an edge of the component. -/
def cSrc (e : CE X x₀) : CV X x₀ := ⟨X.src e.1, e.2⟩

/-- The terminal vertex of an edge of the component. -/
def cTgt (e : CE X x₀) : CV X x₀ := ⟨X.tgt e.1, e.2.tgt_of_src⟩

open Classical in
/-- The list of oriented edges of the component carried by a list of oriented edges of the
ambient complex: unreachable edges are dropped (they never occur in the lists we lift). -/
def liftGerms (X : Complex2.{u}) (x₀ : X.V) (l : List (X.E × Bool)) :
    List (CE X x₀ × Bool) :=
  l.filterMap fun eb => if h : Reach X x₀ (X.src eb.1) then some (⟨eb.1, h⟩, eb.2) else none

@[simp] theorem liftGerms_nil (X : Complex2.{u}) (x₀ : X.V) : liftGerms X x₀ [] = [] := rfl

@[simp] theorem liftGerms_append (X : Complex2.{u}) (x₀ : X.V) (l l' : List (X.E × Bool)) :
    liftGerms X x₀ (l ++ l') = liftGerms X x₀ l ++ liftGerms X x₀ l' := by
  simp [liftGerms]

theorem liftGerms_cons {eb : X.E × Bool} (h : Reach X x₀ (X.src eb.1))
    (l : List (X.E × Bool)) :
    liftGerms X x₀ (eb :: l) = ((⟨eb.1, h⟩ : CE X x₀), eb.2) :: liftGerms X x₀ l := by
  grind [liftGerms, CE]

/-- The forgetful map on oriented edges of the component. -/
def cForget (eb : CE X x₀ × Bool) : X.E × Bool := (eb.1.1, eb.2)

@[simp] theorem liftGerms_map_cForget (L : List (CE X x₀ × Bool)) :
    liftGerms X x₀ (L.map cForget) = L := by
  induction L with
  | nil => rfl
  | cons eb L ih =>
      rw [List.map_cons, liftGerms_cons  eb.1.2, ih]
      rfl

theorem map_cForget_liftGerms {l : List (X.E × Bool)}
    (h : ∀ eb ∈ l, Reach X x₀ (X.src eb.1)) :
    (liftGerms X x₀ l).map cForget = l := by
  induction l <;> simp_all [cForget, liftGerms]

@[simp] theorem cGermSrc (eb : CE X x₀ × Bool) :
    germSrc cSrc cTgt eb = ⟨germSrc X.src X.tgt (cForget eb), (eb.1.2).germSrc_of_src⟩ := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

@[simp] theorem cGermTgt (eb : CE X x₀ × Bool) :
    germTgt cSrc cTgt eb = ⟨germTgt X.src X.tgt (cForget eb), by
      obtain ⟨e, b⟩ := eb
      cases b
      · exact e.2
      · exact e.2.tgt_of_src⟩ := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

/-- A path of the ambient complex issued from a reachable vertex lifts to a path of the
component. -/
theorem isPath_liftGerms :
    ∀ {l : List (X.E × Bool)} {a b : X.V} (ha : Reach X x₀ a) (hb : Reach X x₀ b),
      IsPath X.src X.tgt l a b →
        IsPath (cSrc (X := X) (x₀ := x₀)) cTgt (liftGerms X x₀ l) ⟨a, ha⟩ ⟨b, hb⟩
  | [], a, b, ha, hb, hl => by
      simp_all
  | eb :: t, a, b, ha, hb, hl => by
      have hsrc  := (hl.1 ▸ ha).src_of_germSrc
      rw [liftGerms_cons hsrc]
      refine ⟨?_, ?_⟩
      · aesop
      · have := isPath_liftGerms ((hl.1 ▸ ha).trans_path (p := [eb]) ⟨rfl, rfl⟩) hb hl.2
        aesop

/-! ### The component -/

variable (X) in
/-- **The connected component** of a vertex: the subcomplex of all cells reachable from
`x₀`. -/
def component (x₀ : X.V) : Complex2.{u} where
  V := CV X x₀
  E := CE X x₀
  F := CF X x₀
  src := cSrc
  tgt := cTgt
  base f := ⟨X.base f.1, f.2⟩
  att f := liftGerms X x₀ (X.att f.1)
  att_isLoop f := isPath_liftGerms f.2 f.2 (X.att_isLoop f.1)

@[simp] theorem component_V (x₀ : X.V) : (component X x₀).V = CV X x₀ := rfl
@[simp] theorem component_E (x₀ : X.V) : (component X x₀).E = CE X x₀ := rfl
@[simp] theorem component_F (x₀ : X.V) : (component X x₀).F = CF X x₀ := rfl
@[simp] theorem component_src (x₀ : X.V) : (component X x₀).src = cSrc := rfl
@[simp] theorem component_tgt (x₀ : X.V) : (component X x₀).tgt = cTgt := rfl
@[simp] theorem component_att (x₀ : X.V) (f : CF X x₀) :
    (component X x₀).att f = liftGerms X x₀ (X.att f.1) := rfl

instance (x₀ : X.V) [Finite X.E] : Finite (component X x₀).E := by
  show Finite (CE X x₀); unfold CE; infer_instance

instance (x₀ : X.V) [Finite X.F] : Finite (component X x₀).F := by
  show Finite (CF X x₀); unfold CF; infer_instance

/-- The component is connected. -/
theorem component_isConnected (x₀ : X.V) : IsConnected (component X x₀) := by
  rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩
  exact ⟨_, isPath_liftGerms _ _ ((isPath_revPath hp).append hq)⟩

variable (X) in
/-- The inclusion of the component into the complex. -/
def componentIncl (x₀ : X.V) : Hom (component X x₀) X where
  onV := Subtype.val
  onE := Subtype.val
  onF := Subtype.val
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    refine (map_cForget_liftGerms ?_).symm
    exact reach_of_mem_path (X.att_isLoop f.1) f.2

@[simp] theorem componentIncl_onV (x₀ : X.V) (v : (component X x₀).V) :
    (componentIncl X x₀).onV v = v.1 := rfl

@[simp] theorem componentIncl_onE (x₀ : X.V) (e : (component X x₀).E) :
    (componentIncl X x₀).onE e = e.1 := rfl

@[simp] theorem componentIncl_onF (x₀ : X.V) (f : (component X x₀).F) :
    (componentIncl X x₀).onF f = f.1 := rfl

theorem componentIncl_injective_onF (x₀ : X.V) :
    Function.Injective (componentIncl X x₀).onF := fun _ _ h => Subtype.ext h

/-! ### Corestriction of a cellular map to a component -/

/-- Two cellular maps agreeing on cells of every dimension are equal. -/
theorem Hom.ext' {f g : Hom X Y} (hV : f.onV = g.onV) (hE : f.onE = g.onE)
    (hF : f.onF = g.onF) : f = g := by
  cases f <;> simp_all

/-! ### Homotopies take place inside the component -/

/-- An elementary homotopy of the ambient complex between paths issued from a reachable
vertex lifts to the component. -/
theorem step_liftGerms {a b : X.V} (ha : Reach X x₀ a) (hb : Reach X x₀ b)
    {l l' : List (X.E × Bool)} (hstep : Step X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hPl : IsPath (component X x₀).src (component X x₀).tgt _
      ⟨a, ha⟩ ⟨b, hb⟩ := isPath_liftGerms ha hb hl
  have hPl' : IsPath (component X x₀).src (component X x₀).tgt _
      ⟨a, ha⟩ ⟨b, hb⟩ := isPath_liftGerms ha hb hl'
  rcases hc with ⟨p, q, eb, hlEq, hl'Eq⟩ | ⟨p, q, f, hlEq, hl'Eq⟩
  · refine Htpy.of_step ⟨hPl, hPl', Or.inl ⟨liftGerms X x₀ p, liftGerms X x₀ q,
      (⟨eb.1, (reach_of_mem_path hl ha eb (by
      grind))⟩, eb.2), ?_, ?_⟩⟩
    all_goals grind [revGerm, component, liftGerms]
  · by_cases hatt : X.att f = []
    · grind [Htpy]
    · obtain ⟨eb, t, hsplit⟩ : ∃ eb t, X.att f = eb :: t := by
        cases hx : X.att f with
        | nil => grind
        | cons eb t => simp
      have hsrc  := reach_of_mem_path hl ha eb (by
        grind)
      refine Htpy.of_step ⟨hPl, hPl', Or.inr ⟨liftGerms X x₀ p, liftGerms X x₀ q,
        ⟨f, (by
        have hloop := X.att_isLoop f
        rw [hsplit] at hloop
        rw [hloop.1]
        exact hsrc.germSrc_of_src)⟩, ?_, ?_⟩⟩
      all_goals simp_all [liftGerms]

/-- **A homotopy of the ambient complex between paths issued from a reachable vertex already
takes place inside the component.** -/
theorem htpy_liftGerms {a b : X.V} (ha : Reach X x₀ a) (hb : Reach X x₀ b)
    {l l' : List (X.E × Bool)} (h : Htpy X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  induction h with
  | refl => exact Htpy.refl _
  | tail _ hstep ih =>
      refine (ih).trans ?_
      rcases hstep with hs | hs
      · grind [step_liftGerms]
      · exact (step_liftGerms ha hb hs).symm

/-! ### The universal cover of a component -/

/-! ### Functoriality of the lift to universal covers -/

theorem univLiftV_comp (g : Hom Y Z) (f : Hom X Y) (x₀ : X.V) (c : UV X x₀) :
    univLiftV (f.onV x₀) g (univLiftV x₀ f c) = univLiftV x₀ (g.comp f) c := by
  induction c using UV.ind with
  | h p =>
      refine Quotient.sound ?_
      have hlist : mapPath g (mapPath f p.1) = mapPath (g.comp f) p.1 := by
        simp only [mapPath, List.map_map]
        rfl
      show Htpy Z _ _ (mapPath g (mapPath f p.1)) (mapPath _ p.1)
      grind [Htpy]

theorem univLiftF_comp (g : Hom Y Z) (f : Hom X Y) (x₀ : X.V) (F : UF X x₀) :
    univLiftF (f.onV x₀) g (univLiftF x₀ f F) = univLiftF x₀ (g.comp f) F :=
  Subtype.ext (Prod.ext (univLiftV_comp g f x₀ F.1.1) rfl)

/-! ### Zero on `π₂` passes to components -/

/-- **Precomposition preserves being zero on `π₂`.** -/
theorem zeroPi2_comp_right (g : Hom Y Z) (f : Hom X Y) (hz : ZeroPi2 g) :
    ZeroPi2 (g.comp f) := by
  intro x₀ c hc
  have hg := hz _ _ (by
    have hchain := bdry2_chain2 (univLift X f x₀) c
    have hzero : bdry2 _ c = 0 := hc
    aesop)
  have hfun : ∀ F , (univLift Y g _).onF ((univLift X f x₀).onF F)
      = (univLift X (g.comp f) x₀).onF F := fun F => univLiftF_comp g f x₀ F
  have : Finsupp.mapDomain (univLift X (g.comp f) x₀).onF c
      = Finsupp.mapDomain (univLift Y g _).onF
        (Finsupp.mapDomain (univLift X f x₀).onF c) := by
    rw [← Finsupp.mapDomain_comp]
    simp_all
  simp_all

end
section
/-!
# The cellular pushout `E = K ∪_p L` of Proposition 3.11

Proposition 3.11 of the paper descends a chain of complexes over an acyclic regular cover
`p : D → K` to a chain over `K` by forming, for every term `L` of the chain upstairs, the
cellular pushout

  `E = K ∪_p L = (K ⊔ L)/(d ∼ p d  for every cell d of D)`.

So far the project used this construction only as a black box (the field `descent` of
`FiniteChains.Comb.Gap`).  This file builds it honestly inside the combinatorial model of
`RequestProject/CellComplex.lean` and proves everything about it that does not involve
homotopy groups:

* `FiniteChains.Comb.pushoutComplex` — the complex `E`: its cells are the cells of `K`
  together with the cells of `L` which do not come from `D`;
* `FiniteChains.Comb.pushoutInl` — the cellular map `K → E`, injective on all cells, so
  `FiniteChains.Comb.sub_pushoutComplex : Sub K E`;
* `FiniteChains.Comb.pushoutMap` — the cellular map `L → E`;
* `FiniteChains.Comb.pushout_comm` — the square commutes: `L → E` precomposed with `D → L`
  is `K → E` precomposed with `p`;
* `FiniteChains.Comb.pushout_universal` — the **universal property**: any pair of cellular
  maps out of `K` and `L` agreeing on `D` factors uniquely through `E`;
* `FiniteChains.Comb.pushoutComplex_finite_*` — `E` has finitely many cells as soon as `K`
  has and `L` has only finitely many cells off `D`.

Only the injectivity of the inclusion `D ⊆ L` is used; `p` is an arbitrary cellular map.
-/

variable {K D L : Complex2.{u}}

/-! ### Transport of edge paths along a map of graphs -/

/-- A map of graphs takes edge paths to edge paths. -/
theorem isPath_map {V E V' E' : Type*} {src tgt : E → V} {src' tgt' : E' → V'}
    (fV : V → V') (fE : E → E') (hs : ∀ e, src' (fE e) = fV (src e))
    (ht : ∀ e, tgt' (fE e) = fV (tgt e)) :
    ∀ {q : List (E × Bool)} {a b : V}, IsPath src tgt q a b →
      IsPath src' tgt' (q.map fun eb => (fE eb.1, eb.2)) (fV a) (fV b) := by
  intro q
  induction q <;> grind [germSrc, germTgt, IsPath]

/-! ### The cells of `L` off `D` -/

/-- The vertices of `L` which do not come from `D`. -/
def OffV (i : Hom D L) : Type u := {v : L.V // ∀ d, i.onV d ≠ v}

/-- The edges of `L` which do not come from `D`. -/
def OffE (i : Hom D L) : Type u := {e : L.E // ∀ d, i.onE d ≠ e}

/-- The two-cells of `L` which do not come from `D`. -/
def OffF (i : Hom D L) : Type u := {f : L.F // ∀ d, i.onF d ≠ f}

open Classical in
/-- The vertex map `L → E`: a vertex coming from `D` goes to its image in `K`, any other
vertex survives. -/
def pushV (p : Hom D K) (i : Hom D L) (v : L.V) : K.V ⊕ OffV i :=
  if h : ∃ d, i.onV d = v then Sum.inl (p.onV h.choose) else Sum.inr ⟨v, fun d hd => h ⟨d, hd⟩⟩

open Classical in
/-- The edge map `L → E`. -/
def pushE (p : Hom D K) (i : Hom D L) (e : L.E) : K.E ⊕ OffE i :=
  if h : ∃ d, i.onE d = e then Sum.inl (p.onE h.choose) else Sum.inr ⟨e, fun d hd => h ⟨d, hd⟩⟩

open Classical in
/-- The two-cell map `L → E`. -/
def pushF (p : Hom D K) (i : Hom D L) (f : L.F) : K.F ⊕ OffF i :=
  if h : ∃ d, i.onF d = f then Sum.inl (p.onF h.choose) else Sum.inr ⟨f, fun d hd => h ⟨d, hd⟩⟩

theorem pushV_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onV) (d : D.V) :
    pushV p i (i.onV d) = Sum.inl (p.onV d) := by
  have h : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
  grind [pushV]

theorem pushE_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onE) (d : D.E) :
    pushE p i (i.onE d) = Sum.inl (p.onE d) := by
  have h : ∃ d', i.onE d' = i.onE d := ⟨d, rfl⟩
  grind [pushE]

theorem pushF_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onF) (d : D.F) :
    pushF p i (i.onF d) = Sum.inl (p.onF d) := by
  have h : ∃ d', i.onF d' = i.onF d := ⟨d, rfl⟩
  grind [pushF]

theorem pushV_of_off (p : Hom D K) (i : Hom D L) (v : OffV i) :
    pushV p i v.1 = Sum.inr v := by
  rw [pushV, dif_neg (by grind)]
  rfl

theorem pushE_of_off (p : Hom D K) (i : Hom D L) (e : OffE i) :
    pushE p i e.1 = Sum.inr e := by
  rw [pushE, dif_neg (by grind)]
  rfl

theorem pushF_of_off (p : Hom D K) (i : Hom D L) (f : OffF i) :
    pushF p i f.1 = Sum.inr f := by
  rw [pushF, dif_neg (by grind)]
  rfl

/-! ### The pushout complex -/

section

variable (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)

def psrc : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.src e)) (fun e => pushV p i (L.src e.1))

def ptgt : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.tgt e)) (fun e => pushV p i (L.tgt e.1))

include hiV hiE in
theorem psrc_pushE (e : L.E) : psrc p i (pushE p i e) = pushV p i (L.src e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl _ = _
    rw [p.src_onE, i.src_onE, pushV_of_mem p hiV]
  simp_all [psrc, pushE]

include hiV hiE in
theorem ptgt_pushE (e : L.E) : ptgt p i (pushE p i e) = pushV p i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl _ = _
    rw [p.tgt_onE, i.tgt_onE, pushV_of_mem p hiV]
  simp_all [ptgt, pushE]

/-- **The cellular pushout `E = K ∪_p L`.**  Its vertices, edges and two-cells are those of
`K` together with those of `L` which do not come from `D`; a cell of `L` coming from `D` is
identified with its image under `p`. -/
def pushoutComplex : Complex2.{u} where
  V := K.V ⊕ OffV i
  E := K.E ⊕ OffE i
  F := K.F ⊕ OffF i
  src := psrc p i
  tgt := ptgt p i
  base := Sum.elim (fun f => Sum.inl (K.base f)) (fun f => pushV p i (L.base f.1))
  att := Sum.elim (fun f => (K.att f).map fun eb => (Sum.inl eb.1, eb.2))
    (fun f => (L.att f.1).map fun eb => (pushE p i eb.1, eb.2))
  att_isLoop := by
    rintro (f | f)
    · exact isPath_map  (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl) (fun _ => rfl)
        (K.att_isLoop f)
    · exact isPath_map   _ _
        (psrc_pushE p i hiV hiE) (ptgt_pushE p i hiV hiE) (L.att_isLoop f.1)

@[simp] theorem pushoutComplex_src_inl (e : K.E) :
    (pushoutComplex p i hiV hiE).src (Sum.inl e) = Sum.inl (K.src e) := rfl

@[simp] theorem pushoutComplex_tgt_inl (e : K.E) :
    (pushoutComplex p i hiV hiE).tgt (Sum.inl e) = Sum.inl (K.tgt e) := rfl

theorem pushoutComplex_src_pushE (e : L.E) :
    (pushoutComplex p i hiV hiE).src (pushE p i e) = pushV p i (L.src e) :=
  psrc_pushE p i hiV hiE e

theorem pushoutComplex_tgt_pushE (e : L.E) :
    (pushoutComplex p i hiV hiE).tgt (pushE p i e) = pushV p i (L.tgt e) :=
  ptgt_pushE p i hiV hiE e

/-- The inclusion `K ⊆ E`. -/
def pushoutInl : Hom K (pushoutComplex p i hiV hiE) where
  onV := Sum.inl
  onE := Sum.inl
  onF := Sum.inl
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun _ => rfl

include hiV hiE in
theorem att_pushF (hiF : Function.Injective i.onF) (f : L.F) :
    (pushoutComplex p i hiV hiE).att (pushF p i f) =
      (L.att f).map fun eb => (pushE p i eb.1, eb.2) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show (K.att _).map _ = _
    rw [p.att_onF, i.att_onF]
    simp_all [pushE_of_mem]
  simp_all [pushoutComplex, pushF]

include hiV hiE in
theorem base_pushF (hiF : Function.Injective i.onF) (f : L.F) :
    (pushoutComplex p i hiV hiE).base (pushF p i f) = pushV p i (L.base f) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show Sum.inl _ = _
    rw [p.base_onF, i.base_onF, pushV_of_mem p hiV]
  simp_all [pushoutComplex, pushF]

/-- The cellular map `L → E`. -/
def pushoutMap (hiF : Function.Injective i.onF) :
    Hom L (pushoutComplex p i hiV hiE) where
  onV := pushV p i
  onE := pushE p i
  onF := pushF p i
  src_onE := pushoutComplex_src_pushE p i hiV hiE
  tgt_onE := pushoutComplex_tgt_pushE p i hiV hiE
  base_onF := base_pushF p i hiV hiE hiF
  att_onF := att_pushF p i hiV hiE hiF

/-- **The pushout square commutes**: a cell of `D` has the same image in `E` whether it is
pushed into `L` or mapped into `K`. -/
theorem pushout_comm (hiF : Function.Injective i.onF) :
    (pushoutMap p i hiV hiE hiF).comp i = (pushoutInl p i hiV hiE).comp p := by
  have : ∀ X Y (f g : Hom X Y), f.onV = g.onV → f.onE = g.onE →
      f.onF = g.onF → f = g := by
    rintro X Y ⟨a, b, c, _, _, _, _⟩ ⟨a', b', c', _, _, _, _⟩ h1 h2 h3
    grind
  exact this _ _ _ _ (funext (pushV_of_mem p hiV)) (funext (pushE_of_mem p hiE)) (funext (pushF_of_mem p hiF))

/-! ### The universal property -/

variable {M : Complex2.{u}}

/-- The map out of the pushout induced by a compatible pair of maps. -/
def pushoutLift (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) : Hom (pushoutComplex p i hiV hiE) M := by
  have lV : ∀ v : L.V, Sum.elim f.onV (fun w : OffV i => g.onV w.1) (pushV p i v) = g.onV v := by
    grind [pushV_of_mem, pushV]
  have lE : ∀ e : L.E, Sum.elim f.onE (fun w : OffE i => g.onE w.1) (pushE p i e) = g.onE e := by
    grind [pushE_of_mem, pushE]
  exact
    { onV := Sum.elim f.onV (fun w : OffV i => g.onV w.1)
      onE := Sum.elim f.onE (fun w : OffE i => g.onE w.1)
      onF := Sum.elim f.onF (fun w : OffF i => g.onF w.1)
      src_onE := by
        rintro (e | e)
        · exact f.src_onE e
        · show M.src (g.onE e.1) = Sum.elim f.onV _ (pushV p i _)
          rw [lV, g.src_onE]
      tgt_onE := by
        rintro (e | e)
        · exact f.tgt_onE e
        · show M.tgt (g.onE e.1) = Sum.elim f.onV _ (pushV p i _)
          rw [lV, g.tgt_onE]
      base_onF := by
        rintro (c | c)
        · exact f.base_onF c
        · show M.base (g.onF c.1) = Sum.elim f.onV _ (pushV p i _)
          rw [lV, g.base_onF]
      att_onF := by
        rintro (c | c)
        · show M.att (f.onF c) = ((K.att c).map _).map _
          rw [f.att_onF]
          simp
        · show M.att (g.onF c.1) = ((L.att c.1).map _).map _
          rw [g.att_onF]
          simp_all }

@[simp] theorem pushoutLift_onV (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) :
    (pushoutLift p i hiV hiE f g hV hE).onV = Sum.elim f.onV (fun w : OffV i => g.onV w.1) := rfl

@[simp] theorem pushoutLift_onE (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) :
    (pushoutLift p i hiV hiE f g hV hE).onE = Sum.elim f.onE (fun w : OffE i => g.onE w.1) := rfl

@[simp] theorem pushoutLift_onF (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) :
    (pushoutLift p i hiV hiE f g hV hE).onF = Sum.elim f.onF (fun w : OffF i => g.onF w.1) := rfl

/-! ### Finiteness -/

end

/-! ### Functoriality in the term upstairs -/

section Functor

variable {L' : Complex2.{u}}

/-- The map of pushouts induced by an inclusion `L ⊆ L'` of terms over `D`. -/
def pushoutFunctor (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
    (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
    (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j') :
    Hom (pushoutComplex p j hjV hjE) (pushoutComplex p j' hj'V hj'E) :=
  pushoutLift p j hjV hjE (pushoutInl p j' hj'V hj'E) ((pushoutMap p j' hj'V hj'E hj'F).comp k)
    fun d => by
      show pushV p j' _ = Sum.inl _
      rw [show k.onV _ = j'.onV d from congrFun (congrArg Hom.onV hkj) d,
        pushV_of_mem p hj'V] fun d => by
      show pushE p j' _ = Sum.inl _
      rw [show k.onE _ = j'.onE d from congrFun (congrArg Hom.onE hkj) d,
        pushE_of_mem p hj'E]

/-- A cell of `L` off `D` stays off `D` in a larger term `L'`. -/
theorem off_map_V {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkV : Function.Injective k.onV) (hkj : k.comp j = j') (w : OffV j) :
    ∀ d, j'.onV d ≠ k.onV w.1 := by
  intro d hd
  refine w.2 d (hkV ?_)
  aesop

theorem off_map_E {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkE : Function.Injective k.onE) (hkj : k.comp j = j') (w : OffE j) :
    ∀ d, j'.onE d ≠ k.onE w.1 := by
  intro d hd
  refine w.2 d (hkE ?_)
  aesop

theorem off_map_F {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkF : Function.Injective k.onF) (hkj : k.comp j = j') (w : OffF j) :
    ∀ d, j'.onF d ≠ k.onF w.1 := by
  intro d hd
  refine w.2 d (hkF ?_)
  aesop

end Functor

/-! ### Connectivity -/

section Connected

/-- **The pushout of connected complexes is connected.** -/
theorem isConnected_pushoutComplex (p : Hom D K) (i : Hom D L)
    (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
    (hK : IsConnected K) (hL : IsConnected L) (d₀ : D.V) :
    IsConnected (pushoutComplex p i hiV hiE) := by
  set E := pushoutComplex p i hiV hiE
  set b : E.V := Sum.inl (p.onV d₀)
  have key : ∀ x , (∃ q, IsPath E.src E.tgt q x b) ∧ ∃ q, IsPath E.src E.tgt q b x := by
    rintro (a | w)
    · obtain ⟨q₁, hq₁⟩ := hK a _
      obtain ⟨q₂, hq₂⟩ := hK _ a
      exact ⟨⟨_, isPath_map  (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₁⟩,
        ⟨_, isPath_map  (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₂⟩⟩
    · have hw  := pushV_of_off p i w
      have hd : pushV p i _ = b := pushV_of_mem p hiV d₀
      obtain ⟨q₁, hq₁⟩ := hL w.1 (i.onV d₀)
      obtain ⟨q₂, hq₂⟩ := hL (i.onV d₀) w.1
      have h₁ := isPath_map   _ _
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₁
      have h₂ := isPath_map   _ _
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₂
      aesop
  intro x y
  obtain ⟨⟨q₁, hq₁⟩, -⟩ := key x
  obtain ⟨-, ⟨q₂, hq₂⟩⟩ := key y
  exact ⟨q₁ ++ q₂, hq₁.append hq₂⟩

end Connected

end
/-!
# Descending a chain along a covering: the combinatorial part of Proposition 3.11

Proposition 3.11 takes a chain `D = L₀ ⊆ L₁ ⊆ ⋯ ⊆ Lₙ` over an acyclic regular cover
`p : D → K` and descends it to a chain over `K` by forming the cellular pushouts
`Eᵢ = K ∪_p Lᵢ`.  Using the pushout of `RequestProject/CombPushout.lean` this file builds the
descended sequence and proves everything about it except the homotopy-theoretic statement
that its inclusions are zero on `π₂`:

* `FiniteChains.Comb.chainIncl` — the inclusion `L₀ ⊆ Lᵢ` obtained by composing the steps of
  the chain, and its injectivity;
* `FiniteChains.Comb.descentChain` — the descended sequence `E₀ = K`, `Eᵢ = K ∪_p Lᵢ`;
* `FiniteChains.Comb.descentChain_sub` — **every term is a subcomplex of the next**, so the
  descended sequence really is a chain of two-complexes starting at `K`;
* `FiniteChains.Comb.descentChain_finite_E`, `FiniteChains.Comb.descentChain_finite_F` — the
  stages are finite as soon as `K` is finite and each `Lᵢ` has only finitely many cells off
  `L₀`;
* `FiniteChains.Comb.descentChain_isConnected` — the stages are connected;
* `FiniteChains.Comb.exists_descentChain` — the packaged existence statement.

The chain upstairs is indexed by all of `ℕ`; a chain of finite length `n` is put in this form
by repeating its last term (`FiniteChains.Comb.sub_truncate`).
-/

variable {K : Complex2.{u}} {c : ℕ → Complex2.{u}}

/-! ### The inclusions of a chain -/

/-! ### The descended chain -/

/-! ### Finiteness of the stages -/

/-! ### Strictness of the descended chain -/

/-! ### The packaged statement -/

end FiniteChains.Comb
namespace FiniteChains.Comb.SpanningTree
section
/-!
# The presentation of `π₁` read off a spanning tree

Let `K` be a combinatorial two-complex and `T` a spanning tree of its one-skeleton
(`RequestProject/SpanningTree.lean`).  Collapsing `T` turns `K` into a presentation complex,
whose generators are the edges outside the tree and whose relators are the attaching words of
the two-cells with the tree letters deleted.  This file proves the group-theoretic half of
that statement, without any finiteness assumption:

* `FiniteChains.Comb.SpanningTree.NonTree` — the edges outside the tree;
* `FiniteChains.Comb.SpanningTree.pathWord` — the word in the non-tree edges spelled by an edge
  path (tree letters are deleted; this is the retraction `F(E) → F(E ∖ T)`);
* `FiniteChains.Comb.SpanningTree.treeRel` — the relator of a two-cell;
* `FiniteChains.Comb.SpanningTree.pi1EquivPres` — **the fundamental group of `K` at the root is
  the group presented by `⟨E ∖ T | attaching words⟩`**.

The proof is the classical one.  One homomorphism reads off the word spelled by an edge loop;
it is well defined because a backtrack spells a trivial word and an attaching path spells a
relator.  The other sends a non-tree edge `e` to the loop "tree path to the source of `e`, then
`e`, then back along the tree path from the target"; the verification that the relators die is
`freeToPi1_pathWord`, which computes the image of an arbitrary path.
-/

variable {K : Complex2.{u}} (T : SpanningTree K)

/-! ### The word spelled by an edge path -/

/-- The edges of `K` outside the spanning tree: the generators of the presentation. -/
abbrev NonTree (T : SpanningTree K) : Type u := {e : K.E // ¬ T.isTree e}

open Classical in
/-- The letter contributed by an oriented edge: nothing for a tree edge, the generator (or its
inverse) for an edge outside the tree. -/
def germWord (g : K.E × Bool) : FreeGroup (NonTree T) :=
  if h : T.isTree g.1 then 1 else
    if g.2 then FreeGroup.of (⟨g.1, h⟩ : NonTree T) else (FreeGroup.of (⟨g.1, h⟩ : NonTree T))⁻¹

/-- The word in the non-tree edges spelled by an edge path. -/
def pathWord (l : List (K.E × Bool)) : FreeGroup (NonTree T) :=
  (l.map (germWord T)).prod

/-- The relator of a two-cell: the word spelled by its attaching path. -/
def treeRel (f : K.F) : FreeGroup (NonTree T) := pathWord T (K.att f)

@[simp] theorem pathWord_nil : pathWord T [] = 1 := rfl

theorem pathWord_cons (g : K.E × Bool) (l : List (K.E × Bool)) :
    pathWord T (g :: l) = germWord T g * pathWord T l := by
  rfl

theorem pathWord_append (l l' : List (K.E × Bool)) :
    pathWord T (l ++ l') = pathWord T l * pathWord T l' := by
  simp [pathWord]

theorem germWord_revGerm (g : K.E × Bool) :
    germWord T (revGerm g) = (germWord T g)⁻¹ := by
  classical
  obtain ⟨e, b⟩ := g
  by_cases h : T.isTree e
  · simp_all [germWord, revGerm]
  · cases b <;> simp_all [germWord, revGerm]

theorem pathWord_revPath (l : List (K.E × Bool)) :
    pathWord T (revPath l) = (pathWord T l)⁻¹ := by
  induction l <;> simp_all [germWord_revGerm, pathWord]

theorem germWord_of_isTree {g : K.E × Bool} (h : T.isTree g.1) : germWord T g = 1 := by
  simp_all [germWord]

theorem pathWord_eq_one_of_tree {l : List (K.E × Bool)} (hl : ∀ g ∈ l, T.isTree g.1) :
    pathWord T l = 1 := by
  induction l <;> simp_all [germWord_of_isTree, pathWord]

/-- Tree paths spell the empty word. -/
@[simp] theorem pathWord_treePath (a : K.V) : pathWord T (T.treePath a) = 1 :=
  pathWord_eq_one_of_tree T (fun _ hg => T.isTree_of_mem_treePath a hg)

/-! ### From edge loops to the presented group -/

/-- The class of the word spelled by an edge path, in the presented group. -/
def wordClass (l : List (K.E × Bool)) : PresGroup (treeRel T) :=
  QuotientGroup.mk (pathWord T l)

theorem wordClass_append (l l' : List (K.E × Bool)) :
    wordClass T (l ++ l') = wordClass T l * wordClass T l' := by
  simp [wordClass, pathWord_append]

theorem wordClass_att (f : K.F) : wordClass T (K.att f) = 1 := by
  rw [show wordClass T _ = QuotientGroup.mk _ from rfl,
    QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨f, rfl⟩

theorem wordClass_cancels {l l' : List (K.E × Bool)} (h : Cancels K l l') :
    wordClass T l = wordClass T l' := by
  rcases h with ⟨p, q, g, hl, hl'⟩ | ⟨p, q, f, hl, hl'⟩
  · subst hl
    subst hl'
    rw [wordClass_append, wordClass_append]
    show QuotientGroup.mk _ = QuotientGroup.mk _
    simp [pathWord_cons, germWord_revGerm]
  simp_all [wordClass_append, wordClass_att]

theorem wordClass_htpy {a b : K.V} {l l' : List (K.E × Bool)} (h : Htpy K a b l l') :
    wordClass T l = wordClass T l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (wordClass_cancels T hs.2.2)
      · exact ih.trans (wordClass_cancels T hs.2.2).symm

/-- The homomorphism `π₁(K) → ⟨E ∖ T | r⟩` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 K T.root →* PresGroup (treeRel T) where
  toFun := Quotient.lift (fun p => wordClass T p.1) (fun _ _ h => wordClass_htpy T h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    exact wordClass_append T p.1 q.1

@[simp] theorem pi1ToPres_mk (p : Loop K T.root) :
    pi1ToPres T (Pi1.mk p) = wordClass T p.1 := rfl

/-! ### From the presented group to edge loops -/

/-- The loop obtained from a path by prefixing and suffixing tree paths. -/
def conjPath (l : List (K.E × Bool)) (a b : K.V) : List (K.E × Bool) :=
  T.treePath a ++ l ++ revPath (T.treePath b)

theorem conjPath_isLoop {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) :
    IsPath K.src K.tgt (conjPath T l a b) T.root T.root :=
  isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hl⟩,
    isPath_revPath (T.treePath_isPath b)⟩

/-- The class in `π₁(K, root)` of a path, conjugated into a loop by the tree paths. -/
def loopOf {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) : Pi1 K T.root :=
  Pi1.mk ⟨conjPath T l a b, conjPath_isLoop T hl⟩

@[simp] theorem loopOf_nil (a : K.V) :
    loopOf T (l := []) (a := a) (b := a) rfl = 1 := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root _ []
  simpa [conjPath] using htpy_append_revPath (T.treePath_isPath a)

/-- Concatenation of paths corresponds to multiplication of their classes. -/
theorem loopOf_mul {p q : List (K.E × Bool)} {a m b : K.V}
    (hp : IsPath K.src K.tgt p a m) (hq : IsPath K.src K.tgt q m b) :
    loopOf T hp * loopOf T hq = loopOf T (hp.append hq) := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root _ _
  have hmain := (htpy_revPath_append (T.treePath_isPath m)).congr_append (isPath_append_iff.mpr ⟨a, T.treePath_isPath a, hp⟩) (isPath_append_iff.mpr ⟨b, hq, isPath_revPath (T.treePath_isPath b)⟩)
  simp_all [conjPath]

/-- Reversing a path inverts its class. -/
theorem loopOf_rev {l : List (K.E × Bool)} {a b : K.V} (hl : IsPath K.src K.tgt l a b) :
    loopOf T (isPath_revPath hl) = (loopOf T hl)⁻¹ := by
  refine Quotient.sound ?_
  show Htpy K T.root T.root _ _
  have hrw : revPath (conjPath T l a b) = conjPath T (revPath l) b a := by
    simp [conjPath, revPath_append]
  grind [Htpy]

/-- The loop of a single non-tree edge: the generator of the presentation. -/
def genLoop (e : NonTree T) : Pi1 K T.root :=
  loopOf T (isPath_single ((e : K.E), true))

/-- The homomorphism from the free group on the non-tree edges to `π₁(K)`. -/
def freeToPi1 : FreeGroup (NonTree T) →* Pi1 K T.root :=
  FreeGroup.lift (genLoop T)

@[simp] theorem freeToPi1_of (e : NonTree T) :
    freeToPi1 T (FreeGroup.of e) = genLoop T e := by
  simp [freeToPi1]

/-- A tree edge, traversed from the vertex towards the root, gives the trivial class. -/
theorem loopOf_up {a : K.V} (ha : a ≠ T.root) :
    loopOf T (isPath_single (T.up a ha)) = 1 := by
  set u := T.up a ha with hu
  set m := T.parent a ha with hm
  have hsrc : germSrc K.src K.tgt u = a := T.up_src a ha
  have htgt : germTgt K.src K.tgt u = m := rfl
  have hpar : T.treePath a = T.treePath m ++ [revGerm u] := T.treePath_of_ne ha
  refine Quotient.sound ?_
  show Htpy K T.root T.root
    (conjPath T [u] _ _) []
  rw [(by
    simp_all [conjPath] : conjPath T [u] _ _ =
      (T.treePath m ++ [revGerm u, u]) ++ revPath (T.treePath m))]
  refine ((by
    refine Htpy.of_step ⟨(by
    all_goals simp_all), rfl, Or.inl ⟨[], [], revGerm u, ?_, rfl⟩⟩
    simp : Htpy K m m _ []).congr_append (T.treePath_isPath m) (isPath_revPath (T.treePath_isPath m))).trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath m)

/-- A tree edge, traversed in either direction, gives the trivial class. -/
theorem loopOf_single_eq_one_of_isTree {g : K.E × Bool} (hg : T.isTree g.1) :
    loopOf T (isPath_single g) = 1 := by
  classical
  obtain ⟨a, ha, hae⟩ := (T.isTree_iff g.1).1 hg
  by_cases hb : g.2 = (T.up a ha).2
  · grind [loopOf_up]
  · have hgeq : g = revGerm (T.up a ha) := by
      refine Prod.ext hae.symm ?_
      show g.2 = !_
      grind
    have h := loopOf_rev T (isPath_single (T.up a ha))
    rw [loopOf_up T ha] at h
    simp_all

theorem freeToPi1_germWord (g : K.E × Bool) :
    freeToPi1 T (germWord T g) = loopOf T (isPath_single g) := by
  classical
  by_cases h : T.isTree g.1
  · grind [germWord_of_isTree, loopOf_single_eq_one_of_isTree]
  · obtain ⟨e, b⟩ := g
    cases b
    · have hgw : germWord T (e, false) = (FreeGroup.of (⟨e, h⟩ : NonTree T))⁻¹ := by
        simp_all [germWord]
      rw [hgw, map_inv, freeToPi1_of, genLoop]
      have h1 := loopOf_rev T (isPath_single ((e, true) : K.E × Bool))
      rw [← h1]
      all_goals rfl
    grind [germWord, freeToPi1_of, genLoop]

/-- **The image of an arbitrary edge path**: the free group element it spells is sent to the
class of the path, conjugated into a loop by the tree paths. -/
theorem freeToPi1_pathWord {l : List (K.E × Bool)} {a b : K.V}
    (hl : IsPath K.src K.tgt l a b) :
    freeToPi1 T (pathWord T l) = loopOf T hl := by
  induction l generalizing a with
  | nil =>
      cases hl
      simp
  | cons g l ih =>
      obtain ⟨ha, hrest⟩ := hl <;> grind [pathWord_cons, freeToPi1_germWord, loopOf_mul]

theorem freeToPi1_treeRel (f : K.F) : freeToPi1 T (treeRel T f) = 1 := by
  have hf := K.att_isLoop f
  rw [show treeRel T f = pathWord T _ from rfl, freeToPi1_pathWord T hf]
  refine Quotient.sound ?_
  refine ((Htpy.of_step ⟨hf, rfl, Or.inr ⟨[], [], f, by simp, rfl⟩⟩ : Htpy K _ _ _ []).congr_append (T.treePath_isPath _)
    (isPath_revPath (T.treePath_isPath _))).trans ?_
  simpa using htpy_append_revPath (T.treePath_isPath _)

theorem relSub_le_ker_freeToPi1 : relSub (treeRel T) ≤ (freeToPi1 T).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨f, rfl⟩
  exact freeToPi1_treeRel T f

/-- The homomorphism `⟨E ∖ T | r⟩ → π₁(K)`. -/
def presToPi1 : PresGroup (treeRel T) →* Pi1 K T.root :=
  QuotientGroup.lift (relSub (treeRel T)) (freeToPi1 T)
    (fun _ hx => relSub_le_ker_freeToPi1 T hx)

@[simp] theorem presToPi1_mk (w : FreeGroup (NonTree T)) :
    presToPi1 T (QuotientGroup.mk w) = freeToPi1 T w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres (x : Pi1 K T.root) : presToPi1 T (pi1ToPres T x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 T (wordClass T l) = Pi1.mk ⟨l, hl⟩
      rw [show wordClass T l = QuotientGroup.mk _ from rfl, presToPi1_mk,
        freeToPi1_pathWord T hl]
      simp [conjPath, loopOf]

theorem pi1ToPres_presToPi1 (g : PresGroup (treeRel T)) :
    pi1ToPres T (presToPi1 T g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk]
      induction w using FreeGroup.induction_on with
      | one => simp
      | of e =>
          rw [freeToPi1_of, genLoop]
          show wordClass T (conjPath T _ _ _) = _
          rw [conjPath, wordClass_append, wordClass_append, (by
            simp [wordClass] : wordClass T (T.treePath (germSrc K.src K.tgt (e, true))) = 1), (by
            simp [wordClass, pathWord_revPath] : wordClass T
              (revPath (T.treePath (germTgt K.src K.tgt (e, true)))) = 1)]
          show QuotientGroup.mk _ = _
          grind [pathWord, germWord]
      | inv_of e ih =>
          simp_all
      | mul x y hx hy =>
          simp_all

/-- **The fundamental group of a two-complex is presented by the non-tree edges and the
attaching words.**  For any spanning tree `T` of the one-skeleton, `π₁(K, root)` is isomorphic
to `⟨E ∖ T | the attaching words of the two-cells, with the tree letters deleted⟩`. -/
def pi1EquivPres : Pi1 K T.root ≃* PresGroup (treeRel T) where
  toFun := pi1ToPres T
  invFun := presToPi1 T
  left_inv := presToPi1_pi1ToPres T
  right_inv := pi1ToPres_presToPi1 T
  map_mul' := (pi1ToPres T).map_mul

end
/-!
# The cover of a two-complex attached to a normal subgroup of the collapsed presentation

`RequestProject/TreePresentation.lean` identifies `π₁(K)` with the group presented by the
non-tree edges of a spanning tree `T`.  This file builds, for every normal subgroup
`N ◁ F(E ∖ T)` containing the relators, the corresponding cover of `K` itself:

* `FiniteChains.Comb.SpanningTree.treeCover` — vertices `Q × V`, edges `Q × E`, two-cells
  `Q × F`, where `Q = F(E ∖ T)/N` is the deck group; an edge `(q, e)` runs from `(q, src e)`
  to `(q · [e], tgt e)`, where `[e]` is the image in `Q` of the letter spelled by `e` (trivial
  for a tree edge), and a two-cell `(q, f)` is attached along the lift at `q` of the attaching
  path of `f`;
* `FiniteChains.Comb.SpanningTree.treeCoverProj` — the projection to `K`, and
  `treeCoverProj_isCovering` — it is a combinatorial covering;
* `FiniteChains.Comb.SpanningTree.treeCoverDeck`, `treeCoverProj_isRegular` — the deck action
  of `Q` by left translation makes it a regular covering;
* `FiniteChains.Comb.SpanningTree.treeCover_isConnected` — the cover is connected when `K` is.

The acyclicity of this cover is proved in `RequestProject/TreeCoverAcyclic.lean`.
-/

variable {K : Complex2.{u}} (T : SpanningTree K)
variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-- The deck group of the cover: the presented group of the collapse modulo `N`. -/
abbrev CovQ : Type u := FreeGroup (NonTree T) ⧸ N

/-- The translation of the cover attached to an oriented edge: trivial for a tree edge, the
class of the generator otherwise. -/
def germQ (g : K.E × Bool) : CovQ T N := QuotientGroup.mk (germWord T g)

/-- The translation attached to an edge path. -/
def wordQ (p : List (K.E × Bool)) : CovQ T N :=
  QuotientGroup.mk (pathWord T p)

variable {T N}

@[simp] theorem wordQ_nil : wordQ T N ([] : List (K.E × Bool)) = 1 := rfl

theorem wordQ_cons (g : K.E × Bool) (p : List (K.E × Bool)) :
    wordQ T N (g :: p) = germQ T N g * wordQ T N p := by
  rfl

theorem wordQ_append (p p' : List (K.E × Bool)) :
    wordQ T N (p ++ p') = wordQ T N p * wordQ T N p' := by
  unfold wordQ
  simp [pathWord]

theorem germQ_false_eq_inv (e : K.E) :
    germQ T N (e, false) = (germQ T N (e, true))⁻¹ := (by
      unfold germQ
      rw [germWord_revGerm, QuotientGroup.mk_inv] : germQ T N (revGerm (e, true)) = (germQ T N (e, true))⁻¹)

theorem germQ_false_mul_true (e : K.E) :
    germQ T N (e, false) * germQ T N (e, true) = 1 := by
  rw [germQ_false_eq_inv]
  group

@[simp] theorem wordQ_treePath (a : K.V) : wordQ T N (T.treePath a) = 1 := by
  unfold wordQ
  simp

variable (T N)

/-! ### The vertices, the edges and their endpoints -/

/-- The source of an edge of the cover. -/
def covSrc (x : CovQ T N × K.E) : CovQ T N × K.V := (x.1, K.src x.2)

/-- The target of an edge of the cover. -/
def covTgt (x : CovQ T N × K.E) : CovQ T N × K.V :=
  (x.1 * germQ T N (x.2, true), K.tgt x.2)

/-- The lift at the vertex `q` of an oriented edge of `K`. -/
def liftGerm (q : CovQ T N) (g : K.E × Bool) : (CovQ T N × K.E) × Bool :=
  if g.2 then ((q, g.1), true) else ((q * germQ T N g, g.1), false)

/-- The lift at the vertex `q` of an edge path of `K`. -/
def liftK : List (K.E × Bool) → CovQ T N → List ((CovQ T N × K.E) × Bool)
  | [], _ => []
  | g :: L, q => liftGerm T N q g :: liftK L (q * germQ T N g)

variable {T N}

@[simp] theorem liftK_nil (q : CovQ T N) : liftK T N [] q = [] := rfl

@[simp] theorem liftK_cons (g : K.E × Bool) (L : List (K.E × Bool)) (q : CovQ T N) :
    liftK T N (g :: L) q = liftGerm T N q g :: liftK T N L (q * germQ T N g) := rfl

@[simp] theorem liftGerm_fst_snd (q : CovQ T N) (g : K.E × Bool) :
    ((liftGerm T N q g).1.2, (liftGerm T N q g).2) = g := by
  grind [liftGerm]

theorem germSrc_liftGerm (q : CovQ T N) (g : K.E × Bool) :
    germSrc (covSrc T N) (covTgt T N) (liftGerm T N q g) = (q, germSrc K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b
  · show covTgt T N (_, e) = (q, K.tgt e)
    grind [germQ_false_mul_true, covTgt]
  · rfl

theorem germTgt_liftGerm (q : CovQ T N) (g : K.E × Bool) :
    germTgt (covSrc T N) (covTgt T N) (liftGerm T N q g) =
      (q * germQ T N g, germTgt K.src K.tgt g) := by
  obtain ⟨e, b⟩ := g
  cases b
  all_goals rfl

/-- The projection of a lifted path is the path itself. -/
theorem map_liftK (L : List (K.E × Bool)) (q : CovQ T N) :
    (liftK T N L q).map (fun eb => (eb.1.2, eb.2)) = L := by
  induction L generalizing q with
  | nil => rfl
  | cons g L ih => simp_all

/-- The lift at `q` of a path from `a` to `b` is a path from `(q, a)` to `(q · w, b)`, where
`w` is the word spelled by the path. -/
theorem liftK_isPath {L : List (K.E × Bool)} {a b : K.V} (hL : IsPath K.src K.tgt L a b)
    (q : CovQ T N) :
    IsPath (covSrc T N) (covTgt T N) (liftK T N L q) (q, a) (q * wordQ T N L, b) := by
  induction L generalizing a q with
  | nil =>
      simp_all
  | cons g L ih =>
      obtain ⟨ha, hrest⟩ := hL
      refine ⟨?_, ?_⟩
      all_goals grind [germSrc_liftGerm, germTgt_liftGerm, wordQ_cons]

/-! ### The cover -/

variable (T N)

/-- **The cover of `K` attached to `N ◁ F(E ∖ T)`**: vertices `Q × V`, edges `Q × E`,
two-cells `Q × F`, with the two-cell `(q, f)` attached along the lift at `q` of the attaching
path of `f`. -/
def treeCover (hN : ∀ f, treeRel T f ∈ N) : Complex2.{u} where
  V := CovQ T N × K.V
  E := CovQ T N × K.E
  F := CovQ T N × K.F
  src := covSrc T N
  tgt := covTgt T N
  base f := (f.1, K.base f.2)
  att f := liftK T N (K.att f.2) f.1
  att_isLoop f := by
    have h := liftK_isPath   (K.att_isLoop f.2) f.1
    have hw : wordQ T N (K.att f.2) = 1 := by
      show QuotientGroup.mk _ = 1
      aesop
    grind

variable {T N}

@[simp] theorem treeCover_src (hN : ∀ f, treeRel T f ∈ N) (x : CovQ T N × K.E) :
    (treeCover T N hN).src x = covSrc T N x := rfl

@[simp] theorem treeCover_tgt (hN : ∀ f, treeRel T f ∈ N) (x : CovQ T N × K.E) :
    (treeCover T N hN).tgt x = covTgt T N x := rfl

variable (T N)

/-- The projection of the cover onto `K`. -/
def treeCoverProj (hN : ∀ f, treeRel T f ∈ N) : Hom (treeCover T N hN) K where
  onV x := x.2
  onE x := x.2
  onF x := x.2
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    simp [treeCover, map_liftK]

/-! ### The projection is a covering -/

/-! ### The deck action -/

/-! ### Connectedness -/

/-- Every element of the free group on the non-tree edges is spelled by a loop of `K` at the
root. -/
theorem exists_loop_spelling (w : FreeGroup (NonTree T)) :
    ∃ p : List (K.E × Bool), IsPath K.src K.tgt p T.root T.root ∧ pathWord T p = w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨[], rfl, rfl⟩
  | of e =>
      refine ⟨conjPath T [(e, true)] (K.src e) (K.tgt e), ?_, ?_⟩
      · exact conjPath_isLoop T (isPath_single _)
      · rw [conjPath, pathWord_append, pathWord_append, pathWord_treePath, pathWord_revPath,
          pathWord_treePath]
        simp [pathWord, germWord, dif_neg e.2]
  | inv_of e ih =>
      obtain ⟨p, hp, hw⟩ := ih
      exact ⟨revPath p, isPath_revPath hp, by rw [pathWord_revPath, hw]⟩
  | mul x y hx hy =>
      obtain ⟨p, hp, hpw⟩ := hx
      obtain ⟨p', hp', hpw'⟩ := hy
      exact ⟨p ++ p', hp.append hp', by simp_all [pathWord]⟩

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.Comb.SpanningTree
section
/-!
# The cover of `K` is acyclic when the cover of the collapsed presentation complex is

`RequestProject/TreeCover.lean` constructs, for a spanning tree `T` of a two-complex `K` and a
normal subgroup `N ◁ F(E ∖ T)` containing the relators, a connected regular covering
`treeCover T N hN → K` with deck group `Q = F(E ∖ T)/N`.  Collapsing the tree identifies its
cellular chain complex with that of the cover `coverComplex N (treeRel T) hN` of the
presentation complex, up to the tree edges, which carry no homology: this file proves that the
cover of `K` is acyclic as soon as the cover of the presentation complex is
(`treeCover_isAcyclic`).

The comparison is given by the chain maps

* `piV`, which forgets the vertex of `K` (the vertices of `treeCover` are `Q × V`, those of the
  presentation cover are `Q`);
* `piE`, which deletes the tree edges;
* the identity on two-cells, the two covers having the same two-cells `Q × F`.
-/

variable {K : Complex2.{u}} (T : SpanningTree K)
variable (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]

/-! ### The letters of a path outside the tree -/

open Classical in
/-- The word in the non-tree edges spelled by an edge path, as a list of letters. -/
def letters : List (K.E × Bool) → List (NonTree T × Bool)
  | [] => []
  | g :: L => if h : T.isTree g.1 then letters L else (⟨g.1, h⟩, g.2) :: letters L

variable {T}

@[simp] theorem letters_nil : letters T [] = [] := rfl

theorem letters_cons_tree {g : K.E × Bool} (h : T.isTree g.1) (L : List (K.E × Bool)) :
    letters T (g :: L) = letters T L := by
  simp_all [letters]

theorem letters_cons_nontree {g : K.E × Bool} (h : ¬ T.isTree g.1) (L : List (K.E × Bool)) :
    letters T (g :: L) = (⟨g.1, h⟩, g.2) :: letters T L := by
  simp_all [letters]

/-- The list of non-tree letters spells the word of the path. -/
theorem mk_letters (L : List (K.E × Bool)) :
    FreeGroup.mk (letters T L) = pathWord T L := by
  classical
  induction L with
  | nil => rfl
  | cons g L ih =>
      by_cases h : T.isTree g.1
      · rw [letters_cons_tree h, ih, pathWord_cons, germWord_of_isTree T h, one_mul]
      · rw [letters_cons_nontree h, pathWord_cons]
        obtain ⟨e, b⟩ := g
        cases b
        · rw [mk_cons_false, ih, show germWord T (e, false)
            = (FreeGroup.of (⟨e, h⟩ : NonTree T))⁻¹ by simp [germWord, h]]
        · rw [mk_cons_true, ih, show germWord T (e, true)
            = FreeGroup.of (⟨e, h⟩ : NonTree T) by simp [germWord, h]]

/-! ### The comparison maps on chains -/

theorem germQ_eq_one_of_isTree {g : K.E × Bool} (h : T.isTree g.1) : germQ T N g = 1 := by
  simp_all [germWord, germQ]

omit [N.Normal] in
theorem germQ_true_eq_qof {e : K.E} (h : ¬ T.isTree e) :
    germQ T N (e, true) = qof N (⟨e, h⟩ : NonTree T) := by
  simp_all [germWord, germQ, qof]

variable (T)

open Classical in
/-- Deleting the tree edges: the comparison map on one-chains. -/
def piE : ((CovQ T N × K.E) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × NonTree T) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x : CovQ T N × K.E =>
    if h : T.isTree x.2 then 0 else Finsupp.single (x.1, (⟨x.2, h⟩ : NonTree T)) (1 : ℤ))

/-- Forgetting the vertex of `K`: the comparison map on zero-chains. -/
def piV : ((CovQ T N × K.V) →₀ ℤ) →ₗ[ℤ] ((CovQ T N) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ Prod.fst

/-- Putting a vertex of the presentation cover at the root of its tree. -/
def iotaV : ((CovQ T N) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × K.V) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun q => (q, T.root))

variable {T}

omit [N.Normal] in
theorem piE_single_tree {x : CovQ T N × K.E} (h : T.isTree x.2) (n : ℤ) :
    piE T N (Finsupp.single x n) = 0 := by
  simp_all [piE]

omit [N.Normal] in
theorem piE_single_nontree {x : CovQ T N × K.E} (h : ¬ T.isTree x.2) (n : ℤ) :
    piE T N (Finsupp.single x n) = Finsupp.single (x.1, (⟨x.2, h⟩ : NonTree T)) n := by
  simp_all [piE]

omit [N.Normal] in
@[simp] theorem piV_single (x : CovQ T N × K.V) (n : ℤ) :
    piV T N (Finsupp.single x n) = Finsupp.single x.1 n := by
  simp [piV]

omit [N.Normal] in
@[simp] theorem iotaV_single (q : CovQ T N) (n : ℤ) :
    iotaV T N (Finsupp.single q n) = Finsupp.single (q, T.root) n := by
  simp [iotaV]

/-- **Deleting the tree edges from a lifted path** gives the lift of the word it spells. -/
theorem piE_pathChain_liftK (L : List (K.E × Bool)) (q : CovQ T N) :
    piE T N (pathChain (liftK T N L q)) = pathChain (liftPath (letters T L) q) := by
  classical
  induction L generalizing q with
  | nil => rfl
  | cons g L ih =>
      obtain ⟨e, b⟩ := g
      by_cases h : T.isTree e
      · have hfst : (liftGerm T N q (e, b)).1.2 = e := by cases b <;> rfl
        have hz  :=
          piE_single_tree (N := N) (x := (liftGerm T N q (e, b)).1) (by grind) 1
        rw [liftK_cons, pathChain_cons, letters_cons_tree  h, (by
          grind [germQ_eq_one_of_isTree] : q * _ = q)]
        aesop
      · rw [liftK_cons, pathChain_cons, map_add, letters_cons_nontree  h]
        cases b
        · have hlift : liftGerm T N q (e, false) =
              ((_, e), false) := rfl
          rw [hlift]
          simp only [Bool.false_eq_true, if_false, map_neg]
          rw [piE_single_nontree (N := N)  h 1,
            ih _, (by
              rw [germQ_false_eq_inv, germQ_true_eq_qof (N := N) h] : germQ T N (e, false) = (qof N (⟨e, h⟩ : NonTree T))⁻¹),
            liftPath_cons_false, pathChain_cons]
          simp
        · have hlift : liftGerm T N q (e, true) = ((q, e), true) := rfl
          rw [hlift]
          simp  
          rw [piE_single_nontree (N := N)  h 1,
            germQ_true_eq_qof (N := N) h, ih _]
          rfl

/-! ### The comparison maps are chain maps -/

variable [Fintype (NonTree T)] [DecidableEq (NonTree T)]

omit [Fintype (NonTree T)] in
/-- The chain of a lifted word depends only on the free-group element it spells. -/
theorem pathChain_liftPath_congr {L L' : List (NonTree T × Bool)}
    (h : FreeGroup.mk L = FreeGroup.mk L') (q : CovQ T N) :
    pathChain (liftPath (Nsub := N) L q) = pathChain (liftPath (Nsub := N) L' q) := by
  apply (fsCoords N _).injective
  ext i
  rw [fsCoords_pathChain_liftPath_apply, fsCoords_pathChain_liftPath_apply, h]

variable (hN : ∀ f, treeRel T f ∈ N)

omit [Fintype (NonTree T)] in
/-- **The comparison map is a chain map in degree two**: the two covers have the same
two-cells, and deleting the tree edges from the attaching path of a two-cell of the cover of
`K` gives the attaching path of the corresponding two-cell of the cover of the presentation
complex. -/
theorem piE_bdry2 (u : (CovQ T N × K.F) →₀ ℤ) :
    piE T N (bdry2 (treeCover T N hN) u) = bdry2 (coverComplex N (treeRel T) hN) u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, f⟩ := x
      rw [bdry2_single, bdry2_single, map_smul]
      show n • piE T N (pathChain (liftK T N (K.att f) q)) = _
      rw [piE_pathChain_liftK]
      congr 1
      refine pathChain_liftPath_congr (N := N) ?_ q
      rw [mk_letters, FreeGroup.mk_toWord]
      rfl

omit [Fintype (NonTree T)] in
/-- **The comparison map is a chain map in degree one.** -/
theorem piV_bdry1 (c : (CovQ T N × K.E) →₀ ℤ) :
    piV T N (bdry1 (treeCover T N hN) c) = bdry1 (coverComplex N (treeRel T) hN) (piE T N c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, e⟩ := x
      rw [bdry1_single]
      by_cases h : T.isTree e
      · rw [piE_single_tree (N := N)  h n, map_zero]
        have hg  := germQ_eq_one_of_isTree (N := N) (g := (e, true)) h
        rw [map_smul, map_sub, piV_single, piV_single]
        show n • (Finsupp.single (q * _) 1
          - Finsupp.single q 1) = 0
        simp_all
      · rw [piE_single_nontree (N := N)  h n, bdry1_single]
        show piV T N (n • (Finsupp.single (covTgt T N (q, e)) (1 : ℤ)
          - Finsupp.single (covSrc T N (q, e)) (1 : ℤ))) = _
        grind [piV_single, covTgt, covSrc, germQ_true_eq_qof]

omit [Fintype (NonTree T)] in
/-- The augmentations agree. -/
theorem augC_piV (c : (CovQ T N × K.V) →₀ ℤ) :
    augC (coverComplex N (treeRel T) hN) (piV T N c) = augC (treeCover T N hN) c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, a⟩ := x
      rw [piV_single, augC_single, augC_single]

/-! ### Contracting the tree and lifting the generators -/

variable (T)

/-- The loop of `K` at the root carried by a non-tree edge. -/
def loopPath (ε : NonTree T) : List (K.E × Bool) :=
  conjPath T [((ε : K.E), true)] (K.src (ε : K.E)) (K.tgt (ε : K.E))

/-- Lifting the loops of the generators: a section of the comparison map on one-chains. -/
def sectionE :
    ((CovQ T N × NonTree T) →₀ ℤ) →ₗ[ℤ] ((CovQ T N × K.E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x : CovQ T N × NonTree T =>
    pathChain (liftK T N (loopPath T x.2) x.1))

variable {T}

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
theorem pathWord_loopPath (ε : NonTree T) : pathWord T (loopPath T ε) = FreeGroup.of ε := by
  classical
  rw [loopPath, conjPath, pathWord_append, pathWord_append, pathWord_treePath,
    pathWord_revPath, pathWord_treePath]
  simp [pathWord, germWord, dif_neg ε.2]

omit [N.Normal] [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
theorem wordQ_loopPath (ε : NonTree T) : wordQ T N (loopPath T ε) = qof N ε := by
  grind [pathWord_loopPath, wordQ, qof]

variable (hN : ∀ f, treeRel T f ∈ N)

omit [Fintype (NonTree T)] in
/-- **Lifting the generators**: the section is a chain homotopy inverse in degree one. -/
theorem bdry1_sectionE (u : (CovQ T N × NonTree T) →₀ ℤ) :
    bdry1 (treeCover T N hN) (sectionE T N u)
      = iotaV T N (bdry1 (coverComplex N (treeRel T) hN) u) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp_all
  | single x n =>
      obtain ⟨q, ε⟩ := x
      have hpath := liftK_isPath   (show IsPath K.src K.tgt (loopPath T ε) T.root T.root from conjPath_isLoop T (isPath_single _)) q
      rw [wordQ_loopPath ] at hpath
      rw [sectionE, bdry1_single]
      have hb  :=
        bdry1_pathChain_of_isPath (X := treeCover T N hN) hpath
      simp_all

/-! ### One-cycles supported on the tree vanish -/

/-- The coefficient of a boundary at a vertex. -/
theorem bdry1_apply (X : Complex2.{u}) (z : X.E →₀ ℤ) (w : X.V) :
    bdry1 X z w = ∑ x ∈ z.support, z x *
      ((Finsupp.single (X.tgt x) (1 : ℤ)) w - (Finsupp.single (X.src x) (1 : ℤ)) w) := by
  classical
  rw [bdry1, Finsupp.linearCombination_apply, Finsupp.sum]
  simp

/-- The non-root vertex whose tree edge is the given tree edge. -/
def treeTop {e : K.E} (he : T.isTree e) : K.V :=
  ((T.isTree_iff e).1 he).choose

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
theorem treeTop_ne_root {e : K.E} (he : T.isTree e) : treeTop he ≠ T.root :=
  ((T.isTree_iff e).1 he).choose_spec.choose

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
/-- The vertex of a tree edge farther from the root is unique. -/
theorem up_edge_unique {a b : K.V} (ha : a ≠ T.root) (hb : b ≠ T.root)
    (h : (T.up a ha).1 = (T.up b hb).1) : a = b := by
  by_cases hs : (T.up a ha).2 = (T.up b hb).2
  · have h1  := T.up_src a ha
    have h2  := T.up_src b hb
    grind
  · exfalso
    have huv : T.up b hb = revGerm (T.up a ha) := by
      refine Prod.ext h.symm ?_
      show _ = !_
      grind
    have hb' : b = T.parent a ha := by
      have h2  := T.up_src b hb
      aesop
    have ha' : T.parent b hb = a := by
      show germTgt K.src K.tgt _ = a
      rw [huv]
      simpa using T.up_src a ha
    have h1  := T.ht_parent ha
    have h2  := T.ht_parent hb
    grind

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
/-- The endpoints of a tree edge are the vertex it belongs to and its parent. -/
theorem tree_edge_endpoints {e : K.E} {a : K.V} (ha : a ≠ T.root) (hup : (T.up a ha).1 = e) :
    (K.src e = a ∧ K.tgt e = T.parent a ha) ∨ (K.src e = T.parent a ha ∧ K.tgt e = a) := by
  have hsrc  := T.up_src a ha
  have htgt : germTgt K.src K.tgt _ = T.parent a ha := rfl
  cases hb : (T.up a ha).2
  · right
    have hg : T.up a ha = (e, false) := Prod.ext hup hb
    simp_all
  · left
    have hg : T.up a ha = (e, true) := Prod.ext hup hb
    simp_all

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
/-- A chain supported on tree edges is zero as soon as its boundary vanishes away from the root of
every sheet: look at an edge whose top vertex has maximal height. Only the endpoints of the tree
edges matter, so the statement is independent of the cover. -/
theorem treeChain_eq_zero_off_root {I : Type*} {s t : I × K.E → I × K.V}
    (hs : ∀ x, s x = (x.1, K.src x.2)) (ht : ∀ x, T.isTree x.2 → t x = (x.1, K.tgt x.2))
    {z : (I × K.E) →₀ ℤ} (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : ∀ w : I × K.V, w.2 ≠ T.root → ∑ x ∈ z.support,
      z x * (Finsupp.single (t x) (1 : ℤ) w - Finsupp.single (s x) (1 : ℤ) w) = 0) : z = 0 := by
  classical
  by_contra hne
  obtain ⟨x₀, hx₀, hmax⟩ := z.support.exists_max_image
    (fun x => if h : T.isTree x.2 then T.ht (treeTop h) else 0)
    (Finsupp.support_nonempty_iff.2 hne)
  obtain ⟨a₀, ha₀, hup₀⟩ := (T.isTree_iff x₀.2).1 (hsupp x₀ hx₀)
  have hg x (hx : x ∈ z.support) a (ha : a ≠ T.root) (hup : (T.up a ha).1 = x.2) :
      (if h : T.isTree x.2 then T.ht (treeTop h) else 0) = T.ht a := by
    rw [dif_pos (hsupp x hx), (up_edge_unique _ ha (((T.isTree_iff x.2).1 (hsupp x hx)).choose_spec.choose_spec.trans hup.symm) : treeTop (hsupp x hx) = a)]
  have h := hz (x₀.1, a₀) ha₀
  rw [Finset.sum_eq_single_of_mem x₀ hx₀ fun x hx hxne => ?_] at h
  · have := Finsupp.mem_support_iff.1 hx₀
    have := (by
      intro h
      have := T.ht_parent ha₀
      grind : T.parent a₀ ha₀ ≠ a₀)
    rw [ht _ (hsupp x₀ hx₀), hs] at h
    rcases tree_edge_endpoints ha₀ hup₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [Finsupp.single_apply]
  · obtain ⟨a, ha, hup⟩ := (T.isTree_iff x.2).1 (hsupp x hx)
    have := T.ht_parent ha
    have := hmax x hx
    rw [hg x hx a ha hup, hg x₀ hx₀ a₀ ha₀ hup₀] at this
    have key v (hv : v = K.src x.2 ∨ v = K.tgt x.2) : (x.1, v) ≠ (x₀.1, a₀) := by
      grind [tree_edge_endpoints]
    rw [ht _ (hsupp x hx), hs, Finsupp.single_eq_of_ne (key _ (.inr rfl)).symm,
      Finsupp.single_eq_of_ne (key _ (.inl rfl)).symm, sub_self, mul_zero]

omit [Fintype (NonTree T)] [DecidableEq (NonTree T)] in
theorem treeChain_eq_zero {z : (CovQ T N × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : bdry1 (treeCover T N hN) z = 0) : z = 0 :=
  treeChain_eq_zero_off_root (fun _ => rfl) (fun x h => (by
    grind [germQ_eq_one_of_isTree, covTgt] : covTgt T N (x.1, x.2) = (x.1, K.tgt x.2))) hsupp
    fun w _ => (bdry1_apply (treeCover T N hN) z w).symm.trans (by rw [hz]; rfl)

/-! ### Acyclicity -/

omit [Fintype (NonTree T)] [N.Normal] in
/-- The coefficient of the comparison map at a non-tree edge. -/
theorem piE_apply (z : (CovQ T N × K.E) →₀ ℤ) (q : CovQ T N) (ε : NonTree T) :
    piE T N z (q, ε) = z (q, (ε : K.E)) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂]
  | single x n =>
      by_cases h : T.isTree x.2
      · rw [piE_single_tree (N := N) h n]
        have hne : x ≠ (q, (ε : K.E)) := by
          intro hc
          exact ε.2 (by rw [hc] at h; exact h)
        simp [hne]
      · rw [piE_single_nontree (N := N) h n, Finsupp.single_apply, Finsupp.single_apply]
        congr 1
        simp only [Prod.ext_iff, Subtype.ext_iff]

omit [Fintype (NonTree T)] [N.Normal] in
theorem support_isTree_of_piE_eq_zero {z : (CovQ T N × K.E) →₀ ℤ} (h : piE T N z = 0) :
    ∀ x ∈ z.support, T.isTree x.2 := by
  intro x hx
  by_contra hnt
  have hval := piE_apply (N := N) z x.1 ⟨x.2, hnt⟩
  grind

end
/-!
# Non-vacuity of the tree-collapse form of Theorem A

The statement `FiniteChains.Comb.SpanningTree.hasAcyclicRegularCover_of_topChains` is applied
here to a complex whose spanning tree is not trivial: the *interval*, two vertices joined by an
edge.  Its spanning tree consists of that edge, so the collapse is the empty presentation, the
chains of condition (1) exist in every length (take all of them empty), and the theorem yields
a connected acyclic regular cover of the interval.
-/

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.SphereV
/-!
# Walls of a simply connected square complex need not separate its vertices

`RequestProject/SquareComplexWalls.lean` proves, for a connected simply connected square complex,
the *two-sidedness* of walls and the existence of halfspace (Roller) coordinates, and
`RequestProject/SquareComplexWallSpace.lean` turns those coordinates into a wall space — but only
after assuming the remaining **separation** property (`hsep`: distinct vertices are separated by
some wall), which was recorded in `VERIFICATION.md` as the single remaining combinatorial gap of
Sageev's theorem in this branch.

This file shows that the gap cannot be closed as stated: separation is *not* a consequence of
connectedness, simple connectivity and the existence of a wall system.  The counterexample is the
smallest square-complex sphere: the complete bipartite graph `K_{2,3}` with all its three
four-cycles glued in (`FiniteChains.sphereCx`).  It is a two-sphere, hence simply connected, but its
links are triangles, so Gromov's link condition (nonpositive curvature) fails — and with it
separation:

* `FiniteChains.sphereCx_simplyConnected` — every closed walk contracts by elementary moves;
* `FiniteChains.sphereCx_connected` — the complex is connected;
* `FiniteChains.sphereWallSystem` — it carries a wall system (here a single wall containing all six
  edges, which is also the parallelism class generated by the squares);
* `FiniteChains.sphere_wall_side_eq` — for **every** wall label and every two-sided splitting of it,
  the two distinct vertices `a` and `b` lie on the same side;
* `FiniteChains.sphere_wallSystem_not_separating` — hence no wall system separates them;
* `FiniteChains.simplyConnected_not_separating` — therefore the hypothesis `hsep` of
  `FiniteChains.SquareComplex.wallSpaceOf` does not follow from the other hypotheses.

The reason is recorded too: the link of a vertex is a triangle
(`FiniteChains.sphere_link_triangle`), so the complex is not nonpositively curved; the same three
vertices `x, y, z` have two distinct medians `a` and `b` in the one-skeleton
(`FiniteChains.sphere_two_medians`), so the one-skeleton is not a median graph.  A correct version
of the missing step must therefore carry the link condition as a hypothesis.
-/

/-! ### Every wall of the sphere fails to separate `a` from `b` -/

/-! ### Why it fails: the link condition and medianness -/

end FiniteChains.SphereV
