module

public import RequestProject.Trees

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable {α : Type u} [DecidableEq α] {J : Type u} (ρ : J → FreeGroup α)

/-! ### The fundamental group of a presentation complex -/
/-! ### From edge loops to the presented group -/

/-- The class in `G = F/R` of the word spelled by an edge path of the presentation
complex. -/
def presWord (l : List (α × Bool)) : PresGroup ρ := QuotientGroup.mk (FreeGroup.mk l)

section

omit [DecidableEq α]

@[simp] theorem presWord_nil : presWord ρ [] = 1 := rfl

theorem presWord_append l l' :
    presWord ρ (l ++ l') = presWord ρ l * presWord ρ l' := rfl

end

theorem presWord_att j : presWord ρ ((presComplex ρ).att j) = 1 := by
  have h : presWord ρ ((presComplex ρ).att j) = QuotientGroup.mk (ρ j) := by
    simp [presWord, FreeGroup.mk_toWord]
  rw [h, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨j, rfl⟩

/-- Elementary cancellations of edge paths do not change the class of the spelled word. -/
theorem presWord_cancels {l l' : List (α × Bool)} (h : Cancels (presComplex ρ) l l') :
    presWord ρ l = presWord ρ l' := by
  rcases h with ⟨p, q, eb, hl, hl'⟩ | ⟨p, q, j, hl, hl'⟩
  · obtain ⟨x, b⟩ := eb
    subst hl; subst hl'
    exact congrArg QuotientGroup.mk (Quot.sound FreeGroup.Red.Step.not)
  · subst hl; subst hl'
    rw [presWord_append, presWord_append, presWord_append, presWord_att, mul_one]

/-- Homotopic edge paths spell the same element of `G`. -/
theorem presWord_htpy {a b : (presComplex ρ).V} {l l' : List (α × Bool)}
    (h : Htpy (presComplex ρ) a b l l') : presWord ρ l = presWord ρ l' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      rcases hstep with hs | hs
      · exact ih.trans (presWord_cancels ρ hs.2.2)
      · exact ih.trans (presWord_cancels ρ hs.2.2).symm

/-- The homomorphism `π₁(K) → G` reading off the word spelled by an edge loop. -/
def pi1ToPres : Pi1 (presComplex ρ) PUnit.unit →* PresGroup ρ where
  toFun := Quotient.lift (fun p => presWord ρ p.1) fun _ _ h => presWord_htpy ρ h
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    rfl

/-! ### From the presented group to edge loops -/

/-- The class of an arbitrary word, read as an edge loop of the presentation complex. -/
def loopClass (l : List (α × Bool)) : Pi1 (presComplex ρ) PUnit.unit :=
  Pi1.mk ⟨l, isPath_of_subsingleton ..⟩

theorem loopClass_append l l' :
    loopClass ρ (l ++ l') = loopClass ρ l * loopClass ρ l' := rfl

/-- The edge loop of a generator. -/
def genLoop i := loopClass ρ [(i, true)]

theorem loopClass_inv_gen i : loopClass ρ [(i, false)] = (genLoop ρ i)⁻¹ := rfl

/-- Attaching words are null-homotopic, so they give the trivial loop class. -/
theorem loopClass_att j : loopClass ρ ((presComplex ρ).att j) = 1 := by
  refine Quotient.sound ?_
  refine Htpy.of_step ⟨isPath_of_subsingleton .., isPath_of_subsingleton .., ?_⟩
  exact Or.inr ⟨[], [], j, by simp, rfl⟩

/-- The homomorphism `F → π₁(K)` sending a generator to its edge loop. -/
def freeToPi1 := FreeGroup.lift (genLoop ρ)

theorem freeToPi1_mk l :
    freeToPi1 ρ (FreeGroup.mk l) = loopClass ρ l := by
  induction l with
  | nil =>
      rfl
  | cons eb l ih =>
      obtain ⟨i, b⟩ := eb
      have hsplit : ((i, b) :: l) = [(i, b)] ++ l := rfl
      rw [hsplit, ← FreeGroup.mul_mk, map_mul, ih, loopClass_append]
      congr 1
      cases b
      · rfl
      · rfl

theorem freeToPi1_relator j : freeToPi1 ρ (ρ j) = 1 := by
  have h : freeToPi1 ρ (ρ j) = loopClass ρ ((presComplex ρ).att j) := by
    grind [FreeGroup.mk_toWord, freeToPi1_mk]
  rw [h, loopClass_att]

theorem relSub_le_ker_freeToPi1 : relSub ρ ≤ (freeToPi1 ρ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨j, rfl⟩
  exact freeToPi1_relator ρ j

/-- The homomorphism `G → π₁(K)` induced by `F → π₁(K)`. -/
def presToPi1 :=
  QuotientGroup.lift (relSub ρ) (freeToPi1 ρ) fun _ hx => relSub_le_ker_freeToPi1 ρ hx

@[simp] theorem presToPi1_mk w :
    presToPi1 ρ (QuotientGroup.mk w) = freeToPi1 ρ w := rfl

/-! ### The isomorphism -/

theorem presToPi1_pi1ToPres x :
    presToPi1 ρ (pi1ToPres ρ x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
      obtain ⟨l, hl⟩ := p
      show presToPi1 ρ (presWord ρ l) = loopClass ρ l
      rw [show presWord ρ l = QuotientGroup.mk (FreeGroup.mk l) from rfl, presToPi1_mk,
        freeToPi1_mk]

theorem pi1ToPres_presToPi1 g : pi1ToPres ρ (presToPi1 ρ g) = g := by
  induction g using QuotientGroup.induction_on with
  | H w =>
      rw [presToPi1_mk, ← FreeGroup.mk_toWord (x := w), freeToPi1_mk]
      rfl

/-- **The fundamental group of a presentation complex is the presented group**: the edge-path
group of `presComplex ρ` at its unique vertex is `F/⟪r_j⟫`. -/
def pi1PresEquiv : Pi1 (presComplex ρ) PUnit.unit ≃* PresGroup ρ where
  toFun := pi1ToPres ρ
  invFun := presToPi1 ρ
  left_inv := presToPi1_pi1ToPres ρ
  right_inv := pi1ToPres_presToPi1 ρ
  map_mul' := (pi1ToPres ρ).map_mul

end

variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α)

/-! ### The two models of the universal cover of a presentation complex agree -/
/-! ### The vertices: homotopy classes of edge paths are elements of `G` -/

/-- The class in `G = F/R` of the word spelled by (any representative of) a vertex of the
homotopy-theoretic universal cover. -/
def uvWord :=
  Quotient.lift (fun p : PathFrom (presComplex ρ) PUnit.unit => presWord ρ p.1)
    fun _ _ h => presWord_htpy ρ h

@[simp] theorem uvWord_mk p :
    uvWord ρ (UV.mk p) = presWord ρ p.1 := rfl

/-- Every list of oriented edges is a path of the presentation complex. -/
def presPath (l : List (α × Bool)) : PathFrom (presComplex ρ) PUnit.unit :=
  ⟨l, isPath_of_subsingleton ..⟩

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
      have hl := h
      have hpi : (Pi1.mk ⟨p.1, isPath_of_subsingleton ..⟩ :
            Pi1 (presComplex ρ) PUnit.unit)
          = Pi1.mk ⟨q.1, isPath_of_subsingleton ..⟩ :=
        (pi1PresEquiv ρ).injective hl
      assumption

/-! ### Extending a class by an edge multiplies its word by a generator -/

theorem uvWord_extend_true i c :
    uvWord ρ (extend (i, true) c) = uvWord ρ c * qof (relSub ρ) i := by
  induction c using UV.ind with
  | h p =>
      have h : endpt (presComplex ρ) PUnit.unit p.1
          = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, true) := Subsingleton.elim ..
      rw [extend_mk, uvWord_mk, extendP_pos h, uvWord_mk, presWord_append]
      rfl

theorem uvWord_extend_false i c :
    uvWord ρ (extend (i, false) c) = uvWord ρ c * (qof (relSub ρ) i)⁻¹ := by
  induction c using UV.ind with
  | h p =>
      have h : endpt (presComplex ρ) PUnit.unit p.1
          = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, false) := Subsingleton.elim ..
      rw [extend_mk, uvWord_mk, extendP_pos h, uvWord_mk, presWord_append]
      congr 1

/-! ### The isomorphism of complexes -/

/-- The map of edges: an edge of the homotopy-theoretic cover is a class `c` together with a
generator, and it goes to the edge `(uvWord c, i)` of the algebraic cover. -/
def uvEdge (E : UE (presComplex ρ) PUnit.unit) := (uvWord ρ E.1.1, E.1.2)

/-- The map of two-cells. -/
def uvFace (F : UF (presComplex ρ) PUnit.unit) := (uvWord ρ F.1.1, F.1.2)

/-- **The lift of a word in the two models agree.** -/
theorem map_uLiftPath_pres : ∀ L c,
    (uLiftPath L c).map (fun Eb => (uvEdge ρ Eb.1, Eb.2)) = liftPath L (uvWord ρ c) := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons eb t ih =>
      intro c
      obtain ⟨i, b⟩ := eb
      have h : endV c = germSrc (presComplex ρ).src (presComplex ρ).tgt (i, b) :=
        Subsingleton.elim ..
      rw [uLiftPath_cons h]
      cases b
      · rw [liftPath_cons_false, List.map_cons, ih,
          uvWord_extend_false]
        have hhead : (uvEdge ρ (liftGerm c (i, false) h).1, (liftGerm c (i, false) h).2)
            = ((uvWord ρ c * (qof (relSub ρ) i)⁻¹, i), false) := by
          show ((uvWord ρ (extend (i, false) c), i), false) = _
          rw [uvWord_extend_false]
        rw [hhead]
      · rw [liftPath_cons_true, List.map_cons, ih, uvWord_extend_true]
        rfl

/-- **The homotopy-theoretic universal cover of a presentation complex is the algebraic
one.**  The cellular map sending the class of a path to the element of `G = F/R` it spells. -/
def presUnivHom : Hom (uCover (presComplex ρ) PUnit.unit) (univCover ρ) where
  onV := uvWord ρ
  onE := uvEdge ρ
  onF := uvFace ρ
  src_onE _ := rfl
  tgt_onE E := by
    show uvWord ρ E.1.1 * qof (relSub ρ) E.1.2 = uvWord ρ (extend (E.1.2, true) E.1.1)
    rw [uvWord_extend_true]
  base_onF _ := rfl
  att_onF F := by
    show liftPath (FreeGroup.toWord (ρ F.1.2)) (uvWord ρ F.1.1)
      = (uLiftPath ((presComplex ρ).att F.1.2) F.1.1).map fun Eb => (uvEdge ρ Eb.1, Eb.2)
    rw [map_uLiftPath_pres]

/-! ### The cellular map is an isomorphism -/

theorem uvEdge_bijective : Function.Bijective (uvEdge ρ) := by
  constructor
  · rintro ⟨⟨c, i⟩, hc⟩ ⟨⟨d, i'⟩, hd⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    subst h2
    exact Subtype.ext (Prod.ext (uvWord_injective ρ h1) rfl)
  · rintro ⟨q, i⟩
    obtain ⟨c, hc⟩ := uvWord_surjective ρ q
    exact ⟨⟨(c, i), Subsingleton.elim ..⟩, by simp [uvEdge, hc]⟩

theorem uvFace_bijective : Function.Bijective (uvFace ρ) := by
  constructor
  · rintro ⟨⟨c, j⟩, hc⟩ ⟨⟨d, j'⟩, hd⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    subst h2
    exact Subtype.ext (Prod.ext (uvWord_injective ρ h1) rfl)
  · rintro ⟨q, j⟩
    obtain ⟨c, hc⟩ := uvWord_surjective ρ q
    exact ⟨⟨(c, j), Subsingleton.elim ..⟩, by simp [uvFace, hc]⟩

/-- The two-chains of the two models are identified. -/
theorem chain2_presUnivHom_surjective :
    Function.Surjective (chain2 (presUnivHom ρ)) := by
  intro v
  obtain ⟨u, hu⟩ := Finsupp.mapDomain_surjective (uvFace_bijective ρ).2 v
  exact ⟨u, hu⟩

/-- **A two-chain of the homotopy-theoretic universal cover is a cycle exactly when its image
in the algebraic model is.** -/
theorem mem_pi2_iff_bdry2_eq_zero u :
    u ∈ Pi2 (presComplex ρ) PUnit.unit ↔ bdry2 (univCover ρ) (chain2 (presUnivHom ρ) u) = 0 := by
  rw [bdry2_chain2]
  constructor
  · solve_by_elim
  · intro hu
    show bdry2 (uCover (presComplex ρ) PUnit.unit) u = 0
    have hinj : Function.Injective (chain1 (presUnivHom ρ)) :=
      Finsupp.mapDomain_injective (uvEdge_bijective ρ).1
    exact hinj (by simpa)

variable {β K : Type u} [DecidableEq β] {σ : K → FreeGroup β} (f : α → β)
  (hf : Function.Injective f) (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j))

/-! ### Naturality in an inclusion of presentations -/

/-- The word spelled by the image of a path is the image of the word it spells. -/
theorem uvWord_univLiftV c :
    uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) c)
      = presInclGroupHom f ρ σ g hg (uvWord ρ c) := by
  induction c using UV.ind <;> rfl

/-- The identification of the two models is natural: it carries the lift of an inclusion of
presentation complexes to the universal covers to the algebraic one. -/
theorem uvFace_univLiftF F :
    uvFace σ (univLiftF (x₀ := PUnit.unit) (presInclHom f hf ρ σ g hg) F)
      = (univCoverInclHom f hf ρ σ g hg).onF (uvFace ρ F) := by
  show (uvWord σ (univLiftV PUnit.unit (presInclHom f hf ρ σ g hg) F.1.1), g F.1.2) = Prod.map (presInclGroupHom f ρ σ g hg) g (uvWord ρ F.1.1, F.1.2)
  rw [uvWord_univLiftV]
  rfl

/-- The two lifts agree on two-chains. -/
theorem chain2_presUnivHom_square u :
    chain2 (presUnivHom σ)
        (chain2 (univLift (presComplex ρ) (presInclHom f hf ρ σ g hg) PUnit.unit) u)
      = chain2 (univCoverInclHom f hf ρ σ g hg) (chain2 (presUnivHom ρ) u) := by
  show Finsupp.mapDomain (uvFace σ)
      (Finsupp.mapDomain (univLift (presComplex ρ) (presInclHom f hf ρ σ g hg) PUnit.unit).onF u)
    = Finsupp.mapDomain (univCoverInclHom f hf ρ σ g hg).onF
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
    have hu := (mem_pi2_iff_bdry2_eq_zero ρ u).2 hv
    rw [← chain2_presUnivHom_square, hzero PUnit.unit u hu, map_zero]
  · intro hzero x₀ u hu
    have hinj : Function.Injective (chain2 (presUnivHom σ)) :=
      Finsupp.mapDomain_injective (uvFace_bijective σ).1
    refine hinj ?_
    rw [map_zero, chain2_presUnivHom_square]
    exact hzero _ ((mem_pi2_iff_bdry2_eq_zero ρ u).1 hu)

/-! ### The same for the fundamental group -/

/-- The word spelled by the image of an edge path. -/
theorem presWord_mapPath l :
    presWord σ (mapPath (presInclHom f hf ρ σ g hg) l)
      = presInclGroupHom f ρ σ g hg (presWord ρ l) := rfl

/-- An edge loop of a presentation complex spelling the trivial element of the presented group
is null-homotopic. -/
theorem htpy_of_presWord_eq_one {l : List (β × Bool)} (h : presWord σ l = 1) :
    Htpy (presComplex σ) PUnit.unit PUnit.unit l [] := by
  have hone :
      (Pi1.mk ⟨l, isPath_of_subsingleton ..⟩ : Pi1 (presComplex σ) PUnit.unit) = 1 := by
    refine (pi1PresEquiv σ).injective ?_
    assumption
  exact Quotient.exact hone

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
        have hht := hpi PUnit.unit x.toWord (isPath_of_subsingleton ..)
        have hw := presWord_htpy σ hht
        rw [presWord_mapPath, presWord_nil] at hw
        rw [← hw]
        congr 1
        show (QuotientGroup.mk x) = QuotientGroup.mk (FreeGroup.mk x.toWord)
        rw [FreeGroup.mk_toWord]
  · intro hw _ p _
    refine htpy_of_presWord_eq_one ?_
    rw [presWord_mapPath]
    exact hw _

end FiniteChains.Comb

namespace FiniteChains.Comb.SpanningTree

variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
  [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)] {h : Hom X Y}
  (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)

/-! ### `(1) ⇒ (2)` of Theorem A for chains of arbitrary two-complexes, topologically -/
/-! ### Naturality of the identification of the two models -/

omit  [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)] in
/-- The element of `π₁` spelled by the image of a path is the image of the element spelled by
the path. -/
theorem uvQ_univLiftV {x₀ : X.V} c :
    uvQ (univLiftV x₀ h c)
      = presInclGroupHom (nonTreeIncl hiff) (treeRel TX) (treeRel TY) h.onF
          (treeRel_onF hiff) (uvQ c) := by
  induction c using UV.ind with
  | h p =>
      show wordQ TY (relTree TY) (mapPath h p.1) = _
      show QuotientGroup.mk (pathWord TY (mapPath h p.1)) = _
      rw [pathWord_mapPath]
      rfl

/-- The identification of the two models of the universal cover is natural in a subcomplex
inclusion: on two-cells it carries the lift of the inclusion to the inclusion of the universal
covers of the collapsed presentation complexes. -/
theorem uvFace_univLiftF hE {x₀ : X.V} F :
    uvFace TY (univLiftF x₀ h F)
      = (univCoverInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) (treeRel TX)
          (treeRel TY) h.onF (treeRel_onF hiff)).onF (uvFace TX F) := by
  show (uvQ (T := TY) (univLiftV x₀ h F.1.1), h.onF F.1.2)
    = Prod.map (presInclGroupHom (nonTreeIncl hiff) (treeRel TX) (treeRel TY) h.onF
        (treeRel_onF hiff)) h.onF (uvQ F.1.1, F.1.2)
  rw [uvQ_univLiftV]
  rfl

/-- The square of two-chains commutes. -/
theorem chain2_treeUnivHom_square hE {x₀ : X.V}
    u :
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
  refine (Comb.zeroPi2_presInclHom_iff (ρ := treeRel TX) (nonTreeIncl hiff)
    (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).2 ?_
  intro v hv
  obtain ⟨u, rfl⟩ := chain2_treeUnivHom_surjective TX (x₀ := TX.root) v
  have hu := (mem_pi2_iff_bdry2_univCover TX u).2 hv
  rw [← chain2_treeUnivHom_square hiff hE u, hzero TX.root u hu, map_zero]

variable (hE : Function.Injective h.onE)

/-! Triviality on pi1 reflects across a compatible spanning-tree
collapse, at every original vertex. -/

theorem pi1Trivial_of_pi1Trivial_presInclHom
    (hz : Pi1Trivial (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : Pi1Trivial h := by
  have hzero := (pi1Trivial_presInclHom_iff (ρ := treeRel TX)
    (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).mp hz
  intro a p hp
  have hword : wordClass TY (mapPath h p) = 1 := by
    change (QuotientGroup.mk (pathWord TY (mapPath h p))) = 1
    rw [pathWord_mapPath]
    exact hzero (QuotientGroup.mk (pathWord TX p))
  have hlo : loopOf TY (isPath_mapPath h hp) = 1 := by
    apply (pi1EquivPres TY).injective
    exact (uvQ_conjPath (isPath_mapPath h hp)).trans hword
  have H := Quotient.exact hlo
  have Hnil : Htpy Y TY.root TY.root
      (conjPath TY [] (h.onV a) (h.onV a)) [] := by
    simpa only [conjPath, List.append_nil] using htpy_append_revPath (TY.treePath_isPath (h.onV a))
  exact htpy_of_congr_append (TY.treePath_isPath (h.onV a))
    (isPath_revPath (TY.treePath_isPath (h.onV a)))
    (isPath_mapPath h hp) rfl (H.trans Hnil.symm)

/-! The reverse direction of the spanning-tree comparison for actual
cellular inclusions. It lets a relative presentation extension be moved
back to the original graph without losing its vanishing on pi2. -/

theorem zeroPi2_of_zeroPi2_presInclHom
    (hz : ZeroPi2 (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : ZeroPi2 h := by
  have hzero := (zeroPi2_presInclHom_iff (ρ := treeRel TX)
    (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).mp hz
  intro x z hz
  have hcycle := (mem_pi2_iff_bdry2_univCover TX z).mp hz
  have hinj : Function.Injective (chain2 (treeUnivHom TY (h.onV x))) :=
    Finsupp.mapDomain_injective (uvFace_injective TY)
  apply hinj
  rw [map_zero, chain2_treeUnivHom_square hiff hE]
  exact hzero _ hcycle

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.Comb

section
variable {D K : Complex2.{u}} {p : Hom D K} {x₀ : K.V} {d₀ : D.V}

/-! ### The universal cover maps to every covering, and acyclic covers force the Cockcroft property -/
/-! ### Endpoints of lifted paths -/

variable (p d₀) in
/-- `LiftsTo p d₀ q v`: the edge path `q` of the base lifts to an edge path from `d₀` to `v`. -/
def LiftsTo q v :=
  ∃ m : List (D.E × Bool), IsPath D.src D.tgt m d₀ v ∧ mapPath p m = q

theorem exists_liftsTo (hcov : IsCovering p) (hd : p.onV d₀ = x₀) (q : PathFrom K x₀) :
    ∃ v, LiftsTo p d₀ q.1 v := by
  obtain ⟨m, c, hm, hmap⟩ :=
    exists_liftPathAt hcov q.1 d₀ (endpt K x₀ q.1) (by grind)
  exact ⟨c, m, hm, hmap⟩

theorem liftsTo_unique (hcov : IsCovering p) {q : List (K.E × Bool)} {v w : D.V}
    (hv : LiftsTo p d₀ q v) (hw : LiftsTo p d₀ q w) : v = w := by
  obtain ⟨m, hm, hmap⟩ := hv
  obtain ⟨m', hm', hmap'⟩ := hw
  have hmm := liftPath_unique hcov m m' d₀ v w hm hm' (by simp_all)
  subst hmm
  exact isPath_endpoint_eq hm hm'

/-- The endpoint of a lift only depends on the homotopy class of the path. -/
theorem liftsTo_htpy (hcov : IsCovering p) (hd : p.onV d₀ = x₀) {q q' : List (K.E × Bool)}
    {v : D.V} (hv : LiftsTo p d₀ q v) (h : Htpy K x₀ (endpt K x₀ q) q q') :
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
def coverV hcov (hd : p.onV d₀ = x₀) (c : UV K x₀) :=
  Quotient.liftOn c (fun q => Classical.choose (exists_liftsTo hcov hd q)) (by
    intro q q' hqq'
    exact liftsTo_unique hcov
      (liftsTo_htpy hcov hd (Classical.choose_spec (exists_liftsTo hcov hd q)) hqq')
      (Classical.choose_spec (exists_liftsTo hcov hd q')))

theorem coverV_spec hcov (hd : p.onV d₀ = x₀) q :
    LiftsTo p d₀ q.1 (coverV hcov hd (UV.mk q)) :=
  Classical.choose_spec (exists_liftsTo hcov hd q)

theorem coverV_eq hcov (hd : p.onV d₀ = x₀) {q : PathFrom K x₀} {v : D.V}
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
      simpa [hmap, hd] using (endpt_eq_of_isPath hpath).symm

/-- Extending a class by an oriented edge moves the lift along the lifted edge. -/
theorem coverV_extend hcov (hd : p.onV d₀ = x₀) {c : UV K x₀}
    {eb : K.E × Bool} (h : endV c = germSrc K.src K.tgt eb) {x : D.E × Bool}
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
  simpa [onV_coverV] using ce.2.symm

/-- The lift, at the image of its initial vertex, of the oriented edge underlying an edge of
the universal cover. -/
def coverGerm hcov (hd : p.onV d₀ = x₀) (ce : UE K x₀) :=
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
def coverE hcov (hd : p.onV d₀ = x₀) (ce : UE K x₀) :=
  (coverGerm hcov hd ce).1

theorem onE_coverE hcov (hd : p.onV d₀ = x₀) ce :
    p.onE (coverE hcov hd ce) = ce.1.2 :=
  congrArg Prod.fst (coverGerm_spec hcov hd ce).2

theorem coverGerm_eq hcov (hd : p.onV d₀ = x₀) ce :
    coverGerm hcov hd ce = (coverE hcov hd ce, true) := by
  rw [coverE, ← coverGerm_snd]

theorem src_coverE hcov (hd : p.onV d₀ = x₀) ce :
    D.src (coverE hcov hd ce) = coverV hcov hd ce.1.1 := by
  have h := (coverGerm_spec hcov hd ce).1
  simp_all [coverGerm_eq, germSrc_true]

theorem tgt_coverE hcov (hd : p.onV d₀ = x₀) ce :
    D.tgt (coverE hcov hd ce) = coverV hcov hd (extend (ce.1.2, true) ce.1.1) := by
  have hcond := ce.2
  have h := coverV_extend hcov hd hcond (coverGerm_spec hcov hd ce).1 (coverGerm_spec hcov hd ce).2
  simp_all [coverGerm_eq, germTgt_true]

/-! ### The lift on two-cells -/

theorem coverF_cond hcov (hd : p.onV d₀ = x₀) (cf : UF K x₀) :
    K.base cf.1.2 = p.onV (coverV hcov hd cf.1.1) := by
  simpa [onV_coverV] using cf.2.symm

/-- The lift of the universal cover on two-cells. -/
def coverF hcov (hd : p.onV d₀ = x₀) (cf : UF K x₀) :=
  Classical.choose (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))

theorem onF_coverF hcov (hd : p.onV d₀ = x₀) cf :
    p.onF (coverF hcov hd cf) = cf.1.2 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.1

theorem base_coverF hcov (hd : p.onV d₀ = x₀) cf :
    D.base (coverF hcov hd cf) = coverV hcov hd cf.1.1 :=
  (Classical.choose_spec (exists_unique_liftCell hcov cf.1.2 (coverF_cond hcov hd cf))).1.2

/-! ### Paths -/

/-- The image of an edge path of the universal cover. -/
def mapUP hcov (hd : p.onV d₀ = x₀) (L : List (UE K x₀ × Bool)) :=
  L.map fun x => (coverE hcov hd x.1, x.2)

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
    ∀ L a b,
      IsPath (uCover K x₀).src (uCover K x₀).tgt L a b →
        IsPath D.src D.tgt (mapUP hcov hd L) (coverV hcov hd a) (coverV hcov hd b) := by
  intro L
  induction L with
  | nil => intro a b h; exact congrArg (coverV hcov hd) h
  | cons x L ih =>
      intro a b h
      refine ⟨?_, ?_⟩
      · rw [germSrc_mapUP, h.1]
      · have := ih (germTgt (uCover K x₀).src (uCover K x₀).tgt x) b h.2
        rwa [← germTgt_mapUP] at this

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
    have hloop := uAtt_isLoop cf
    have hA := isPath_mapUP hcov hd _ _ _ hloop
    have hproj : mapPath p (mapUP hcov hd (uAtt cf)) = K.att (p.onF (coverF hcov hd cf)) := by
      rw [mapPath_mapUP, onF_coverF]
      exact ((univProj K x₀).att_onF cf).symm
    exact (eq_att_of_lift hcov hA (base_coverF hcov hd cf) hproj).symm

end

section
variable {X Z W : Complex2.{u}}

/-! ### The inclusion of the base into the pushout is zero on `π₂` -/
/-! ### Uniqueness of lifts along a covering -/

theorem mapPath_comp (g : Hom Z W) (h : Hom X Z) l :
    mapPath g (mapPath h l) = mapPath (g.comp h) l := by
  simp [mapPath, Hom.comp]

variable {q : Hom Z W} {A B : Hom X Z}

/-- **Uniqueness of lifts, on vertices.**  Two cellular maps of a connected complex into a
covering with the same composite with the covering which agree at one vertex agree on all
vertices. -/
theorem lift_onV_eq (hq : IsCovering q) (hX : IsConnected X)
    (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e)) {x : X.V} (hx : A.onV x = B.onV x) :
    ∀ v, A.onV v = B.onV v := by
  intro v
  obtain ⟨m, hm⟩ := hX x v
  have hA := isPath_mapPath A hm
  have hB : IsPath Z.src Z.tgt (mapPath B m) (A.onV x) (B.onV v) := by
    rw [hx]; exact isPath_mapPath B hm
  have hmap : mapPath q (mapPath A m) = mapPath q (mapPath B m) := by
    simp_all [mapPath]
  have hlists := liftPath_unique hq (mapPath A m) (mapPath B m) (A.onV x) _ _ hA hB hmap
  rw [← hlists] at hB
  exact isPath_endpoint_eq hA hB

/-- **Uniqueness of lifts, on edges.** -/
theorem lift_onE_eq (hq : IsCovering q) (hE : ∀ e, q.onE (A.onE e) = q.onE (B.onE e))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ e, A.onE e = B.onE e := by
  intro e
  have h1 : germSrc Z.src Z.tgt (A.onE e, true) = A.onV (X.src e) := A.src_onE e
  have h2 : germSrc Z.src Z.tgt (B.onE e, true) = A.onV (X.src e) := by
    simp_all [germSrc_true, B.src_onE]
  have h3 : (q.onE (A.onE e, true).1, (A.onE e, true).2)
      = (q.onE (B.onE e, true).1, (B.onE e, true).2) := by simp_all
  exact congrArg Prod.fst (liftGerm_unique hq h1 h2 h3)

/-- **Uniqueness of lifts, on two-cells.** -/
theorem lift_onF_eq (hq : IsCovering q) (hF : ∀ f, q.onF (A.onF f) = q.onF (B.onF f))
    (hV : ∀ v, A.onV v = B.onV v) : ∀ f, A.onF f = B.onF f := by
  intro f
  have hv : W.base (q.onF (A.onF f)) = q.onV (A.onV (X.base f)) := by
    rw [q.base_onF, A.base_onF]
  obtain ⟨g, -, huniq⟩ := exists_unique_liftCell hq (q.onF (A.onF f)) hv
  rw [huniq (A.onF f) ⟨rfl, A.base_onF f⟩,
    huniq (B.onF f) ⟨(hF f).symm, by simp_all [B.base_onF]⟩]

end

section
variable {D Y : Complex2.{u}}

/-! ### The lifting criterion -/

theorem mapPath_revPath (f : Hom D Y) m :
    mapPath f (revPath m) = revPath (mapPath f m) := by
  simp [mapPath, revPath, revGerm]

/-- A map which kills `π₁` sends any two paths with the same endpoints to homotopic paths. -/
theorem htpy_mapPath_of_pi1Trivial {f : Hom D Y} (htriv : Pi1Trivial f)
    {m m' : List (D.E × Bool)} {a b : D.V} (hm : IsPath D.src D.tgt m a b)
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
    simp_all [mapPath_append, mapPath_revPath]
  have hrev :=
    htpy_revPath_append hQ
  have step1 :=
    Htpy.append_congr hP (isPath_append_iff.mpr ⟨f.onV a, hQrev, hQ⟩) (Htpy.refl _) hrev
  have step2 :=
    Htpy.append_congr (isPath_append_iff.mpr ⟨f.onV b, hP, hQrev⟩) hQ h0 (Htpy.refl _)
  have hcomb : Htpy Y (f.onV a) (f.onV b) (mapPath f m ++ []) ([] ++ mapPath f m') := by
    refine step1.symm.trans ?_
    simp_all
  simpa using hcomb

variable (f : Hom D Y) (hconn : IsConnected D) (d₀ : D.V)

/-- A chosen edge path from the base vertex. -/
def cPath v := (hconn d₀ v).choose

theorem cPath_isPath v : IsPath D.src D.tgt (cPath hconn d₀ v) d₀ v :=
  (hconn d₀ v).choose_spec

/-- The image of a path issued from `d₀`, as a path of `Y` issued from `f d₀`. -/
def pathFromMap {v : D.V} {m : List (D.E × Bool)} (hm : IsPath D.src D.tgt m d₀ v) :
    PathFrom Y (f.onV d₀) :=
  ⟨mapPath f m, by
    have h := isPath_mapPath f hm
    rw [endpt_eq_of_isPath h]
    exact h⟩

/-- **The lift of a `π₁`-trivial map to the universal cover, on vertices**: send `v` to the
class of the image of any path from `d₀` to `v`. -/
def liftV v :=
  UV.mk (pathFromMap f d₀ (cPath_isPath hconn d₀ v))

variable {f d₀}

theorem liftV_eq (htriv : Pi1Trivial f) {v : D.V} {m : List (D.E × Bool)}
    (hm : IsPath D.src D.tgt m d₀ v) :
    liftV f hconn d₀ v = UV.mk (pathFromMap f d₀ hm) := by
  refine UV.sound ?_
  erw [endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))]
  exact htpy_mapPath_of_pi1Trivial htriv (cPath_isPath hconn d₀ v) hm

@[simp] theorem endV_liftV v : endV (liftV f hconn d₀ v) = f.onV v :=
  endpt_eq_of_isPath (isPath_mapPath f (cPath_isPath hconn d₀ v))

theorem liftV_base (htriv : Pi1Trivial f) : liftV f hconn d₀ d₀ = UV.base Y (f.onV d₀) :=
  liftV_eq hconn htriv (m := []) rfl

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
    rw [endpt_eq_of_isPath (isPath_mapPath f hm), germSrc_onE]
  simp_all [extendP_pos, mapPath, pathFromMap]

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
    ∀ m a b, IsPath D.src D.tgt m a b →
      IsPath (uCover Y (f.onV d₀)).src (uCover Y (f.onV d₀)).tgt
        (m.map fun eb => (liftE f hconn d₀ eb.1, eb.2))
        (liftV f hconn d₀ a) (liftV f hconn d₀ b) := by
  intro m
  induction m with
  | nil => intro a b hab; exact congrArg _ hab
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
      simp [f.att_onF, mapPath, univProj, liftE]
    have := eq_uLiftPath_of_isPath _ _ _ hpath
    rw [hproj] at this
    exact this.symm

theorem univProj_liftHom_onV htriv v :
    (univProj Y (f.onV d₀)).onV ((liftHom hconn htriv).onV v) = f.onV v := endV_liftV hconn v

theorem univProj_liftHom_onE htriv e :
    (univProj Y (f.onV d₀)).onE ((liftHom hconn htriv).onE e) = f.onE e := rfl

theorem univProj_liftHom_onF htriv g :
    (univProj Y (f.onV d₀)).onF ((liftHom hconn htriv).onF g) = f.onF g := rfl

theorem liftHom_base htriv :
    (liftHom hconn htriv).onV d₀ = UV.base Y (f.onV d₀) := liftV_base hconn htriv

end

section
variable {D K Y : Complex2.{u}}

/-! ### Maps that are zero on `π₂` -/

/-- Composing on the left preserves the triviality of the induced map on `π₁`. -/
theorem Pi1Trivial.comp_left {X Z W : Complex2} {h : Hom X Z} (g : Hom Z W)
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
  set F : Hom (uCover K (p.onV d₀)) D := coverHom hcov rfl
  set psi : Hom D (uCover Y (f.onV (p.onV d₀))) := liftHom hconnD htriv with hpsi
  set A : Hom (uCover K (p.onV d₀)) (uCover Y (f.onV (p.onV d₀))) :=
    univLift K f (p.onV d₀)
  set B : Hom (uCover K (p.onV d₀)) (uCover Y (f.onV (p.onV d₀))) := psi.comp F
  have hq : IsCovering (univProj Y (f.onV (p.onV d₀))) := isCovering_univProj hconnY
  have hqE : ∀ e, (univProj Y (f.onV (p.onV d₀))).onE (A.onE e)
      = (univProj Y (f.onV (p.onV d₀))).onE (B.onE e) := by
    intro e
    show f.onE e.1.2 = f.onE (p.onE (coverE hcov rfl e))
    rw [onE_coverE]
  have hqF : ∀ g, (univProj Y (f.onV (p.onV d₀))).onF (A.onF g)
      = (univProj Y (f.onV (p.onV d₀))).onF (B.onF g) := by
    intro g
    show f.onF g.1.2 = f.onF (p.onF (coverF hcov rfl g))
    rw [onF_coverF]
  have hbase : A.onV (UV.base K (p.onV d₀)) = B.onV (UV.base K (p.onV d₀)) := by
    have hFbase : F.onV (UV.base K (p.onV d₀)) = d₀ := coverV_base hcov rfl
    show UV.mk (mapPathFrom (p.onV d₀) f ⟨[], rfl⟩) = psi.onV (F.onV (UV.base K (p.onV d₀)))
    rw [hFbase, hpsi, liftHom_base]
    rfl
  have hV := lift_onV_eq hq isConnected_univCover hqE hbase
  have hFeq := lift_onF_eq hq hqF hV
  have hcycle : bdry2 D (chain2 F c) = 0 := by
    rw [bdry2_chain2]
    have h := hc
    rw [h, map_zero]
  have hzero : chain2 F c = 0 := hD.h2 (by rw [hcycle, map_zero])
  have hcomp : chain2 A c = chain2 psi (chain2 F c) := by
    show Finsupp.mapDomain A.onF c = Finsupp.mapDomain psi.onF (Finsupp.mapDomain F.onF c)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (fun m => Finsupp.mapDomain m c) (funext hFeq)
  rw [hcomp, hzero, map_zero]

/-! ### Maps out of an acyclic complex -/
/-! ### The inclusion of the base into the cellular pushout -/

variable {L : Complex2} in
/-- **The inclusion `K ⊆ K ∪_p L` is zero on `π₂`.**  Here `p : D → K` is a connected acyclic
covering, `D ⊆ L` with `π₁(D)` dying in `L`, and `L` is connected. -/
theorem zeroPi2_pushoutInl {p : Hom D K} (i : Hom D L) hiV
    hiE (hiF : Function.Injective i.onF) (hcov : IsCovering p)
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

end

section
variable {D K : Complex2.{u}} {p : Hom D K} {d₀ : D.V}

/-! A connected simply connected cellular covering is the actual path-class universal cover. -/

theorem coverV_surjective (hcov : IsCovering p) (hconn : IsConnected D) :
    Function.Surjective (coverV hcov (d₀ := d₀) rfl) := by
  intro v
  obtain ⟨m, hm⟩ := hconn d₀ v
  refine ⟨UV.mk (pathFromMap p d₀ hm), ?_⟩
  exact coverV_eq hcov rfl ⟨m, hm, rfl⟩

/-- Simple connectivity removes precisely the ambiguity between lifts of path classes. -/
theorem coverV_injective (hcov : IsCovering p) (hsc : SimplyConnected D) :
    Function.Injective (coverV hcov (d₀ := d₀) rfl) := by
  intro c d
  induction c using UV.ind with
  | h q =>
    induction d using UV.ind with
    | h r =>
      intro he
      obtain ⟨m, hm, hmq⟩ := coverV_spec hcov rfl q
      obtain ⟨n, hn, hnr⟩ := coverV_spec hcov rfl r
      rw [← he] at hn
      have htriv := fun a l hl => mapPath_htpy p (hsc a l hl)
      have hh := htpy_mapPath_of_pi1Trivial htriv hm hn
      rw [hmq, hnr] at hh
      apply UV.sound
      have hend := onV_coverV hcov rfl (UV.mk q)
      simp_all

theorem coverF_injective (hcov : IsCovering p) (hsc : SimplyConnected D) :
    Function.Injective (coverF hcov (d₀ := d₀) rfl) := by
  intro c d he
  apply Subtype.ext
  apply Prod.ext
  · apply coverV_injective hcov hsc
    rw [← base_coverF, ← base_coverF, he]
  · grind [onF_coverF]

/-- Identify a lifted face by its projected cell and its lifted base vertex. -/
theorem coverF_eq_of_base_and_image (hcov : IsCovering p) c
    g (himage : p.onF g = c.1.2)
    (hbase : D.base g = coverV hcov rfl c.1.1) :
    coverF hcov (d₀ := d₀) rfl c = g := by
  obtain ⟨w, -, hw⟩ := exists_unique_liftCell hcov c.1.2 (coverF_cond hcov rfl c)
  exact (hw _ ⟨onF_coverF hcov rfl c, base_coverF hcov rfl c⟩).trans
    (hw g ⟨himage, hbase⟩).symm

end

section
variable {X : Complex2.{u}} {y₀ w₀ : X.V} {q : List (X.E × Bool)}

/-! ### From generation of `π₂` to the vanishing of the arrows of the descended chain -/
/-! ### Changing the base vertex of the universal cover -/

/-- Prepending a fixed path to a path issued from its endpoint. -/
def shiftP (hq : IsPath X.src X.tgt q y₀ w₀) (p : PathFrom X w₀) : PathFrom X y₀ :=
  ⟨q ++ p.1, by
    have hend : endpt X y₀ (q ++ p.1) = endpt X w₀ p.1 := by
      rw [endpt_append, endpt_eq_of_isPath hq]
    rw [hend]
    exact isPath_append_iff.mpr ⟨w₀, hq, p.2⟩⟩

theorem endpt_shiftP (hq : IsPath X.src X.tgt q y₀ w₀) p :
    endpt X y₀ (shiftP hq p).1 = endpt X w₀ p.1 := by
  erw [endpt_append, endpt_eq_of_isPath hq]

/-- Changing the base vertex of the universal cover, on vertices. -/
def shiftV (hq : IsPath X.src X.tgt q y₀ w₀) (c : UV X w₀) : UV X y₀ :=
  Quotient.map (shiftP hq) (by
    intro p p' hpp
    show Htpy X y₀ (endpt X y₀ (shiftP hq p).1) (shiftP hq p).1 (shiftP hq p').1
    rw [endpt_shiftP]
    exact Htpy.append_congr hq p.2 (Htpy.refl q) hpp) c

@[simp] theorem endV_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) c :
    endV (shiftV hq c) = endV c := by
  induction c using UV.ind with
  | h p => exact endpt_shiftP hq p

theorem shiftV_base (hq : IsPath X.src X.tgt q y₀ w₀) :
    shiftV hq (UV.base X w₀) = UV.mk ⟨q, by rw [endpt_eq_of_isPath hq]; exact hq⟩ := by
  refine congrArg UV.mk (Subtype.ext ?_)
  exact List.append_nil q

theorem extend_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) eb c :
    extend eb (shiftV hq c) = shiftV hq (extend eb c) := by
  induction c using UV.ind with
  | h p =>
      have hl : (extendP eb (shiftP hq p)).1 = (shiftP hq (extendP eb p)).1 := by
        by_cases h : endpt X w₀ p.1 = germSrc X.src X.tgt eb
        · have h' : endpt X y₀ (shiftP hq p).1 = germSrc X.src X.tgt eb := by
            simp_all [endpt_shiftP]
          rw [extendP_pos h']
          show (q ++ p.1) ++ [eb] = q ++ (extendP eb p).1
          simp_all [extendP_pos]
        · have h' : ¬ endpt X y₀ (shiftP hq p).1 = germSrc X.src X.tgt eb := by
            simp_all [endpt_shiftP]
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
  ⟨(shiftV hq E.1.1, E.1.2), by simpa using E.2⟩

/-- Changing the base vertex of the universal cover, on two-cells. -/
def shiftF (hq : IsPath X.src X.tgt q y₀ w₀) (F : UF X w₀) : UF X y₀ :=
  ⟨(shiftV hq F.1.1, F.1.2), by simpa using F.2⟩

theorem liftGerm_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) {c : UV X w₀} {eb : X.E × Bool}
    h h' :
    liftGerm (shiftV hq c) eb h' = (shiftE hq (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact extend_shiftV hq (e, false) c

theorem uLiftPath_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) :
    ∀ l c v, IsPath X.src X.tgt l (endV c) v →
      uLiftPath l (shiftV hq c) = (uLiftPath l c).map fun Eb => (shiftE hq Eb.1, Eb.2) := by
  intro l
  induction l with
  | nil => intro c v _; rfl
  | cons eb t ih =>
      intro c v hl
      have h := hl.1
      have h' : endV (shiftV hq c) = germSrc X.src X.tgt eb := by rw [endV_shiftV]; exact h
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, liftGerm_shiftV,
        extend_shiftV, ih (extend eb c) v (by rw [endV_extend h]; exact hl.2)]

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
    have hbase := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    exact uLiftPath_shiftV hq (X.att F.1.2) F.1.1 (X.base F.1.2) hatt

end

section
variable {L L' E E' : Complex2.{u}}

/-! ### Spherical classes coming from a subcomplex -/

/-- The set of spherical classes of `E` **coming from `L`** along `ι : L → E`: the images of
the two-cycles of the universal cover of `L` under all lifts of `ι` to the universal covers.
Letting the lift vary over all lifts (equivalently, over all copies of `L̃` in `Ẽ`) is what
makes the set closed under the deck group of `Ẽ`. -/
def Pi2FromSub (ι : Hom L E) x₀ :=
  {d | ∃ (l₀ : L.V) (φ : Hom (uCover L l₀) (uCover E x₀)),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e : UE L l₀, (φ.onE e).1.2 = ι.onE e.1.2) ∧
      (∀ f : UF L l₀, (φ.onF f).1.2 = ι.onF f.1.2) ∧
      ∃ z ∈ Pi2 L l₀, d = chain2 φ z}

/-- **The last step of the proof of Proposition 3.11.**  Let `j ∘ ι = ι' ∘ k` be a commuting
square of cellular maps in which the upper arrow `k : L → L'` is zero on `π₂`.  Then `j` kills
every spherical class of `E` which lies in the span of the classes coming from `L`. -/
theorem zeroPi2_chain_of_generated ι (k : Hom L L') (ι' : Hom L' E') j
    (hsq : j.comp ι = ι'.comp k) (hconnE' : IsConnected E') (hzero : ZeroPi2 k) {x₀ : E.V}
    {c : (uCover E x₀).F →₀ ℤ} (hgen : c ∈ Submodule.span ℤ (Pi2FromSub ι x₀)) :
    chain2 (univLift E j x₀) c = 0 := by
  have hsub : Pi2FromSub ι x₀ ≤ (LinearMap.ker (chain2 (univLift E j x₀))) := by
    rintro d ⟨l₀, φ, hφV, hφE, hφF, z, hz, rfl⟩
    show chain2 (univLift E j x₀) (chain2 φ z) = 0
    -- the two maps of universal covers to be compared
    set J : Hom (uCover E x₀) (uCover E' (j.onV x₀)) := univLift E j x₀
    set A : Hom (uCover L l₀) (uCover E' (j.onV x₀)) := J.comp φ
    set kappa : Hom (uCover L l₀) (uCover L' (k.onV l₀)) := univLift L k l₀
    -- the base vertex of `A` and a path representing it
    have hbaseV : endV (A.onV (UV.base L l₀)) = ι'.onV (k.onV l₀) := by
      erw [endV_univLiftV, hφV]
      exact congrArg (fun h : Hom L E' => h.onV l₀) hsq
    obtain ⟨tp, htp⟩ := Quotient.exists_rep (A.onV (UV.base L l₀))
    have hqpath : IsPath E'.src E'.tgt tp.1 (j.onV x₀) (ι'.onV (k.onV l₀)) := by
      have h := tp.2
      have hend : endpt E' (j.onV x₀) tp.1 = ι'.onV (k.onV l₀) := by
        rw [← hbaseV, ← htp]; rfl
      rwa [hend] at h
    -- the second map: the canonical lift of `ι'`, followed by the change of base vertex
    set chi : Hom (uCover L' (k.onV l₀)) (uCover E' (j.onV x₀)) :=
      (shiftHom hqpath).comp (univLift L' ι' (k.onV l₀))
    set B : Hom (uCover L l₀) (uCover E' (j.onV x₀)) := chi.comp kappa
    -- `A` and `B` are lifts of the same map along the universal covering of `E'`
    have hqcov : IsCovering (univProj E' (j.onV x₀)) := isCovering_univProj hconnE'
    have hE : ∀ e, (univProj E' (j.onV x₀)).onE (A.onE e)
        = (univProj E' (j.onV x₀)).onE (B.onE e) := by
      intro e
      show j.onE (φ.onE e).1.2 = ι'.onE (k.onE e.1.2)
      rw [hφE]
      exact congrArg (fun h : Hom L E' => h.onE e.1.2) hsq
    have hF : ∀ f, (univProj E' (j.onV x₀)).onF (A.onF f)
        = (univProj E' (j.onV x₀)).onF (B.onF f) := by
      intro f
      show j.onF (φ.onF f).1.2 = ι'.onF (k.onF f.1.2)
      rw [hφF]
      exact congrArg (fun h : Hom L E' => h.onF f.1.2) hsq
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
    have hkz := hzero l₀ z hz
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
theorem zeroPi2_of_pi2Generated (ι : Hom L E) (k : Hom L L') (ι' : Hom L' E') (j : Hom E E')
    (hsq : j.comp ι = ι'.comp k) (hconnE' : IsConnected E') (hzero : ZeroPi2 k)
    (hgen : ∀ (x₀ : E.V), ∀ c ∈ Pi2 E x₀, c ∈ Submodule.span ℤ (Pi2FromSub ι x₀)) :
    ZeroPi2 j :=
  fun x₀ c hc => zeroPi2_chain_of_generated ι k ι' j hsq hconnE' hzero (hgen x₀ c hc)

variable {D K M : Complex2.{u}}

/-! ### The arrows of the descended chain -/

theorem hom_ext {X Y : Complex2} : ∀ a b : Hom X Y,
    a.onV = b.onV → a.onE = b.onE → a.onF = b.onF → a = b := by
  rintro ⟨a1, a2, a3, p1, p2, p3, p4⟩ ⟨b1, b2, b3, q1, q2, q3, q4⟩ hV hE hF
  simp_all

/-- The factorization through the pushout restricts to the given map on the term upstairs. -/
theorem pushoutLift_comp_pushoutMap p (i : Hom D L) hiV
    hiE hiF (f : Hom K M) g
    hV
    hE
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
    · obtain ⟨d, rfl⟩ := h
      rw [pushE_of_mem p hiE d]
      exact (hE d).symm
    · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
      rfl
  · show Sum.elim f.onF (fun w : OffF i => g.onF w.1) (pushF p i c) = g.onF c
    by_cases h : ∃ d, i.onF d = c
    · obtain ⟨d, rfl⟩ := h
      rw [pushF_of_mem p hiF d]
      exact (hF d).symm
    · rw [pushF_of_off p i ⟨c, fun d hd => h ⟨d, hd⟩⟩]
      rfl

/-- **The square of Proposition 3.11 commutes**: the map of pushouts induced by `L ⊆ L'`
restricted to `L` is the composite `L → L' → K ∪_p L'`. -/
theorem pushoutFunctor_comm (p : Hom D K) j j' (k : Hom L L')
    hjV hjE
    hjF hj'V
    hj'E hj'F
    hkj :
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

/-- **The arrows of the descended chain are zero on `π₂`, granted the generation statement
(3.5).**  For the cellular pushouts `E = K ∪_p L ⊆ E' = K ∪_p L'` of Proposition 3.11: if the
second homotopy module of `E` is generated by the classes coming from `L`, and `L → L'` is
zero on `π₂`, then so is `E → E'`. -/
theorem zeroPi2_pushoutFunctor (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    hjV hjE
    hjF hj'V
    hj'E hj'F
    hkj (hconnE' : IsConnected (pushoutComplex p j' hj'V hj'E))
    (hzero : ZeroPi2 k)
    (hgen : ∀ x₀ : (pushoutComplex p j hjV hjE).V,
      ∀ c ∈ Pi2 (pushoutComplex p j hjV hjE) x₀,
        c ∈ Submodule.span ℤ (Pi2FromSub (pushoutMap p j hjV hjE hjF) x₀)) :
    ZeroPi2 (pushoutFunctor p j j' k hjV hjE hj'V hj'E hj'F hkj) :=
  zeroPi2_of_pi2Generated (pushoutMap p j hjV hjE hjF) k (pushoutMap p j' hj'V hj'E hj'F) _
    (pushoutFunctor_comm p j j' k hjV hjE hjF hj'V hj'E hj'F hkj) hconnE' hzero hgen

end

section
variable {X : Complex2.{u}} {x y : X.V} {p : List (X.E × Bool)}

/-! Change the base vertex in an actual spherical generation statement. -/

theorem shiftV_reverse_cancel (hp : IsPath X.src X.tgt p x y) v :
    shiftV hp (shiftV (isPath_revPath hp) v) = v := by
  induction v using UV.ind with
  | h q =>
      apply Quotient.sound
      change Htpy X x (endpt X x (shiftP hp (shiftP (isPath_revPath hp) q)).val)
        (p ++ (revPath p ++ q.val)) q.val
      rw [endpt_shiftP, endpt_shiftP]
      have h := Htpy.append_congr (hp.append (isPath_revPath hp)) q.property
        (htpy_append_revPath hp) (Htpy.refl q.val)
      simp_all

theorem shiftF_reverse_cancel (hp : IsPath X.src X.tgt p x y) f :
    shiftF hp (shiftF (isPath_revPath hp) f) = f :=
  Subtype.ext (Prod.ext (shiftV_reverse_cancel hp f.val.1) rfl)

theorem chain2_shift_reverse_cancel (hp : IsPath X.src X.tgt p x y) (c : UF X x →₀ ℤ) :
    chain2 (shiftHom hp) (chain2 (shiftHom (isPath_revPath hp)) c) = c := by
  change Finsupp.mapDomain (shiftF hp) (Finsupp.mapDomain (shiftF (isPath_revPath hp)) c) = c
  rw [← Finsupp.mapDomain_comp]
  have hf : shiftF hp ∘ shiftF (isPath_revPath hp) = id := funext (shiftF_reverse_cancel hp)
  rw [hf, Finsupp.mapDomain_id]

theorem pi2FromSub_shift {L : Complex2} (f : Hom L X)
    (hp : IsPath X.src X.tgt p x y) {c : UF X y →₀ ℤ}
    (hc : c ∈ Pi2FromSub f y) : chain2 (shiftHom hp) c ∈ Pi2FromSub f x := by
  obtain ⟨l, φ, hV, hE, hF, z, hz, rfl⟩ := hc
  refine ⟨l, (shiftHom hp).comp φ, ?_, hE, hF, z, hz, ?_⟩
  · intro v
    change endV (shiftV hp (φ.onV v)) = _
    simp_all
  · change Finsupp.mapDomain (shiftF hp) (Finsupp.mapDomain φ.onF z) =
      Finsupp.mapDomain ((shiftHom hp).comp φ).onF z
    rw [← Finsupp.mapDomain_comp]
    rfl

theorem pi2Generated_changeBase {L : Complex2} (f : Hom L X)
    (hp : IsPath X.src X.tgt p x y)
    (hgen : ∀ c : UF X y →₀ ℤ, bdry2 (uCover X y) c = 0 → c ∈ Submodule.span ℤ (Pi2FromSub f y))
    c (hc : bdry2 (uCover X x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub f x) := by
  let d := chain2 (shiftHom (isPath_revPath hp)) c
  have hd : bdry2 (uCover X y) d = 0 := by rw [bdry2_chain2, hc, map_zero]
  have hg := hgen d hd
  have hm : chain2 (shiftHom hp) d ∈ Submodule.span ℤ (Pi2FromSub f x) := by
    have hle : Submodule.span ℤ (Pi2FromSub f y) ≤
        (Submodule.span ℤ (Pi2FromSub f x)).comap (chain2 (shiftHom hp)) := by
      apply Submodule.span_le.mpr
      intro z hz
      exact Submodule.subset_span (pi2FromSub_shift f hp hz)
    exact hle hg
  rw [show chain2 (shiftHom hp) d = c from chain2_shift_reverse_cancel hp c] at hm
  exact hm

end

section
variable {X Y Z X' Y' : Complex2.{u}}

/-! Transfer vanishing through a commuting square whose target vertical
map admits a cellular left inverse. -/

theorem zeroPi2_comp_left (g : Hom Y Z) (f : Hom X Y) (hz : ZeroPi2 f) :
    ZeroPi2 (g.comp f) := by
  intro x c hc
  have he : Finsupp.mapDomain (univLift X (g.comp f) x).onF c =
      Finsupp.mapDomain (univLift Y g (f.onV x)).onF
        (Finsupp.mapDomain (univLift X f x).onF c) := by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun F _ => (univLiftF_comp g f x F).symm
  change Finsupp.mapDomain (univLift X (g.comp f) x).onF c = 0
  have hz' : Finsupp.mapDomain (univLift X f x).onF c = 0 := hz x c hc
  simp_all

theorem hom_retraction_square f (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) : r.comp (g.comp a) = f := by
  rw [← hsq]
  apply Hom.ext'
  · exact funext fun x => hV (f.onV x)
  · exact funext fun x => hE (f.onE x)
  · exact funext fun x => hF (f.onF x)

theorem zeroPi2_of_retraction_square f g
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : ZeroPi2 g) : ZeroPi2 f := by
  have H := zeroPi2_comp_left r (g.comp a) (zeroPi2_comp_right g a hz)
  grind [hom_retraction_square]

theorem pi1Trivial_comp_right (g : Hom Y Z) (f : Hom X Y) (hz : Pi1Trivial g) :
    Pi1Trivial (g.comp f) := by
  intro x p hp
  simpa only [mapPath_comp, Hom.comp, Function.comp_def] using hz (f.onV x) (mapPath f p) (isPath_mapPath f hp)

theorem pi1Trivial_of_retraction_square f g
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : Pi1Trivial g) : Pi1Trivial f := by
  have H := Pi1Trivial.comp_left r (pi1Trivial_comp_right g a hz)
  grind [hom_retraction_square]

end

/-! ### The copies of `L̃` cover the universal cover of the pushout -/
/-! ### Maps out of a simply connected complex -/

/-- A cellular map out of a simply connected complex kills `π₁`. -/
theorem pi1Trivial_of_simplyConnected {X Y : Complex2} (hX : SimplyConnected X)
    (h : Hom X Y) : Pi1Trivial h := fun a p hp => mapPath_htpy h (hX a p hp)

/-! ### Lifting a cellular map to the universal covers, with a prescribed base image -/

variable {L E : Complex2} in
/-- **Every copy of `L̃` inside `Ẽ` is available.**  Given a cellular map `ι : L → E`, a
vertex `l₀` of `L` and a vertex `c` of the universal cover of `E` lying over `ι l₀`, there is
a lift of `ι` to the universal covers taking the base vertex of `L̃(l₀)` to `c`.  (The
universal cover of `L` is simply connected, so the composite `L̃ → L → E` lifts; a change of
base vertex moves the image of the base point to `c`.) -/
theorem exists_lift_univCover (ι : Hom L E) {x₀ : E.V} l₀ c
    (hc : endV c = ι.onV l₀) :
    ∃ φ : Hom (uCover L l₀) (uCover E x₀),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e : UE L l₀, (φ.onE e).1.2 = ι.onE e.1.2) ∧
      (∀ f : UF L l₀, (φ.onF f).1.2 = ι.onF f.1.2) ∧
      φ.onV (UV.base L l₀) = c := by
  set f : Hom (uCover L l₀) E := ι.comp (univProj L l₀)
  have htriv := pi1Trivial_of_simplyConnected simplyConnected_univCover f
  set psi : Hom (uCover L l₀) (uCover E (ι.onV l₀)) :=
    liftHom (d₀ := UV.base L l₀) isConnected_univCover htriv
  -- a path representing `c`
  obtain ⟨tp, htp⟩ := Quotient.exists_rep c
  have hend : endpt E x₀ tp.1 = ι.onV l₀ := by rw [← hc, ← htp]; rfl
  have hq : IsPath E.src E.tgt tp.1 x₀ (ι.onV l₀) := by
    have h := tp.2
    rwa [hend] at h
  refine ⟨(shiftHom hq).comp psi, ?_, ?_, ?_, ?_⟩
  · intro v
    show endV (shiftV hq (psi.onV v)) = ι.onV (endV v)
    rw [endV_shiftV]
    exact univProj_liftHom_onV (d₀ := UV.base L l₀) isConnected_univCover htriv v
  · intro e
    show (shiftE hq (psi.onE e)).1.2 = ι.onE e.1.2
    exact univProj_liftHom_onE isConnected_univCover htriv e
  · intro g
    show (shiftF hq (psi.onF g)).1.2 = ι.onF g.1.2
    exact univProj_liftHom_onF isConnected_univCover htriv g
  · show shiftV hq (psi.onV (UV.base L l₀)) = c
    have h1 : psi.onV (UV.base L l₀) = UV.base E (ι.onV l₀) :=
      liftHom_base isConnected_univCover htriv
    rw [h1, shiftV_base, ← htp]
    exact congrArg UV.mk (Subtype.ext rfl)

variable {X : Complex2.{u}} {x : X.V}

theorem deckE_injective (g : Pi1 X x) : Function.Injective ((univDeck X x).smulE g) :=
  Function.LeftInverse.injective (g := (univDeck X x).smulE g⁻¹) fun _ => by
    rw [← DeckAction.mul_smulE, inv_mul_cancel, DeckAction.one_smulE]

theorem deckF_injective (g : Pi1 X x) : Function.Injective ((univDeck X x).smulF g) :=
  Function.LeftInverse.injective (g := (univDeck X x).smulF g⁻¹) fun _ => by
    rw [← DeckAction.mul_smulF, inv_mul_cancel, DeckAction.one_smulF]

end FiniteChains.Comb

namespace FiniteChains.Comb.UniversalCopy

variable {L E : Complex2.{u}} (f : Hom L E) (a : L.V)

/-! Actual components of the pullback of a universal cover to L, described
without choosing coset representatives. -/

def map g :=
  ((univDeck E (f.onV a)).cellHom g).comp (univLift L f a)

theorem projection_V g v :
    endV ((map f a g).onV v) = f.onV (endV v) := by
  change endV (deckV g (univLiftV a f v)) = _
  simp

theorem projection_E g e :
    ((map f a g).onE e).val.2 = f.onE e.val.2 := rfl

theorem projection_F g e :
    ((map f a g).onF e).val.2 = f.onF e.val.2 := rfl

def vertexPair g v :=
  ((map f a g).onV v, endV v)

def vertices g :=
  Set.range (vertexPair f a g)

def label v :=
  {w | ∃ g, v ∈ vertices f a g ∧ w ∈ vertices f a g}

theorem identified_of_meet (hE : IsConnected E)
    g h v w
    (hm : vertexPair f a g v = vertexPair f a h w) :
    ∃ k : Pi1 L a,
      (∀ x, (map f a g).onV x = (map f a h).onV (deckV k x)) ∧
      (∀ e, (map f a g).onE e = (map f a h).onE (deckE k e)) ∧
      (∀ t, (map f a g).onF t = (map f a h).onF (deckF k t)) := by
  have hend := congrArg Prod.snd hm
  obtain ⟨k, hk, _⟩ := isRegular_univProj.simply_transitive v w hend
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
    simpa only [← deckV_mul, mul_inv_cancel, deckV_one, vertexPair, map] using hV (deckV k⁻¹ x)

theorem label_on_pair (hE : IsConnected E) g v :
    label f a (vertexPair f a g v) = vertices f a g := by
  ext z
  constructor
  · rintro ⟨h, ⟨w, hw⟩, hz⟩ <;> simp_all [vertices_eq_of_meet f a hE g h v w hw.symm]
  · intro hz
    exact ⟨g, ⟨v, rfl⟩, hz⟩

theorem vertices_nonempty g : (vertices f a g).Nonempty :=
  ⟨vertexPair f a g (UV.base L a), ⟨UV.base L a, rfl⟩⟩

theorem vertices_covered (hL : IsConnected L) v l
    (hv : endV v = f.onV l) : ∃ g x, vertexPair f a g x = (v, l) := by
  obtain ⟨x, hx⟩ := endV_surjective hL l
  have hproj : endV (univLiftV a f x) = endV v := by
    simp_all
  obtain ⟨g, hg, _⟩ := isRegular_univProj.simply_transitive _ _ hproj
  exact ⟨g, x, Prod.ext hg hx⟩

theorem faces_covered (hL : IsConnected L) t l
    (ht : t.val.2 = f.onF l) :
    ∃ (g : Pi1 E (f.onV a)) (x : UF L a), (map f a g).onF x = t ∧ x.val.2 = l := by
  have hv : endV t.val.1 = f.onV (L.base l) := by
    simp_all [t.property, f.base_onF]
  obtain ⟨g, x, hx⟩ := vertices_covered f a hL t.val.1 (L.base l) hv
  let t' : UF L a := ⟨(x, l), congrArg Prod.snd hx⟩
  refine ⟨g, t', ?_, rfl⟩
  apply Subtype.ext
  change ((map f a g).onV x, f.onF l) = t.val
  have hv' :=
    congrArg (fun z : UV E (f.onV a) × L.V => z.1) hx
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
  have hvg : vertices f a h = vertices f a g := by
    grind [label_on_pair]
  have hmem : vertexPair f a h x.val.1 ∈ vertices f a g := by
    rw [← hvg]
    exact ⟨x.val.1, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨k, _, _, hkF⟩ := identified_of_meet f a hE h g x.val.1 y hy.symm
  exact ⟨deckF k x, (hkF x).symm.trans hx⟩

theorem map_injective_E (hE : Function.Injective (univLift L f a).onE)
    g : Function.Injective (map f a g).onE :=
  (deckE_injective g).comp hE

theorem map_injective_F (hF : Function.Injective (univLift L f a).onF)
    g : Function.Injective (map f a g).onF :=
  (deckF_injective g).comp hF

theorem cycle_image_mem g c
    (hc : bdry2 (uCover L a) c = 0) : chain2 (map f a g) c ∈ Pi2FromSub f (f.onV a) :=
  ⟨a, map f a g, projection_V f a g, projection_E f a g,
    projection_F f a g, c, hc, rfl⟩

end FiniteChains.Comb.UniversalCopy
