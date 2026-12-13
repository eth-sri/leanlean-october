module

public import RequestProject.CoverAlgebra
public import RequestProject.UniversalCover

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.Comb

open MonoidAlgebra
variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
  (ρ : J → FreeGroup α)

/-! ### The universal cover of a presentation complex and its two-cycles -/

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] in
theorem rel_mem_relSub j : ρ j ∈ relSub ρ :=
  Subgroup.subset_normalClosure (Set.mem_range_self j)

/-- The universal cover of the presentation complex: the cover attached to the relator
subgroup, with deck group `G = π₁(K)`. -/
abbrev univCover :=
  coverComplex (relSub ρ) ρ (rel_mem_relSub ρ)

/-- **The two-cycles of the universal cover.**  A cellular two-chain of `K̃` is a cycle
exactly when its coordinate vector over `ℤ[G]` is killed by the Fox matrix of the
presentation; that is, `π₂(K) = ker ∂₂` in explicit coordinates. -/
theorem univCover_bdry2_eq_zero_iff u :
    Comb.bdry2 (univCover ρ) u = 0 ↔
      ∀ i : α, ∑ j : J, (coords (relSub ρ) J u) j * foxMatrixPres ρ i j = 0 := by
  constructor
  · intro h
    have h' : _root_.FiniteChains.bdry2 (relSub ρ) ρ (coords (relSub ρ) J u) = 0 := by
      rw [coverComplex_bdry2 (rel_mem_relSub ρ), h, map_zero]
    intro i
    have := congrFun h' i
    exact this
  · intro h
    have h' : _root_.FiniteChains.bdry2 (relSub ρ) ρ (coords (relSub ρ) J u) = 0 := by
      funext i
      exact h i
    rw [coverComplex_bdry2 (rel_mem_relSub ρ)] at h'
    refine (coords (relSub ρ) α).injective ?_
    rw [h']
    exact (map_zero _).symm

end FiniteChains.Comb

namespace FiniteChains

open List
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### The stages of a chain of presentations are subcomplexes -/

/-- The reduced word of the image of `w` under an injective map of generating sets is the
image of the reduced word of `w`. -/
theorem toWord_map (f : α → β) (hf : Function.Injective f) w :
    (FreeGroup.map f w).toWord = w.toWord.map fun p => (f p.1, p.2) := by
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map fun p => (f p.1, p.2)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rfl
  have hred : FreeGroup.IsReduced (w.toWord.map fun p => (f p.1, p.2)) :=
    isChain_map_of_isChain _ (fun a b hab hfa => hab (hf hfa))
      FreeGroup.isReduced_toWord
  simp_all [FreeGroup.toWord_mk, hred.reduce_eq]

namespace Comb

variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u} in
/-- An inclusion of presentations — an injective map of generators and an injective map of
two-cells carrying a two-cell to one attached along the same word — is a cellular map of
the presentation complexes. -/
def presInclHom (f : α → β) (hf : Function.Injective f) ρ
    σ (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
    Hom (presComplex ρ) (presComplex σ) where
  onV _ := PUnit.unit
  onE := f
  onF := g
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF j := by
    simp_all [toWord_map]

end Comb

end FiniteChains

namespace FiniteChains.Comb

section

open MonoidAlgebra
variable {X Y : Complex2.{u}}

/-! ### The inclusion of two universal covers, and the chain map it induces -/
/-! ### The chain map induced by a cellular map -/

/-- The one-chains carried by the image of an edge path. -/
theorem pathChain_map (p : Hom X Y) l :
    pathChain (l.map fun eb => (p.onE eb.1, eb.2))
      = Finsupp.mapDomain p.onE (pathChain l) := by
  induction l with
  | nil => simp
  | cons e l ih =>
      rw [List.map_cons, pathChain_cons, pathChain_cons, ih, Finsupp.mapDomain_add]
      congr 1
      by_cases hb : e.2
      · simp [hb]
      · have hneg := (Finsupp.lmapDomain ℤ ℤ p.onE).map_neg (Finsupp.single e.1 1)
        simp_all

/-- The map of one-chains induced by a cellular map. -/
def chain1 (p : Hom X Y) :=
  Finsupp.lmapDomain ℤ ℤ p.onE

/-- The map of two-chains induced by a cellular map. -/
def chain2 (p : Hom X Y) :=
  Finsupp.lmapDomain ℤ ℤ p.onF

/-- **A cellular map is a chain map**: it commutes with the second boundary. -/
theorem bdry2_chain2 p u :
    bdry2 Y (chain2 p u) = chain1 p (bdry2 X u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp_all
  | single f n =>
      show bdry2 Y (Finsupp.mapDomain p.onF (Finsupp.single f n))
        = Finsupp.mapDomain p.onE (bdry2 X (Finsupp.single f n))
      simp [Finsupp.mapDomain_single, bdry2_single, p.att_onF, pathChain_map, Finsupp.mapDomain_smul]

variable {α β : Type u} [DecidableEq α] [DecidableEq β] {J K : Type u}

/-! ### The lift of an inclusion of presentations to the universal covers -/

omit [DecidableEq α] [DecidableEq β] in
/-- The lift of an edge path is natural in the generating set. -/
theorem liftPath_map {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
    {Msub : Subgroup (FreeGroup β)} [Msub.Normal] (f : α → β)
    (Ψ : (FreeGroup α ⧸ Nsub) →* (FreeGroup β ⧸ Msub))
    (hΨ : ∀ i, Ψ (qof Nsub i) = qof Msub (f i))
    L q :
    liftPath (L.map fun p => (f p.1, p.2)) (Ψ q)
      = (liftPath L q).map fun eb => ((Ψ eb.1.1, f eb.1.2), eb.2) := by
  induction L generalizing q with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨i, b⟩ := a
      cases b
      · grind [liftPath_cons_false]
      · grind [liftPath_cons_true]

/-- The map of fundamental groups induced by an inclusion of presentations. -/
def presInclGroupHom (f : α → β) ρ σ (g : J → K)
    (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) : PresGroup ρ →* PresGroup σ :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [← hg]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem presInclGroupHom_mk (f : α → β) ρ σ
    (g : J → K) hg w :
    presInclGroupHom f ρ σ g hg (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map f w) := rfl

/-- **The inclusion of presentations lifts to the universal covers**: the cellular map of
the universal covers whose action on cells is `(q, c) ↦ (Ψ q, c)`. -/
def univCoverInclHom (f : α → β) (hf : Function.Injective f) ρ
    σ (g : J → K) (hg : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) :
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
    show liftPath (FreeGroup.toWord (σ (g j))) (presInclGroupHom f ρ σ g hg q)
      = (liftPath (FreeGroup.toWord (ρ j)) q).map
          fun eb => ((presInclGroupHom f ρ σ g hg eb.1.1, f eb.1.2), eb.2)
    rw [hg, toWord_map f hf]
    exact liftPath_map f (presInclGroupHom f ρ σ g hg) (fun _ => rfl) _ q

end

section
variable {X Y Z : Complex2.{u}}

/-! ### `π₂` of a combinatorial two-complex, the Hurewicz map and the Cockcroft property -/
/-! ### Functoriality of the universal cover -/

theorem endpt_mapPath h : ∀ q a,
    endpt Y (h.onV a) (mapPath h q) = h.onV (endpt X a q) := by
  intro q
  induction q with
  | nil => intro a; rfl
  | cons eb t ih =>
      intro a
      show endpt Y (germTgt Y.src Y.tgt (h.onE eb.1, eb.2)) (mapPath h t) = _
      simp_all [germTgt_onE]

variable (x₀ : X.V)

/-- The image of a path from `x₀` under a cellular map. -/
def mapPathFrom (h : Hom X Y) (p : PathFrom X x₀) : PathFrom Y (h.onV x₀) :=
  ⟨mapPath h p.1, by
    simpa [endpt_mapPath] using isPath_mapPath h p.2⟩

theorem endpt_mapPathFrom h p :
    endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1 = h.onV (endpt X x₀ p.1) :=
  endpt_mapPath h p.1 x₀

/-- The map of universal covers induced by a cellular map, on vertices. -/
def univLiftV (h : Hom X Y) (c : UV X x₀) : UV Y (h.onV x₀) :=
  Quotient.map (mapPathFrom x₀ h) (by
    intro p q hpq
    show Htpy Y (h.onV x₀) (endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1)
      (mapPathFrom x₀ h p).1 (mapPathFrom x₀ h q).1
    rw [endpt_mapPathFrom]
    exact mapPath_htpy h hpq) c

@[simp] theorem univLiftV_mk (h : Hom X Y) p :
    univLiftV x₀ h (UV.mk p) = UV.mk (mapPathFrom x₀ h p) := rfl

@[simp] theorem endV_univLiftV (h : Hom X Y) c :
    endV (univLiftV x₀ h c) = h.onV (endV c) := by
  induction c using UV.ind with
  | h p => exact endpt_mapPathFrom x₀ h p

/-- On germs issued from the endpoint, the lift commutes with extension of classes. -/
theorem univLiftV_extend (h : Hom X Y) {eb : X.E × Bool} {c : UV X x₀}
    (hc : endV c = germSrc X.src X.tgt eb) :
    univLiftV x₀ h (extend eb c) = extend (h.onE eb.1, eb.2) (univLiftV x₀ h c) := by
  induction c using UV.ind with
  | h p =>
      have hpos : endpt X x₀ p.1 = germSrc X.src X.tgt eb := hc
      have hgerm :=
        germSrc_onE h eb
      have hpos' : endpt Y (h.onV x₀) (mapPathFrom x₀ h p).1
          = germSrc Y.src Y.tgt (h.onE eb.1, eb.2) := by
        rw [endpt_mapPathFrom, hgerm, hpos]
      have hl : (mapPathFrom x₀ h (extendP eb p)).1
          = (extendP (h.onE eb.1, eb.2) (mapPathFrom x₀ h p)).1 := by
        rw [extendP_pos hpos']
        show mapPath h (extendP eb p).1 = mapPath h p.1 ++ [(h.onE eb.1, eb.2)]
        simp_all [extendP_pos, mapPath]
      refine Quotient.sound ?_
      show Htpy Y (h.onV x₀) (endpt Y (h.onV x₀) (mapPathFrom x₀ h (extendP eb p)).1)
        (mapPathFrom x₀ h (extendP eb p)).1 (extendP (h.onE eb.1, eb.2) (mapPathFrom x₀ h p)).1
      rw [hl]
      exact Htpy.refl _

/-- The map of universal covers induced by a cellular map, on edges. -/
def univLiftE (h : Hom X Y) (E : UE X x₀) : UE Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h E.1.1, h.onE E.1.2), by
    rw [endV_univLiftV, E.2, h.src_onE]⟩

/-- The map of universal covers induced by a cellular map, on two-cells. -/
def univLiftF (h : Hom X Y) (F : UF X x₀) : UF Y (h.onV x₀) :=
  ⟨(univLiftV x₀ h F.1.1, h.onF F.1.2), by
    rw [endV_univLiftV, F.2, h.base_onF]⟩

theorem univLiftV_liftGerm (h : Hom X Y) {c : UV X x₀} {eb : X.E × Bool}
    hc
    hc' :
    liftGerm (univLiftV x₀ h c) (h.onE eb.1, eb.2) hc'
      = (univLiftE x₀ h (liftGerm c eb hc).1, (liftGerm c eb hc).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact (univLiftV_extend x₀ h hc).symm

theorem uLiftPath_univLiftV (h : Hom X Y) : ∀ q c w,
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath (mapPath h q) (univLiftV x₀ h c)
        = (uLiftPath q c).map fun Eb => (univLiftE x₀ h Eb.1, Eb.2) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have hc := hq.1
      have hc' : endV (univLiftV x₀ h c) = germSrc Y.src Y.tgt (h.onE eb.1, eb.2) := by
        rw [endV_univLiftV, germSrc_onE, hc]
      have hnext : IsPath X.src X.tgt t (endV (extend eb c)) w := by
        rw [endV_extend hc]; exact hq.2
      erw [uLiftPath_cons hc', uLiftPath_cons hc, List.map_cons,
        univLiftV_liftGerm, ← univLiftV_extend x₀ h hc,
        ih (extend eb c) w hnext]

section
variable (X)

/-- **The lift of a cellular map to the universal covers.** -/
def univLift (h : Hom X Y) x₀ :
    Hom (uCover X x₀) (uCover Y (h.onV x₀)) where
  onV := univLiftV x₀ h
  onE := univLiftE x₀ h
  onF := univLiftF x₀ h
  src_onE := fun _ => rfl
  tgt_onE := by
    intro E <;> exact (univLiftV_extend x₀ h (eb := (E.1.2, true)) E.2).symm
  base_onF := fun _ => rfl
  att_onF := by
    intro F
    have hbase := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    show uLiftPath (Y.att (h.onF F.1.2)) (univLiftV x₀ h F.1.1) = _
    rw [h.att_onF]
    exact uLiftPath_univLiftV x₀ h (X.att F.1.2) F.1.1 (X.base F.1.2) hatt

/-! ### `π₂`, the Hurewicz map and the Cockcroft property -/

/-- **The second homotopy module** of a two-complex at a base vertex: the two-cycles of its
universal cover.  (A two-complex has no three-cells, so `π₂ = H₂` of the universal cover is
the kernel of `∂₂`.) -/
def Pi2 x₀ :=
  LinearMap.ker (bdry2 (uCover X x₀))

/-- **The Hurewicz map** `π₂(X) → H₂(X)`: push a two-cycle of the universal cover down to the
complex. -/
def hurewicz x₀ :=
  chain2 (univProj X x₀)

end

/-- **A cellular map is zero on `π₂`**: the induced map of two-chains of the universal covers
kills every two-cycle. -/
def ZeroPi2 (h : Hom X Y) :=
  ∀ x₀ c, c ∈ Pi2 X x₀ → chain2 (univLift X h x₀) c = 0

/-- The lift of a cellular map carries `π₂` into `π₂`. -/
theorem mem_pi2_chain2_univLift h {x₀ : X.V} {c : (uCover X x₀).F →₀ ℤ}
    (hc : c ∈ Pi2 X x₀) : chain2 (univLift X h x₀) c ∈ Pi2 Y (h.onV x₀) := by
  have hchain := bdry2_chain2 (univLift X h x₀) c
  have hzero : bdry2 (uCover X x₀) c = 0 := hc
  show bdry2 (uCover Y (h.onV x₀)) (chain2 (univLift X h x₀) c) = 0
  simp_all

end

section
variable {A X Y Z : Complex2.{u}}

/-! ### The connected component of a two-complex, and `π₂` -/
/-! ### Reachable cells -/

/-- `Reach X x₀ v` : the vertex `v` is joined to `x₀` by an edge path. -/
def Reach (X : Complex2) x₀ v := ∃ p, IsPath X.src X.tgt p x₀ v

theorem reach_self X x₀ : Reach X x₀ x₀ := ⟨[], rfl⟩

theorem Reach.trans_path {x₀ a b : X.V} (h : Reach X x₀ a) {p : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p a b) : Reach X x₀ b := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ++ p, hq.append hp⟩

theorem Reach.tgt_of_src {x₀ : X.V} {e : X.E} (h : Reach X x₀ (X.src e)) :
    Reach X x₀ (X.tgt e) :=
  h.trans_path (p := [(e, true)]) ⟨rfl, rfl⟩

theorem Reach.src_of_tgt {x₀ : X.V} {e : X.E} (h : Reach X x₀ (X.tgt e)) :
    Reach X x₀ (X.src e) :=
  h.trans_path (p := [(e, false)]) ⟨rfl, rfl⟩

theorem Reach.src_of_germSrc {x₀ : X.V} {eb : X.E × Bool}
    (h : Reach X x₀ (germSrc X.src X.tgt eb)) : Reach X x₀ (X.src eb.1) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => exact h
  | false => exact Reach.src_of_tgt h

theorem Reach.germSrc_of_src {x₀ : X.V} {eb : X.E × Bool}
    (h : Reach X x₀ (X.src eb.1)) : Reach X x₀ (germSrc X.src X.tgt eb) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => exact h
  | false => exact Reach.tgt_of_src h

/-- Every edge of a path issued from a reachable vertex is reachable. -/
theorem reach_of_mem_path {x₀ : X.V} :
    ∀ {l : List (X.E × Bool)} {a b : X.V}, IsPath X.src X.tgt l a b → Reach X x₀ a →
      ∀ eb ∈ l, Reach X x₀ (X.src eb.1)
  | [], _, _, _, _, _, hm => absurd hm List.not_mem_nil
  | eb :: t, a, b, hl, ha, eb', hm => by
      have ha' := hl.1 ▸ ha
      have htail :=
        ha'.trans_path (p := [eb]) ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hm with h | h
      · subst h; exact ha'.src_of_germSrc
      · exact reach_of_mem_path hl.2 htail eb' h

section
variable (X)

/-! ### The cells of the component -/

/-- The vertices of the component of `x₀`. -/
def CV x₀ := {v : X.V // Reach X x₀ v}

/-- The edges of the component of `x₀`. -/
def CE x₀ := {e : X.E // Reach X x₀ (X.src e)}

/-- The two-cells of the component of `x₀`. -/
def CF x₀ := {f : X.F // Reach X x₀ (X.base f)}

end

variable {x₀ : X.V}

/-- The initial vertex of an edge of the component. -/
def cSrc (e : CE X x₀) : CV X x₀ := ⟨X.src e.1, e.2⟩

/-- The terminal vertex of an edge of the component. -/
def cTgt (e : CE X x₀) : CV X x₀ := ⟨X.tgt e.1, e.2.tgt_of_src⟩

open Classical in
/-- The list of oriented edges of the component carried by a list of oriented edges of the
ambient complex: unreachable edges are dropped (they never occur in the lists we lift). -/
def liftGerms X x₀ (l : List (X.E × Bool)) :
    List (CE X x₀ × Bool) :=
  l.filterMap fun eb => if h : Reach X x₀ (X.src eb.1) then some (⟨eb.1, h⟩, eb.2) else none

@[simp] theorem liftGerms_append X x₀ l l' :
    liftGerms X x₀ (l ++ l') = liftGerms X x₀ l ++ liftGerms X x₀ l' := by
  simp [liftGerms]

theorem liftGerms_cons {eb : X.E × Bool} h
    l :
    liftGerms X x₀ (eb :: l) = (⟨eb.1, h⟩, eb.2) :: liftGerms X x₀ l := by
  simp_all [liftGerms]

/-- The forgetful map on oriented edges of the component. -/
def cForget (eb : CE X x₀ × Bool) := (eb.1.1, eb.2)

@[simp] theorem liftGerms_map_cForget L :
    liftGerms X x₀ (L.map cForget) = L := by
  induction L with
  | nil => rfl
  | cons eb L ih =>
      rw [List.map_cons, liftGerms_cons, ih]
      rfl

theorem map_cForget_liftGerms {l : List (X.E × Bool)}
    (h : ∀ eb ∈ l, Reach X x₀ (X.src eb.1)) :
    (liftGerms X x₀ l).map cForget = l := by
  induction l with
  | nil => rfl
  | cons eb l ih =>
      rw [liftGerms_cons (h eb List.mem_cons_self), List.map_cons,
        ih fun e he => h e (List.mem_cons_of_mem _ he)]
      rfl

@[simp] theorem cGermSrc (eb : CE X x₀ × Bool) :
    germSrc cSrc cTgt eb = ⟨germSrc X.src X.tgt (cForget eb), eb.1.2.germSrc_of_src⟩ := by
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
    ∀ {l : List (X.E × Bool)} {a b : X.V} ha hb,
      IsPath X.src X.tgt l a b →
        IsPath cSrc cTgt (liftGerms X x₀ l) ⟨a, ha⟩ ⟨b, hb⟩
  | [], a, b, ha, hb, hl => by
      aesop
  | eb :: t, a, b, ha, hb, hl => by
      have hsrc := (hl.1 ▸ ha).src_of_germSrc
      have htgt :=
        (hl.1 ▸ ha).trans_path (p := [eb]) ⟨rfl, rfl⟩
      rw [liftGerms_cons hsrc]
      refine ⟨?_, ?_⟩
      · simpa using Subtype.ext hl.1
      · have := isPath_liftGerms htgt hb hl.2
        simpa

/-! ### The component -/

variable (X) in
/-- **The connected component** of a vertex: the subcomplex of all cells reachable from
`x₀`. -/
def component (x₀ : X.V) : Complex2 where
  V := CV X x₀
  E := CE X x₀
  F := CF X x₀
  src := cSrc
  tgt := cTgt
  base f := ⟨X.base f.1, f.2⟩
  att f := liftGerms X x₀ (X.att f.1)
  att_isLoop f := isPath_liftGerms f.2 f.2 (X.att_isLoop f.1)

instance (x₀ : X.V) [Finite X.E] : Finite (component X x₀).E := by
  show Finite (CE X x₀); unfold CE; infer_instance

instance (x₀ : X.V) [Finite X.F] : Finite (component X x₀).F := by
  show Finite (CF X x₀); unfold CF; infer_instance

/-- The component is connected. -/
theorem component_isConnected x₀ : IsConnected (component X x₀) := by
  rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩
  refine ⟨liftGerms X x₀ (revPath p ++ q), ?_⟩
  exact isPath_liftGerms _ _ ((isPath_revPath hp).append hq)

variable (X) in
/-- The inclusion of the component into the complex. -/
def componentIncl x₀ : Hom (component X x₀) X where
  onV := Subtype.val
  onE := Subtype.val
  onF := Subtype.val
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    refine (map_cForget_liftGerms ?_).symm
    exact reach_of_mem_path (X.att_isLoop f.1) f.2

theorem componentIncl_injective_onF x₀ :
    Function.Injective (componentIncl X x₀).onF := fun _ _ h => Subtype.ext h

/-! ### Corestriction of a cellular map to a component -/

/-- Two cellular maps agreeing on cells of every dimension are equal. -/
theorem Hom.ext' {f g : Hom X Y} (hV : f.onV = g.onV) (hE : f.onE = g.onE)
    (hF : f.onF = g.onF) : f = g := by
  cases f <;> simp_all

/-! ### Homotopies take place inside the component -/

/-- An elementary homotopy of the ambient complex between paths issued from a reachable
vertex lifts to the component. -/
theorem step_liftGerms {a b : X.V} ha hb
    {l l' : List (X.E × Bool)} (hstep : Step X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hPl := isPath_liftGerms ha hb hl
  have hPl' := isPath_liftGerms ha hb hl'
  rcases hc with ⟨p, q, eb, hlEq, hl'Eq⟩ | ⟨p, q, f, hlEq, hl'Eq⟩
  · have hmem : eb ∈ l := by
      simp_all
    have hsrc := reach_of_mem_path hl ha eb hmem
    refine Htpy.of_step ⟨hPl, hPl', Or.inl ⟨liftGerms X x₀ p, liftGerms X x₀ q,
      (⟨eb.1, hsrc⟩, eb.2), ?_, ?_⟩⟩
    · rw [hlEq, liftGerms_append, liftGerms_cons,
        liftGerms_cons]
      rfl
    · simp_all
  · by_cases hatt : X.att f = []
    · simpa [hlEq, hl'Eq, hatt] using Htpy.refl _
    · obtain ⟨eb, t, hsplit⟩ : ∃ eb t, X.att f = eb :: t := by
        cases hx : X.att f <;> simp_all
      have hmem : eb ∈ l := by
        simp_all
      have hsrc := reach_of_mem_path hl ha eb hmem
      have hbase : Reach X x₀ (X.base f) := by
        have hloop := X.att_isLoop f
        rw [hsplit] at hloop
        rw [hloop.1]
        exact hsrc.germSrc_of_src
      refine Htpy.of_step ⟨hPl, hPl', Or.inr ⟨liftGerms X x₀ p, liftGerms X x₀ q,
        ⟨f, hbase⟩, ?_, ?_⟩⟩
      · rw [hlEq, liftGerms_append, liftGerms_append]
        rfl
      · simp_all

/-- **A homotopy of the ambient complex between paths issued from a reachable vertex already
takes place inside the component.** -/
theorem htpy_liftGerms {a b : X.V} ha hb
    {l l' : List (X.E × Bool)} (h : Htpy X a b l l') :
    Htpy (component X x₀) ⟨a, ha⟩ ⟨b, hb⟩ (liftGerms X x₀ l) (liftGerms X x₀ l') := by
  induction h with
  | refl => exact Htpy.refl _
  | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with hs | hs
      · exact step_liftGerms ha hb hs
      · exact (step_liftGerms ha hb hs).symm

/-! ### The universal cover of a component -/

theorem mapPath_componentIncl x₀ l :
    mapPath (componentIncl X x₀) l = l.map cForget := rfl

/-! ### Functoriality of the lift to universal covers -/

theorem univLiftV_comp (g : Hom Y Z) f (x₀ : X.V) c :
    univLiftV (f.onV x₀) g (univLiftV x₀ f c) = univLiftV x₀ (g.comp f) c := by
  induction c using UV.ind with
  | h p =>
      refine Quotient.sound ?_
      have hlist : mapPath g (mapPath f p.1) = mapPath (g.comp f) p.1 := by
        simp only [mapPath, List.map_map]
        rfl
      show Htpy Z (g.onV (f.onV x₀)) _ (mapPath g (mapPath f p.1)) (mapPath (g.comp f) p.1)
      rw [hlist]
      exact Htpy.refl _

theorem univLiftF_comp (g : Hom Y Z) f (x₀ : X.V) F :
    univLiftF (f.onV x₀) g (univLiftF x₀ f F) = univLiftF x₀ (g.comp f) F :=
  Subtype.ext (Prod.ext (univLiftV_comp g f x₀ F.1.1) rfl)

/-! ### Zero on `π₂` passes to components -/

/-- **Precomposition preserves being zero on `π₂`.** -/
theorem zeroPi2_comp_right (g : Hom Y Z) (f : Hom X Y) (hz : ZeroPi2 g) :
    ZeroPi2 (g.comp f) := by
  intro x₀ c hc
  have hcycle :=
    mem_pi2_chain2_univLift f hc
  have hg := hz (f.onV x₀) (chain2 (univLift X f x₀) c) hcycle
  have hfun : ∀ F : UF X x₀, (univLift Y g (f.onV x₀)).onF ((univLift X f x₀).onF F)
      = (univLift X (g.comp f) x₀).onF F := fun F => univLiftF_comp g f x₀ F
  have : Finsupp.mapDomain (univLift X (g.comp f) x₀).onF c
      = Finsupp.mapDomain (univLift Y g (f.onV x₀)).onF
        (Finsupp.mapDomain (univLift X f x₀).onF c) := by
    rw [← Finsupp.mapDomain_comp]
    simp_all
  show Finsupp.mapDomain (univLift X (g.comp f) x₀).onF c = 0
  rw [this]
  exact hg

end

section
variable {X : Complex2.{u}} {G : Type v} [Group G]

/-! Deck transformations act on genuine cellular chains and preserve their boundary. -/

/-- The cellular self-map supplied by a deck transformation. -/
def DeckAction.cellHom (D : DeckAction X G) (g : G) : Hom X X where
  onV := D.smulV g
  onE := D.smulE g
  onF := D.smulF g
  src_onE := D.src_smul g
  tgt_onE := D.tgt_smul g
  base_onF := D.base_smul g
  att_onF := D.att_smul g

def DeckAction.faceChains (D : DeckAction X G) g := chain2 (D.cellHom g)

theorem DeckAction.faceChains_boundary (D : DeckAction X G) g c :
    bdry2 X (D.faceChains g c) = chain1 (D.cellHom g) (bdry2 X c) :=
  bdry2_chain2 _ _

theorem DeckAction.faceChains_mul (D : DeckAction X G) g h c :
    D.faceChains (g * h) c = D.faceChains g (D.faceChains h c) := by
  change Finsupp.mapDomain (D.smulF (g * h)) c =
    Finsupp.mapDomain (D.smulF g) (Finsupp.mapDomain (D.smulF h) c)
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f c) (funext (D.mul_smulF g h))

/-- Transport a concrete filling along a deck transformation. -/
theorem DeckAction.transport_filling (D : DeckAction X G) g
    c p (hc : bdry2 X c = pathChain p) :
    bdry2 X (D.faceChains g c) = pathChain (mapPath (D.cellHom g) p) := by
  rw [D.faceChains_boundary, hc]
  exact (pathChain_map ..).symm

/-- Forgetting the deck coordinate is invariant under the actual universal-cover action. -/
theorem hurewicz_deck_faceChains a g
    c :
    hurewicz X a ((univDeck X a).faceChains g c) = hurewicz X a c := by
  change Finsupp.mapDomain (univProj X a).onF
    (Finsupp.mapDomain (deckF g) c) = Finsupp.mapDomain (univProj X a).onF c
  rw [← Finsupp.mapDomain_comp]
  rfl

end

variable {X Y : Complex2.{u}}

/-! Vertex-chain naturality of actual cellular maps. -/

def chain0 (f : Hom X Y) :=
  Finsupp.lmapDomain ℤ ℤ f.onV

/-- Actual cellular maps commute with the edge-to-vertex boundary. -/
theorem bdry1_chain1 f z :
    bdry1 Y (chain1 f z) = chain0 f (bdry1 X z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp_all
  | single e n =>
      change bdry1 Y (Finsupp.mapDomain f.onE (Finsupp.single e n)) = _
      simp [Finsupp.mapDomain_single, bdry1_single, map_smul, map_sub, chain0, f.src_onE, f.tgt_onE]

/-! An injective fundamental-group inclusion embeds its genuine universal-cover vertices. -/

theorem univLiftV_deckV (f : Hom X Y) a g v :
    univLiftV a f (deckV g v) = deckV (pi1Map f a g) (univLiftV a f v) := by
  induction g using Quotient.ind with
  | _ p =>
    induction v using UV.ind with
    | h q =>
      change UV.mk (mapPathFrom a f (deckP p q)) =
        UV.mk (deckP ⟨mapPath f p.1, isPath_mapPath f p.2⟩ (mapPathFrom a f q))
      congr 1
      apply Subtype.ext
      exact mapPath_append f p.1 q.1

theorem deckV_free a g (v : UV X a)
    (h : deckV g v = v) : g = 1 := by
  obtain ⟨d, _, hu⟩ := isRegular_univProj.simply_transitive v v rfl
  exact (hu g h).trans (hu 1 (deckV_one v)).symm

variable {p : Hom X Y} (hp : IsCovering p) (a : X.V)
include hp

/-! A genuine covering induces bijective universal-cover vertices and two-cells. -/

theorem univLiftV_injective_of_covering : Function.Injective (univLiftV a p) := by
  intro v w h
  induction v using UV.ind with
  | h m =>
    induction w using UV.ind with
    | h n =>
      have hh : Htpy Y (p.onV a) (p.onV (endpt X a m.1))
          (mapPath p m.1) (mapPath p n.1) := by
        have ht := Quotient.exact h
        change Htpy Y (p.onV a) (endpt Y (p.onV a) (mapPath p m.1))
          (mapPath p m.1) (mapPath p n.1) at ht
        simp_all [endpt_mapPath]
      obtain ⟨l, hl, hmap, hml⟩ := lift_htpy hp m.2 hh
      have hn := liftPath_unique hp l n.1 a _ _ hl n.2 hmap
      apply UV.sound
      simp_all

theorem univLiftV_surjective_of_covering : Function.Surjective (univLiftV a p) := by
  intro v
  induction v using UV.ind with
  | h n =>
    obtain ⟨l, b, hl, hmap⟩ := exists_liftPathAt hp n.1 a _ n.2
    have hl' : IsPath X.src X.tgt l a (endpt X a l) := by
      rw [endpt_eq_of_isPath hl]
      exact hl
    refine ⟨UV.mk ⟨l, hl'⟩, ?_⟩
    rw [univLiftV_mk]
    congr 1
    exact Subtype.ext hmap

theorem univLiftF_injective_of_covering : Function.Injective (univLiftF a p) := by
  intro v w h
  have hv := univLiftV_injective_of_covering hp a
    (congrArg (fun f : UF Y (p.onV a) => f.1.1) h)
  have hf :=
    congrArg (fun f : UF Y (p.onV a) => f.1.2) h
  have hb := v.2.symm.trans ((congrArg endV hv).trans w.2)
  have hc := hp.cell.1 (Subtype.ext (Prod.ext hf hb))
  exact Subtype.ext (Prod.ext hv hc)

theorem univLiftF_surjective_of_covering : Function.Surjective (univLiftF a p) := by
  intro t
  obtain ⟨v, hv⟩ := univLiftV_surjective_of_covering hp a t.1.1
  have he : p.onV (endV v) = endV t.1.1 := by
    rw [← endV_univLiftV, hv]
  obtain ⟨f, ⟨hf, hb⟩, _⟩ := exists_unique_liftCell hp t.1.2 (t.2.symm.trans he.symm)
  refine ⟨⟨(v, f), hb.symm⟩, ?_⟩
  exact Subtype.ext (Prod.ext hv hf)

theorem univLiftE_injective_of_covering : Function.Injective (univLiftE a p) := by
  intro v w h
  have hv := univLiftV_injective_of_covering hp a
    (congrArg (fun e : UE Y (p.onV a) => e.1.1) h)
  have he :=
    congrArg (fun e : UE Y (p.onV a) => e.1.2) h
  have hs :=
    w.2.symm.trans (congrArg endV hv.symm)
  have hg := liftGerm_unique hp (x := (v.1.2, true))
    (y := (w.1.2, true)) v.2.symm hs (Prod.ext he rfl)
  exact Subtype.ext (Prod.ext hv (congrArg Prod.fst hg))

theorem univLift_cycle_iff_of_covering c :
    bdry2 (uCover Y (p.onV a)) (chain2 (univLift X p a) c) = 0 ↔
      bdry2 (uCover X a) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (univLiftE_injective_of_covering hp a)
    assumption
  · simp_all

theorem exists_unique_cycle_lift_of_covering c
    (hc : bdry2 (uCover Y (p.onV a)) c = 0) :
    ∃! d : UF X a →₀ ℤ,
      chain2 (univLift X p a) d = c ∧ bdry2 (uCover X a) d = 0 := by
  obtain ⟨d, hd⟩ := Finsupp.mapDomain_surjective (univLiftF_surjective_of_covering hp a) c
  have hd' : chain2 (univLift X p a) d = c := hd
  refine ⟨d, ⟨hd', (univLift_cycle_iff_of_covering hp a d).mp (by simp_all)⟩, ?_⟩
  intro e he
  exact Finsupp.mapDomain_injective (univLiftF_injective_of_covering hp a) (he.1.trans hd'.symm)

end FiniteChains.Comb
