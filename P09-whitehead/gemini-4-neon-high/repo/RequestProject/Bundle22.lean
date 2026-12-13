module

public import RequestProject.Bundle21
public import RequestProject.Bundle08
public import RequestProject.Bundle03
public import RequestProject.Bundle20
public import RequestProject.Bundle11
public import RequestProject.Bundle01
public import Mathlib.GroupTheory.PushoutI
public import RequestProject.Bundle09
public import RequestProject.Bundle13

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

/-! Exact first-edge coefficients after a monotone map and order-chain
normalization. Degenerate tail edges are allowed. Written, unverified proofs. -/


namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

def normalizedWeakChain1To (f : P → Q) (hf : Monotone f) :
    (OrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp (chain1 (orderCxMap f hf))

theorem normalizeOrdEdge_apply_zero_of_endpoints_ne
    (d : OrdEdge Q) (e : StrictOrdEdge Q) (h : d.1 ≠ e.1) :
    normalizeOrdEdge d e = 0 := by
  unfold normalizeOrdEdge
  grind

theorem normalizedWeakChain1To_single (f : P → Q) hf
    d n :
    normalizedWeakChain1To f hf (Finsupp.single d n) =
      n • normalizeOrdEdge ((orderCxMap f hf).onE d) := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
    (Finsupp.single d n)) = _
  rw [Finsupp.mapDomain_single, normalizeOrdChain1_single]

theorem normalizedWeakChain1To_path_apply_zero
    (f : P → Q) hf p
    e
    (hp : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain p) e = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have ha := hp a (List.mem_cons_self ..)
      have ht := ih (fun b hb => hp b (List.mem_cons_of_mem a hb))
      have hs : normalizedWeakChain1To f hf (Finsupp.single a.1 (1 : ℤ)) e = 0 := by
        rw [normalizedWeakChain1To_single, one_smul]
        exact normalizeOrdEdge_apply_zero_of_endpoints_ne _ e ha
      grind [pathChain_cons, Bool.false_eq_true, Finsupp.add_apply, Finsupp.neg_apply]

theorem normalizedWeakChain1To_positive_first_coefficient
    (f : P → Q) hf d
    p e₀ e
    (hfirst : e₀.1 = (f d.1.1, f d.1.2))
    (htail : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain ((d, true) :: p)) e =
      if e₀ = e then 1 else 0 := by
  have hne : f d.1.1 ≠ f d.1.2 := by grind
  have hs : normalizeOrdEdge ((orderCxMap f hf).onE d) = Finsupp.single e₀ 1 := by
    unfold normalizeOrdEdge
    dsimp only [orderCxMap]
    rw [dif_neg hne]
    congr 1
    exact Subtype.ext hfirst.symm
  grind [pathChain_cons, Finsupp.add_apply, normalizedWeakChain1To_single, one_smul, normalizedWeakChain1To_path_apply_zero]

theorem normalizedWeakChain1To_normalize (f : P → Q) hf
    (c : OrdEdge P →₀ ℤ) :
    normalizedWeakChain1To f hf c =
      normalizedChain1To f hf (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | single e n =>
      rw [normalizedWeakChain1To_single, normalizeOrdChain1_single, map_smul]
      congr 1
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · subst b
        simp [normalizeOrdEdge, orderCxMap]
      · have hlt := lt_of_le_of_ne hab he
        have hn : normalizeOrdEdge (⟨(a, b), hab⟩ : OrdEdge P) =
            Finsupp.single (⟨(a, b), hlt⟩ : StrictOrdEdge P) 1 := by
          simp [normalizeOrdEdge, he]
        rw [hn]
        change normalizeOrdEdge ((orderCxMap f hf).onE ⟨(a, b), hab⟩) =
          normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
            (Finsupp.mapDomain (strictOrderIncl P).onE
              (Finsupp.single (⟨(a, b), hlt⟩ : StrictOrdEdge P) (1 : ℤ))))
        rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          normalizeOrdChain1_single, one_smul]
        rfl

  | _ => simp_all
theorem normalizeOrdChain1_strict_map (f : P → Q) hf
    (c : OrdEdge P →₀ ℤ) :
    normalizeOrdChain1 (chain1 (orderCxMap f hf.monotone) c) =
      chain1 (strictOrderCxMap f hf) (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | single e n =>
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · subst b
        simp [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap]
      · have hlt := lt_of_le_of_ne hab he
        simp [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap,
          strictOrderCxMap, he, (hf hlt).ne]

  | _ => simp_all
end FiniteChains.Comb

/-! Sheetwise marking coefficients survive the actual lower-lift / chainMax
map and order normalization. Written proof terms; no Lean run performed. -/

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedSurfaceForward : namedAttachingCover q ρ u → NamedSurfaceCover ρ q u :=
  attachingToSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

theorem namedSurfaceForward_monotone : Monotone (namedSurfaceForward q ρ u) :=
  attachingToSurfaceCover_monotone (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)

abbrev namedAttachingSurfaceChain1 :=
  attachingSurfaceChain1 (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)
    (namedQuotientPos_isConnected ρ q u)

abbrev namedAttachingDeckHom (g : QuotientMarkingGroup q ρ u) :=
  orderCxMap (namedAttachingDeck ρ q u g) (namedAttachingDeck ρ q u g).monotone

theorem exists_referenceMarkingFirst i :
    ∃ e,
      ∃ p,
        namedAttachingMarkingPath q ρ u hrho 1 i = (e, true) :: p ∧
        e.1.1 = namedAttachingReference q ρ u hrho 1 ∧
        (namedAttachingProjection q ρ u).onE e = markingFirstEdge q i ∧
        mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
  have hm := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).2
  rw [gSig_first_edge] at hm
  cases hp : namedAttachingMarkingPath q ρ u hrho 1 i with
  | nil => simp_all
  | cons a p =>
      have hm' : ((namedAttachingProjection q ρ u).onE a.1, a.2) =
          (markingFirstEdge q i, true) ∧
          mapPath (namedAttachingProjection q ρ u) p = markingTail q i := by
        simpa only [hp, mapPath, List.map_cons, List.cons.injEq] using hm
      have hb := congrArg Prod.snd hm'.1
      have he := congrArg Prod.fst hm'.1
      have hs := (namedAttachingMarkingPath_spec q ρ u hrho 1 i).1
      rw [hp] at hs
      refine ⟨a.1, p, ?_, ?_, he, hm'.2⟩
      · aesop
      · aesop

def referenceMarkingFirst (i : Fin q × Bool) : OrdEdge (namedAttachingCover q ρ u) :=
  Classical.choose (exists_referenceMarkingFirst q ρ u hrho i)

def referenceMarkingTail (i : Fin q × Bool) :
    List (OrdEdge (namedAttachingCover q ρ u) × Bool) :=
  Classical.choose (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

theorem referenceMarkingFirst_spec i :
    namedAttachingMarkingPath q ρ u hrho 1 i =
        (referenceMarkingFirst q ρ u hrho i, true) :: referenceMarkingTail q ρ u hrho i ∧
      (referenceMarkingFirst q ρ u hrho i).1.1 = namedAttachingReference q ρ u hrho 1 ∧
      (namedAttachingProjection q ρ u).onE (referenceMarkingFirst q ρ u hrho i) =
        markingFirstEdge q i ∧
      mapPath (namedAttachingProjection q ρ u) (referenceMarkingTail q ρ u hrho i) =
        markingTail q i :=
  Classical.choose_spec (Classical.choose_spec (exists_referenceMarkingFirst q ρ u hrho i))

def allNamedAttachingMarkingPath (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  mapPath (namedAttachingDeckHom q ρ u g) (namedAttachingMarkingPath q ρ u hrho 1 i)

def allNamedAttachingFirst (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  (namedAttachingDeckHom q ρ u g).onE (referenceMarkingFirst q ρ u hrho i)

def allNamedAttachingTail (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :=
  mapPath (namedAttachingDeckHom q ρ u g) (referenceMarkingTail q ρ u hrho i)

theorem allNamedAttachingMarkingPath_cons g
    i :
    allNamedAttachingMarkingPath q ρ u hrho g i =
      (allNamedAttachingFirst q ρ u hrho g i, true) :: allNamedAttachingTail q ρ u hrho g i := by
  simpa [allNamedAttachingMarkingPath, allNamedAttachingFirst,
    allNamedAttachingTail, mapPath, List.map_cons] using
    congrArg (mapPath (namedAttachingDeckHom q ρ u g))
      (referenceMarkingFirst_spec q ρ u hrho i).1

theorem allNamedAttachingFirst_lastEndpoints g
    i :
    (namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1),
      namedSurfaceProjection ρ q u
        (namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2)) =
      (markingBaseCell q, markingBedCell q i false) := by
  have he := (referenceMarkingFirst_spec q ρ u hrho i).2.2.1
  have hs := congrArg (fun e => e.1.1) he
  have ht := congrArg (fun e => e.1.2) he
  change qAttachingCoverEnd (namedQuotientBase ρ q u)
    (referenceMarkingFirst q ρ u hrho i).1.1 = (markingFirstEdge q i).1.1 at hs
  change qAttachingCoverEnd (namedQuotientBase ρ q u)
    (referenceMarkingFirst q ρ u hrho i).1.2 = (markingFirstEdge q i).1.2 at ht
  change (chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.1)),
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.2))) = _
  rw [namedAttachingDeck_projection, namedAttachingDeck_projection, hs, ht]
  simp [markingFirstEdge, markingBaseFlag, chainMax_spx1, chainMax_spx2]

theorem allNamedAttachingFirst_surface_strict g
    i :
    namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1 <
      namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2 := by
  apply lt_of_le_of_ne ((namedSurfaceForward_monotone q ρ u)
    (allNamedAttachingFirst q ρ u hrho g i).2)
  intro he
  have hp := allNamedAttachingFirst_lastEndpoints q ρ u hrho g i
  have hs := congrArg Prod.fst hp
  have ht := congrArg Prod.snd hp
  have hh := congrArg (namedSurfaceProjection ρ q u) he
  dsimp only at hs ht
  rw [hs, ht] at hh
  cases hh

def allNamedSurfaceFirst (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    StrictOrdEdge (NamedSurfaceCover ρ q u) :=
  ⟨(namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.1,
      namedSurfaceForward q ρ u (allNamedAttachingFirst q ρ u hrho g i).1.2),
    allNamedAttachingFirst_surface_strict q ρ u hrho g i⟩

theorem allNamedSurfaceFirst_source g
    i :
    (allNamedSurfaceFirst q ρ u hrho g i).1.1 =
      namedSurfaceDeck ρ q u g
        (namedSurfaceForward q ρ u (namedAttachingReference q ρ u hrho 1)) := by
  change namedSurfaceForward q ρ u
      (namedAttachingDeck ρ q u g (referenceMarkingFirst q ρ u hrho i).1.1) = _
  rw [(referenceMarkingFirst_spec q ρ u hrho i).2.1]
  exact namedAttachingToSurface_deck ρ q u g _

theorem allNamedSurfaceFirst_target_projection g
    i :
    namedSurfaceProjection ρ q u (allNamedSurfaceFirst q ρ u hrho g i).1.2 =
      markingBedCell q i false :=
  congrArg Prod.snd (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)

theorem allNamedSurfaceFirst_injective :
    Function.Injective (fun x : QuotientMarkingGroup q ρ u × (Fin q × Bool) =>
      allNamedSurfaceFirst q ρ u hrho x.1 x.2) := by
  intro x y h
  have hs := congrArg (fun e : StrictOrdEdge (NamedSurfaceCover ρ q u) => e.1.1) h
  rw [allNamedSurfaceFirst_source, allNamedSurfaceFirst_source] at hs
  have hg := congrArg (fun v : NamedSurfaceCover ρ q u => v.1.1) hs
  have hg' := deckV_injective_in_group _
    (namedSurfaceForward q ρ u (namedAttachingReference q ρ u hrho 1)).1.1 hg
  have ht := congrArg (fun e : StrictOrdEdge (NamedSurfaceCover ρ q u) =>
    namedSurfaceProjection ρ q u e.1.2) h
  rw [allNamedSurfaceFirst_target_projection, allNamedSurfaceFirst_target_projection] at ht
  have hi := congrArg (fun z : Fin q × Bool × Bool => (z.1, z.2.1)) (Cell.bed.inj ht)
  grind

theorem markingTail_lastEndpoints_avoids i j
    a (ha : a ∈ markingTail q j) :
    (chainMax a.1.1.1, chainMax a.1.1.2) ≠
      (markingBaseCell q, markingBedCell q i false) := by
  simp [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingBedBaseFlag, markingBedMidFlag, markingMidFlag, markingBaseFlag,
      markingBaseCell, markingBedCell, markingMidCell]
  all_goals intro h
  all_goals grind

theorem allNamedAttachingTail_surface_avoids g h
    i j a
    (ha : a ∈ allNamedAttachingTail q ρ u hrho h j) :
    (namedSurfaceForward q ρ u a.1.1.1, namedSurfaceForward q ρ u a.1.1.2) ≠
      (allNamedSurfaceFirst q ρ u hrho g i).1 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hb' : ((namedAttachingProjection q ρ u).onE b.1, b.2) ∈ markingTail q j := by
    rw [← (referenceMarkingFirst_spec q ρ u hrho j).2.2.2]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  intro he
  have hp := (congrArg (fun z =>
    (namedSurfaceProjection ρ q u z.1, namedSurfaceProjection ρ q u z.2)) he).trans
      (allNamedAttachingFirst_lastEndpoints q ρ u hrho g i)
  change (chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u h b.1.1.1)),
    chainMax (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingDeck ρ q u h b.1.1.2))) = _ at hp
  rw [namedAttachingDeck_projection, namedAttachingDeck_projection] at hp
  exact markingTail_lastEndpoints_avoids q i j _ hb' hp

def allNamedAttachingMarkingChains :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (allNamedAttachingMarkingPath q ρ u hrho x.1 x.2))

def allNamedSurfaceMarkingChains :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  (normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
    (allNamedAttachingMarkingChains q ρ u hrho)

theorem allNamedSurfaceMarkingChains_coefficient
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ)
    g i :
    allNamedSurfaceMarkingChains q ρ u hrho c (allNamedSurfaceFirst q ρ u hrho g i) = c (g, i) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      change normalizedWeakChain1To _ _
        (allNamedAttachingMarkingChains q ρ u hrho (Finsupp.single x n)) _ = _
      rw [allNamedAttachingMarkingChains, Finsupp.linearCombination_single ℤ, map_zsmul,
        Finsupp.smul_apply, allNamedAttachingMarkingPath_cons,
        normalizedWeakChain1To_positive_first_coefficient _ _ _ _
          (allNamedSurfaceFirst q ρ u hrho x.1 x.2) _ rfl
          (allNamedAttachingTail_surface_avoids q ρ u hrho g x.1 i x.2)]
      have hinj := allNamedSurfaceFirst_injective q ρ u hrho
      have heq : allNamedSurfaceFirst q ρ u hrho x.1 x.2 =
          allNamedSurfaceFirst q ρ u hrho g i ↔ x = (g, i) := by
        constructor
        · tauto
        · simp_all
      aesop

  | _ => simp_all
theorem allNamedSurfaceMarkingChains_injective :
    Function.Injective (allNamedSurfaceMarkingChains q ρ u hrho) := by
  intro c d he
  ext x
  have h := congrArg (fun z =>
    z (allNamedSurfaceFirst q ρ u hrho x.1 x.2)) he
  simpa [allNamedSurfaceMarkingChains_coefficient] using h

theorem namedAttachingIntoUniversal_chain1_injective :
    Function.Injective (chain1 (namedAttachingIntoUniversal q ρ u)) := by
  apply Finsupp.mapDomain_injective
  intro e f h
  have he := uOrderEdge_injective h
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg (fun d => d.1.1) he))
    (Subtype.ext (congrArg (fun d => d.1.2) he))

theorem allNamedAttachingMarkingChains_image
    c :
    chain1 (namedAttachingIntoUniversal q ρ u) (allNamedAttachingMarkingChains q ρ u hrho c) =
      allQuotientSurfaceMarkingChains q ρ u c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      simp [allNamedAttachingMarkingChains, allQuotientSurfaceMarkingChains,
        liftedMarkingChainMap, Finsupp.linearCombination_single ℤ, map_smul]
      erw [Finsupp.linearCombination_single ℤ]
      apply congrArg (fun z => n • z)
      have hbase : chain1 (namedAttachingIntoUniversal q ρ u)
          (pathChain (namedAttachingMarkingPath q ρ u hrho 1 x.2)) =
          pathChain (uLiftPath
            (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
            (quotientCylinderVertex q ρ u)) := by
        change Finsupp.mapDomain (namedAttachingIntoUniversal q ρ u).onE _ = _
        rw [← pathChain_map]
        change pathChain (mapPath (namedAttachingIntoUniversal q ρ u)
          (namedAttachingMarkingPath q ρ u hrho 1 x.2)) = _
        rw [namedAttachingMarkingPath_image]
        simp [map_one, deckV_one]
      have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
          (orderCx (namedQuotientPos ρ q u)).tgt
          (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
          (endV (quotientCylinderVertex q ρ u))
          ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
        rw [quotientCylinderVertex_end]
        exact isPath_mapPath _ (surfaceOldMarking_isPath q x.2)
      unfold allNamedAttachingMarkingPath
      rw [mapPath, pathChain_map]
      change chain1 (namedAttachingIntoUniversal q ρ u)
        (chain1 (namedAttachingDeckHom q ρ u x.1)
          (pathChain (namedAttachingMarkingPath q ρ u hrho 1 x.2))) = _
      rw [namedAttachingIntoUniversal_chain1_deck, hbase]
      simpa [quotientSurfaceMarking_first_edge, allQuotientMarkingVertex] using
        univDeck_pathChain (K := orderCx (namedQuotientPos ρ q u))
          (namedQuotientBase ρ q u) x.1 (quotientCylinderVertex q ρ u) hp

  | _ => simp_all
theorem namedAttachingMarkingChains_factor
    c :
    namedAttachingMarkingChains q ρ u hrho c =
      allNamedAttachingMarkingChains q ρ u hrho
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  apply namedAttachingIntoUniversal_chain1_injective q ρ u
  rw [namedAttachingMarkingChains_image, allNamedAttachingMarkingChains_image,
    quotientSurfaceMarkingChains_factor]

theorem namedSurfaceMarkingChains_factor
    c :
    normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
        (namedAttachingMarkingChains q ρ u hrho c) =
      allNamedSurfaceMarkingChains q ρ u hrho
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) :=
  congrArg
    (normalizedWeakChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u))
    (namedAttachingMarkingChains_factor q ρ u hrho c)

theorem allNamedAttachingMarkingChains_translate g
    c :
    allNamedAttachingMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (namedAttachingDeckHom q ρ u g) (allNamedAttachingMarkingChains q ρ u hrho c) := by
  apply namedAttachingIntoUniversal_chain1_injective q ρ u
  rw [allNamedAttachingMarkingChains_image, namedAttachingIntoUniversal_chain1_deck,
    allNamedAttachingMarkingChains_image, allQuotientSurfaceMarkingChains_translate]

theorem namedSurfaceForward_deck_square g :
    (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)).comp
        (namedAttachingDeckHom q ρ u g) =
      (orderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).monotone).comp
        (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)) := by
  apply Hom.ext'
  · funext p
    exact namedAttachingToSurface_deck ρ q u g p
  · funext e
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g e.1.1)
      (namedAttachingToSurface_deck ρ q u g e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.1)
      (Prod.ext (namedAttachingToSurface_deck ρ q u g t.1.2.1)
        (namedAttachingToSurface_deck ρ q u g t.1.2.2))

theorem allNamedSurfaceMarkingChains_translate g
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c) =
      chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (allNamedSurfaceMarkingChains q ρ u hrho c) := by
  change normalizeOrdChain1
    (chain1 (orderCxMap (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u))
      (allNamedAttachingMarkingChains q ρ u hrho (ReceivedTree.translateCellChain g c))) = _
  rw [allNamedAttachingMarkingChains_translate, ← chain1_comp_apply,
    namedSurfaceForward_deck_square, chain1_comp_apply,
    normalizeOrdChain1_strict_map (namedSurfaceDeck ρ q u g)
      (namedSurfaceDeck ρ q u g).strictMono]
  rfl

theorem allNamedSurfaceMarkingChains_multiply
    w
    c :
    allNamedSurfaceMarkingChains q ρ u hrho (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (allNamedSurfaceMarkingChains q ρ u hrho c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      have hm : ReceivedTree.multiplyCellChain c (MonoidAlgebra.single g n) =
          n • ReceivedTree.translateCellChain g c := by
        simp [ReceivedTree.multiplyCellChain]
      rw [hm, map_zsmul, allNamedSurfaceMarkingChains_translate]
      simp


  | _ => simp_all
end FiniteChains.Davis.Genus

/-! The boundary of the actual polygon reconstruction recovers the complete
marked boundary before old-chain comparison. No independent marking-scalar
hypothesis remains.  -/


namespace FiniteChains.Comb
open Nerve
variable {P : Type u} [PartialOrder P]

theorem decodeOrdNerve2_boundary_of_encoded_boundary
    c (hc : c ∈ Inc P) (hd : lengthProjection 3 c = c)
    b (hb : Nerve.bdry c = ordNerveChain1 b) :
    Comb.bdry2 (orderCx P) (decodeOrdNerve2 c) = b := by
  apply ordNerveChain1_injective
  rw [ordNerveChain1_bdry2, ordNerveChain2_decode hc, hd, hb]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

/-- Decode and normalize the genuine marked boundary of the attaching chain.
All coefficients and cover sheets are retained. -/
theorem namedAttachingNerveSurfaceChain_marked_boundary
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c)
    (b : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ)
    (hb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b) :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedAttachingNerveSurfaceChain ρ q u c) =
      namedAttachingSurfaceChain1 q ρ u
        (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho b)) := by
  have hdecoded :=
    decodeOrdNerve2_boundary_of_encoded_boundary c hc hd
      (namedAttachingMarkingChains q ρ u hrho b) hb
  erw [bdry2_normalizeOrdChain2, bdry2_chain2, hdecoded]
  exact normalizedWeakChain1To_normalize
    (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
    (namedAttachingMarkingChains q ρ u hrho b)

theorem namedPolygonMultipleAt_boundary v
    w :
    Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))
        (namedPolygonMultipleAt ρ q u v w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u)) (namedPolygonFillingAt ρ q u v))) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | single g n =>
      let f := fun g => chain2
        (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
        (namedPolygonFillingAt ρ q u v)
      have hm : namedPolygonMultipleAt ρ q u v (MonoidAlgebra.single g n) = n • f g := by
        exact Finsupp.linearCombination_single ℤ n g
      rw [hm, map_zsmul, bdry2_chain2]
      simp


  | _ => simp_all
end FiniteChains.Davis.Genus

/-! The actual marking boundary supplies polygon relativity automatically.
Consequently a fixed degree-one geometric reference generates every vector
satisfying the internal B2 equations. Written, unverified proof terms. -/


namespace FiniteChains.Comb
variable {P Q I : Type u} [PartialOrder P] [PartialOrder Q]

theorem normalizedWeakChain1To_paths_boundary_support
    (f : P → Q) hf (S : Q → Prop)
    (p : I → List (OrdEdge P × Bool))
    (hp : ∀ i a, a ∈ p i → S (f a.1.1.1) ∧ S (f a.1.1.2))
    (c : I →₀ ℤ) :
    ∀ e ∈ (normalizedWeakChain1To f hf (Finsupp.linearCombination ℤ
      (fun i => pathChain (p i)) c)).support, S e.1.1 ∧ S e.1.2 := by
  intro e he
  by_contra hnot
  have hz (i : I) : normalizedWeakChain1To f hf (pathChain (p i)) e = 0 := by grind [normalizedWeakChain1To_path_apply_zero]
  have hzero : normalizedWeakChain1To f hf
      (Finsupp.linearCombination ℤ (fun i => pathChain (p i)) c) e = 0 := by
    clear he
    induction c using Finsupp.induction_linear with
    | single i n => simp_all
    | _ => simp_all
  grind

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily Nerve
variable (q : ℕ) [NeZero q]

/-- Every edge of the original marking has both last vertices on the
identified polygon boundary, including the flags that normalize to zero. -/
theorem gSig_lastEndpoints_boundary (i : Fin q × Bool)
    a (ha : a ∈ gSig q (i.1.val, i.2)) :
    InPolygonBoundary (gc q) (chainMax a.1.1.1) ∧
      InPolygonBoundary (gc q) (chainMax a.1.1.2) := by
  rw [gSig_first_edge] at ha
  simp [markingTail, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [markingFirstEdge, markingBaseFlag, markingBedBaseFlag, markingBedMidFlag,
      markingMidFlag, markingBaseCell, markingMidCell, markingBedCell, InPolygonBoundary]

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedAttachingMarkingPath_surface_boundary
    g i
    a
    (ha : a ∈ namedAttachingMarkingPath q ρ u hrho g i) :
    InPolygonBoundary (gc q)
        (namedSurfaceProjection ρ q u (namedSurfaceForward q ρ u a.1.1.1)) ∧
      InPolygonBoundary (gc q)
        (namedSurfaceProjection ρ q u (namedSurfaceForward q ρ u a.1.1.2)) := by
  have hm : ((namedAttachingProjection q ρ u).onE a.1, a.2) ∈ gSig q (i.1.val, i.2) := by
    rw [← (namedAttachingMarkingPath_spec q ρ u hrho g i).2]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact gSig_lastEndpoints_boundary q i _ hm

theorem namedSurfaceMarkingChains_boundary_support
    (b : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    ∀ e ∈ (normalizedWeakChain1To (namedSurfaceForward q ρ u)
        (namedSurfaceForward_monotone q ρ u) (namedAttachingMarkingChains q ρ u hrho b)).support,
      InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.1) ∧
        InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u e.1.2) := by
  exact normalizedWeakChain1To_paths_boundary_support
    (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
    (fun p : NamedSurfaceCover ρ q u =>
      InPolygonBoundary (gc q) (namedSurfaceProjection ρ q u p))
    (fun x : PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool) =>
      namedAttachingMarkingPath q ρ u hrho x.1 x.2)
    (fun x a ha => namedAttachingMarkingPath_surface_boundary q ρ u hrho x.1 x.2 a ha) b

/-- The relative condition follows from the actual marking boundary; it is
not an additional geometric assumption on the arbitrary B2 input chain. -/
theorem namedAttachingNerveSurfaceChain_polygonRelative
    c (hc : c ∈ Inc _)
    (hd : lengthProjection 3 c = c)
    (b : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ)
    (hb : Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho b) :
    PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u)
      (namedAttachingNerveSurfaceChain ρ q u c) := by
  intro e he
  rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hd b hb] at he
  erw [← normalizedWeakChain1To_normalize] at he
  exact namedSurfaceMarkingChains_boundary_support q ρ u hrho b e he

include hrho in
theorem finiteSpineActualB2
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    ∃ a,
      ∀ m, β m = a * singleFiniteSpineReference ρ q u m := by
  let γ := singleFiniteSpineReference ρ q u
  have hγ := singleFiniteSpineReference_internal ρ q u hrho
  let d := transportedUniversalPolygonAttachingChain ρ q u
  have hd := transportedUniversalPolygonAttachingChain_mem_inc ρ q u
  have hddegree := transportedUniversalPolygonAttachingChain_degree ρ q u
  obtain ⟨yD, hyD, hD⟩ := singleFiniteSpineReference_corrected_geometry ρ q u hrho
  let v := transportedUniversalPolygonPole ρ q u
  have hreference := transportedUniversalPolygonAttachingChain_normalized ρ q u
  obtain ⟨c, hc, hcdegree, hcb, yC, hyC, _, hC⟩ :=
    qUniversal_old_cellular_relative_chain_from_attaching
      (namedAtt ρ q u (gBase q)) (namedBasePos_isConnected ρ q u) (gBase q)
      (quotientCorrectedRelativeChain q ρ u hrho β)
      (quotientCorrectedRelativeChain_face_support q ρ u hrho β)
      (namedAttachingNerveBoundary q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))))
      (namedAttachingNerveBoundary_mem_inc q ρ u hrho _)
      (by rw [quotientCorrectedRelativeChain_boundary q ρ u hrho β hβ, namedAttachingNerveBoundary_image])
  change quotientCorrectedRelativeNerveChain q ρ u hrho β = cmap Subtype.val c + Nerve.bdry yC at hC
  have hdb : Nerve.bdry d = namedAttachingNerveBoundary q ρ u hrho
      ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i))) := by
    apply cmap_val_injective _ ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
    have h := congrArg Nerve.bdry hD
    rw [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho γ hγ,
      map_add, Nerve.bdry_bdry, add_zero, ← cmap_bdry, namedAttachingNerveBoundary_image] at h
    exact h.symm
  have hrelative := namedAttachingNerveSurfaceChain_polygonRelative q ρ u hrho c hc hcdegree _ hcb
  let w := namedPolygonCoefficientAt ρ q u v (namedAttachingNerveSurfaceChain ρ q u c)
  have hpolygon := namedPolygon_reconstruct_at_pole ρ q u v _ hrelative
  have hmark : quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
          (quotientSurfaceMarkingChains q ρ u hrho
            ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => γ (Sum.inr i)))) w.coeff := by
    have hb := congrArg (Comb.bdry2 (strictOrderCx (NamedSurfaceCover ρ q u))) hpolygon
    rw [namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho c hc hcdegree _ hcb,
      namedPolygonMultipleAt_boundary, ← hreference,
      namedAttachingNerveSurfaceChain_marked_boundary ρ q u hrho d hd hddegree _ hdb] at hb
    change normalizedChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
        (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho _)) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
          (normalizedChain1To (namedSurfaceForward q ρ u) (namedSurfaceForward_monotone q ρ u)
            (normalizeOrdChain1 (namedAttachingMarkingChains q ρ u hrho _)))) w.coeff at hb
    simp only [← normalizedWeakChain1To_normalize, namedSurfaceMarkingChains_factor] at hb
    rw [← allNamedSurfaceMarkingChains_multiply] at hb
    have hci := allNamedSurfaceMarkingChains_injective q ρ u hrho hb
    rw [quotientSurfaceMarkingChains_factor, quotientSurfaceMarkingChains_factor, hci, allQuotientSurfaceMarkingChains_multiply]
  let dw := namedAttachingNerveMultiple ρ q u d w
  have hdw := namedAttachingNerveMultiple_mem_inc ρ q u d hd w
  have hdwdegree := namedAttachingNerveMultiple_degree ρ q u d 3 hddegree w
  have hD' : namedQuotientNerveMultiple ρ q u (quotientCorrectedRelativeNerveChain q ρ u hrho γ) w =
      cmap Subtype.val dw + Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w) := by
    rw [hD, namedQuotientNerveMultiple_add, namedQuotientNerveMultiple_attaching, namedQuotientNerveMultiple_bdry]
  have hb : Nerve.bdry c = Nerve.bdry dw := by
    apply cmap_val_injective _ ⟨(namedAttachingReference q ρ u hrho 1).1, (namedAttachingReference q ρ u hrho 1).2⟩
    have h : Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho β) =
        namedQuotientNerveMultiple ρ q u (Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho γ)) w := by
      rw [quotientCorrectedRelativeNerveChain_boundary q ρ u hrho β hβ,
        quotientCorrectedRelativeNerveChain_boundary q ρ u hrho γ hγ, namedQuotientNerveMultiple_universal1, hmark]
    rwa [namedQuotientNerveMultiple_bdry, hC, hD', map_add, map_add,
      Nerve.bdry_bdry, Nerve.bdry_bdry, add_zero, add_zero, ← cmap_bdry, ← cmap_bdry] at h
  obtain ⟨b, hbi, _, hbcd⟩ := attachingSurface_nerve_cycle_reflection_homogeneous
    (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)
    (c - dw) (AddSubgroup.sub_mem _ hc hdw) (by rw [map_sub]; exact congrArg₂ (· - ·) hcdegree hdwdegree)
    (by rw [map_sub]; exact sub_eq_zero.mpr hb)
    (by rw [map_sub, map_sub, map_sub]; exact sub_eq_zero.mpr (hpolygon.trans (namedAttachingNerveSurfaceChain_multiple ρ q u d hd hddegree v hreference w).symm))
  let inc : namedAttachingCover q ρ u → UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u) := Subtype.val
  have hrel : ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      Nerve.bdry y = universalNerveChain2 (quotientCorrectedRelativeChain q ρ u hrho β -
        Finsupp.linearCombination ℤ (fun g =>
          (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
            (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff) := by
    refine ⟨cmap inc b + yC - namedQuotientNerveMultiple ρ q u yD w,
      AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ (cmap_mem_incOn_of_maps (f := inc) (fun _ _ h => h) (fun p => p.2.1) hbi) hyC)
        (namedQuotientNerveMultiple_old ρ q u yD hyD w), ?_⟩
    rw [map_sub, map_sub, ← namedQuotientNerveMultiple_universal2]
    change Nerve.bdry (cmap inc b + yC) - Nerve.bdry (namedQuotientNerveMultiple ρ q u yD w) =
      quotientCorrectedRelativeNerveChain q ρ u hrho β -
      namedQuotientNerveMultiple ρ q u (quotientCorrectedRelativeNerveChain q ρ u hrho γ) w
    rw [map_add, ← cmap_bdry]
    erw [hbcd]
    rw [map_sub, hC, hD']; abel
  let F := finiteSpineToQuotient ρ q u hrho
  let cβ : (singleReceivedSpineCover q ρ u).F →₀ ℤ := receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β
  let cγ : (singleReceivedSpineCover q ρ u).F →₀ ℤ := receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit γ
  let cc := Finsupp.mapDomain (fun x => (F x.1, x.2)) cβ
  let dd := Finsupp.mapDomain (fun x => (F x.1, x.2)) cγ
  let mm := Finsupp.mapDomain (fun x => (F x.1, x.2)) ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i))
  let nn := Finsupp.mapDomain (fun x => (F x.1, x.2)) ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => γ (Sum.inr i))
  have hm : allQuotientSurfaceMarkingChains q ρ u mm = Finsupp.linearCombination ℤ (fun g => chain1
      ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
      (allQuotientSurfaceMarkingChains q ρ u nn)) w.coeff := by simpa only [quotientSurfaceMarkingChains_factor] using hmark
  have hmn : mm = ReceivedTree.multiplyCellChain nn w :=
    allQuotientSurfaceMarkingChains_injective q ρ u (by rwa [← allQuotientSurfaceMarkingChains_multiply] at hm)
  have hhc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) cc =
      ReceivedTree.markedChainMap (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho) (fun i => (treeMarkedSpineLoop q i).1) mm := by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cβ) = _
    rw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u β hβ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _
  have hhd : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) dd =
      ReceivedTree.markedChainMap (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho) (fun i => (treeMarkedSpineLoop q i).1) nn := by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cγ) = _
    rw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u γ hγ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _
  have hcycle : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) (cc - ReceivedTree.multiplyCellChain dd w) = 0 := by
    rw [map_sub, hhc, ReceivedTree.bdry2_multiplyCellChain, hhd, hmn, ReceivedTree.markedChainMap_multiply, sub_self]
  have hcorr : quotientCorrectedRelativeChain q ρ u hrho β - Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff =
      chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) (cc - ReceivedTree.multiplyCellChain dd w) := by
    rw [map_sub, allQuotientReceivedSpineToQuotient_chain2_multiply,
      allQuotientReceivedSpineToQuotient_chain2_changeGroup, allQuotientReceivedSpineToQuotient_chain2_changeGroup]
    simp only [quotientCorrectedRelativeChain, quotientMarkingCorrections_factor]
    have hmc : allQuotientMarkingCorrections q ρ u mm = Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u nn)) w.coeff := by rw [hmn, allQuotientMarkingCorrections_multiply]
    have hsub (x y : _) : Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g (x - y)) w.coeff =
        Finsupp.linearCombination ℤ (fun g =>
          (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g x) w.coeff -
        Finsupp.linearCombination ℤ (fun g =>
          (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g y) w.coeff := by
      induction w using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [MonoidAlgebra.coeff_add, map_add, map_add, map_add, ha, hb]; abel
      | single g n => simp [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_sub, smul_sub]
    rw [hsub, ← hmc]; abel
  have hcd := sub_eq_zero.mp (allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary q ρ u hrho _ hcycle (hcorr ▸ hrel))
  refine finiteSpineCoefficientMap_reflect_multiple ρ q u hrho β γ w fun
    | Sum.inl j => by
        have h := congrArg (ReceivedTree.cellCoefficient j) (show Finsupp.mapDomain (fun x => (F x.1, x.2))
          ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm fun j => β (Sum.inl j)) =
          ReceivedTree.multiplyCellChain (Finsupp.mapDomain (fun x => (F x.1, x.2))
            ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm fun j => γ (Sum.inl j))) w by convert hcd using 1 <;> rfl)
        simpa [ReceivedTree.cellCoefficient_map_group, ReceivedTree.cellCoefficient_multiply,
          ReceivedTree.cellCoefficient_coordinates_symm, finiteSpineCoefficientMap] using h
    | Sum.inr i => by
        have h := congrArg (ReceivedTree.cellCoefficient i) hmn
        simpa [mm, nn, F, ReceivedTree.cellCoefficient_map_group, ReceivedTree.cellCoefficient_multiply,
          ReceivedTree.cellCoefficient_coordinates_symm, finiteSpineCoefficientMap] using h
end FiniteChains.Davis.Genus

/-! The actual genus-block operation as a supported structural map.

B1, B2, and injectivity are discharged by the constructed genus blocks.
The retained cells are fixed literally. The resulting preservation theorems
are the rule-3 input to the fixed-core replacement induction.
No Lean verification has been run on this source yet.
-/


namespace FiniteChains.BlockFamily


variable {α Jr S : Type u} {Z M : S → Type u}
  [DecidableEq α] [DecidableEq S] [∀ s, DecidableEq (Z s)]
  (ρ : Jr ⊕ S → FreeGroup α) (b : ∀ s, M s → FreeGroup (α ⊕ Z s))
  (hfill : FilledF ρ b)
  (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b)))

/-- The finite-support structural map of an arbitrary simultaneous block
replacement, with exactly the original coefficient map and surface fillings. -/
def substMorFS (hc : IsFillingFS ρ b hfill c) : PresMorFS ρ (substPresF ρ b) where
  hom := substHomF ρ b hfill
  cells := fsCellsF ρ b hfill c
  cells_add := by
    intro y z
    ext k : 1
    exact congrFun (cellsF_add ρ b hfill (fun s => c s) y z) k
  cells_smul := by
    intro a y
    ext k : 1
    exact congrFun (cellsF_smul ρ b hfill (fun s => c s) a y) k
  cells_cycle := by
    intro y hy
    change coverSecondBoundary _ _ (fsCellsF ρ b hfill c y) = 0
    rw [fsCellsF_boundary ρ b hfill c hc y, hy]
    simp
  cells_aug := by
    intro y hy k
    change augPres (substPresF ρ b) (cellsF ρ b hfill (fun s => c s) y k) = 0
    exact augPres_cellsF_eq_zero hy k

/-- The structural map preserves the retained two-cells exactly, including
their actual coefficients in the new group ring. -/
theorem substMorFS_retained hc
    j a :
    (substMorFS ρ b hfill c hc).cells (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j) (coeffF ρ b hfill a) := by
  ext k : 1
  cases k with
  | inl k =>
      change coeffF ρ b hfill (Finsupp.single (Sum.inl j) a (Sum.inl k)) = _
      by_cases h : k = j
      · subst k; simp
      · simp [h]
  | inr p =>
      change coeffF ρ b hfill (Finsupp.single (Sum.inl j) a (Sum.inr p.1)) *
        c p.1 p.2 = _
      simp

end FiniteChains.BlockFamily

namespace FiniteChains.Davis.Genus

open BlockFamily

variable {α Jr S : Type} (σ : Jr ⊕ S → FreeGroup α)
  (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hσ : ∀ s, σ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- Rule 3 with all its geometric inputs supplied, including for an
infinite family over an infinite fixed core. -/
def finiteSpineFamilyStructuralMap :
    PresMorFS σ (substPresF σ (familyFiniteSpineWordBlock q u)) :=
  substMorFS σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ)
    (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ)


/-- Actual equation (3.3) for the simultaneous genus replacement. -/
theorem finiteSpineFamilyStructuralMap_generates :
    FSGenerates (finiteSpineFamilyStructuralMap σ q u hσ) := fun y hy =>
  fsGenerates_familySubst σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ) (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ)
    (finiteSpineFamilyB2_of_individual σ q u hσ fun s β hβ => by
      have h := finiteSpineActualB2 (q s) (oneRel σ s) (u s) (hσ s) β hβ; tauto)
    (familyFiniteSpineWordBlock_injective σ q u hσ) y hy

/-- On a retained core two-cell the structural map is literally the
labelled inclusion with its induced change of group-ring coefficients. -/
theorem finiteSpineFamilyStructuralMap_core_cell
    j a :
    (finiteSpineFamilyStructuralMap σ q u hσ).cells
        (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j)
        (MonoidAlgebra.mapDomainRingHom ℤ
          (finiteSpineFamilyStructuralMap σ q u hσ).hom a) :=
  substMorFS_retained σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ)
    (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ) j a


end FiniteChains.Davis.Genus

section
/-! A simultaneous labelled relative normal form.

The core relators are retained. Each extra generator is replaced by its own
pair commutator, and each extra relator is corrected using a finite product
of core relators. Correction and surface choices belong to the ambient
relator label, so restricting a stage never repeats a choice.

-/

open scoped commutatorElement


namespace FiniteChains

variable {A J B K : Type v} [dA : DecidableEq A] [dB : DecidableEq B]
  {ρ : J → FreeGroup A} {τ : K → FreeGroup B}

/-- Changing the equality decision procedures preserves the actual group and cell maps. -/
def PresMorFS.redecide (f : PresMorFS ρ τ) (dA' : DecidableEq A) (dB' : DecidableEq B) :
    @PresMorFS A J B K dA' dB' ρ τ where
  hom := @PresMorFS.hom A J B K dA dB ρ τ f
  cells := @PresMorFS.cells A J B K dA dB ρ τ f
  cells_add := @PresMorFS.cells_add A J B K dA dB ρ τ f
  cells_smul := @PresMorFS.cells_smul A J B K dA dB ρ τ f
  cells_cycle := by
    have hA : dA' = dA := Subsingleton.elim _ _
    have hB : dB' = dB := Subsingleton.elim _ _
    subst dA'
    subst dB'
    exact f.cells_cycle
  cells_aug := @PresMorFS.cells_aug A J B K dA dB ρ τ f

theorem FSGenerates.redecide {f} (hf : FSGenerates f)
    dA' dB' :
    @FSGenerates A J B K dA' dB' ρ τ
      (@PresMorFS.redecide A J B K dA dB ρ τ f dA' dB') := by
  have hA : dA' = dA := Subsingleton.elim _ _
  have hB : dB' = dB := Subsingleton.elim _ _
  subst dA'
  subst dB'
  exact hf

end FiniteChains

namespace FiniteChains.RelativeNormalForm

open Davis Davis.Genus BlockFamily

variable {A C Z S : Type}

/-- All positive stages use these shared ambient pairs. -/
abbrev PairGen (A Z : Type) := A ⊕ (Z × Bool)

def forgetExtra : FreeGroup (A ⊕ Z) →* FreeGroup A :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

def pairSubstitution : FreeGroup (A ⊕ Z) →* FreeGroup (PairGen A Z) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (Sum.inl a))
    (fun z => ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
      FreeGroup.of (Sum.inr (α := A) (z, true))⁆))

@[simp] theorem forgetExtra_core (a : A) :
    forgetExtra (FreeGroup.of (Sum.inl (β := Z) a)) = FreeGroup.of a := by
  simp [forgetExtra]


@[simp] theorem pairSubstitution_core (a : A) :
    pairSubstitution (FreeGroup.of (Sum.inl (β := Z) a)) =
      FreeGroup.of (Sum.inl a) := by
  simp [pairSubstitution]

@[simp] theorem pairSubstitution_extra (z : Z) :
    pairSubstitution (FreeGroup.of (Sum.inr (α := A) z)) =
      ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
        FreeGroup.of (Sum.inr (α := A) (z, true))⁆ := by
  simp [pairSubstitution]

@[simp] theorem forgetExtra_map_core (w : FreeGroup A) :
    forgetExtra (FreeGroup.map (Sum.inl (β := Z)) w) = w := by
  have h : (forgetExtra (A := A) (Z := Z)).comp (FreeGroup.map Sum.inl) =
      MonoidHom.id (FreeGroup A) := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact congrArg (fun f => f w) h

@[simp] theorem pairSubstitution_map_core (w : FreeGroup A) :
    pairSubstitution (FreeGroup.map (Sum.inl (β := Z)) w) =
      FreeGroup.map (Sum.inl (β := Z × Bool)) w := by
  have h : (pairSubstitution (A := A) (Z := Z)).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := Z × Bool)) := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact congrArg (fun f => f w) h

/-- Rule 1 leaves the core exponent sums unchanged and annihilates every
extra exponent sum. -/
theorem pairSubstitution_exp_core (w : FreeGroup (A ⊕ Z)) (a : A) :
    expSum (Sum.inl a) (pairSubstitution w) = expSum a (forgetExtra w) := by
  have h : (expSum (Sum.inl (β := Z × Bool) a)).comp pairSubstitution =
      (expSum a).comp forgetExtra := by
    apply FreeGroup.ext_hom
    intro x
    cases x with
    | inl x => simp [expSum]
    | inr z => rfl
  exact congrArg (fun f => f w) h

theorem pairSubstitution_exp_pair (w : FreeGroup (A ⊕ Z)) (z : Z × Bool) :
    expSum (Sum.inr z) (pairSubstitution w) = 1 := by
  have h : (expSum (Sum.inr (α := A) z)).comp pairSubstitution =
      (1 : FreeGroup (A ⊕ Z) →* Multiplicative ℤ) := by
    apply FreeGroup.ext_hom
    intro x
    cases x with
    | inl x => simp [expSum]
    | inr x => simp [MonoidHom.comp_apply, pairSubstitution_extra, MonoidHom.one_apply, map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr, Commute.all]
  exact congrArg (fun f => f w) h

variable (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))

/-- The correction is a finite core chain, chosen once for its ambient word. -/
def correctionCoefficients (w : FreeGroup (A ⊕ Z)) : C →₀ ℤ :=
  Classical.choose (exists_correction core (forgetExtra w) hcore)

theorem correctionCoefficients_spec (w : FreeGroup (A ⊕ Z)) :
    expVec (forgetExtra w * correctionWord core (correctionCoefficients core hcore w)) = 0 :=
  Classical.choose_spec (exists_correction core (forgetExtra w) hcore)

/-- Rule 2 is a product with actual retained core relators. -/
def correctedWord (w : FreeGroup (A ⊕ Z)) : FreeGroup (A ⊕ Z) :=
  w * FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

/-- The result of simultaneous rules 1 and 2, before genus replacement. -/
def normalizedWord (w : FreeGroup (A ⊕ Z)) : FreeGroup (PairGen A Z) :=
  pairSubstitution (correctedWord core hcore w)

theorem normalizedWord_eq (w : FreeGroup (A ⊕ Z)) :
    normalizedWord core hcore w = pairSubstitution w *
      FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w)) := by simp [normalizedWord, correctedWord, map_mul]

theorem normalizedWord_exp_zero (w : FreeGroup (A ⊕ Z)) (i : PairGen A Z) :
    Multiplicative.toAdd (expSum i (normalizedWord core hcore w)) = 0 := by
  cases i with
  | inl a =>
      rw [normalizedWord, pairSubstitution_exp_core]
      have h := congrArg (fun v => v a) (correctionCoefficients_spec core hcore w)
      simpa [expVec_apply, correctedWord, map_mul, forgetExtra_map_core,
        Finsupp.zero_apply] using h
  | inr z =>
      rw [normalizedWord, pairSubstitution_exp_pair]
      rfl

/-- Surface data is constructed from the normalized word; it is not a
hypothesis on the relative presentation. -/
structure SurfaceChoice (w : FreeGroup (PairGen A Z)) where
  genus : ℕ
  genus_ge_two : 2 ≤ genus
  loops : Fin genus × Bool → FreeGroup (PairGen A Z)
  word : w = commWord loops (finitePairs genus)

theorem surfaceChoice_exists (w : FreeGroup (A ⊕ Z)) :
    Nonempty (SurfaceChoice (normalizedWord core hcore w)) := by
  obtain ⟨q, a, b, hq, hword⟩ := exists_commutator_factorization
    (normalizedWord core hcore w) (normalizedWord_exp_zero core hcore w)
  refine ⟨⟨q, hq, (fun x => if x.2 then b x.1 else a x.1), ?_⟩⟩
  rw [hword]
  simp [commWord, finitePairs, List.map_map, List.ofFn_eq_map,
    commutatorElement_def]
  rfl

def surfaceChoice (w : FreeGroup (A ⊕ Z)) : SurfaceChoice (normalizedWord core hcore w) :=
  Classical.choice (surfaceChoice_exists core hcore w)

variable (extra : S → FreeGroup (A ⊕ Z))

def normalizedGenus (s : S) : ℕ := (surfaceChoice core hcore (extra s)).genus

instance normalizedGenus_neZero (s : S) : NeZero (normalizedGenus core hcore extra s) :=
  ⟨by have h := (surfaceChoice core hcore (extra s)).genus_ge_two
      change (surfaceChoice core hcore (extra s)).genus ≠ 0
      omega⟩

def normalizedLoops (s : S) :
    Fin (normalizedGenus core hcore extra s) × Bool → FreeGroup (PairGen A Z) :=
  (surfaceChoice core hcore (extra s)).loops

def beforeCorrection : C ⊕ S → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => pairSubstitution (extra s))

def normalizedPresentation : C ⊕ S → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => normalizedWord core hcore (extra s))

theorem normalizedPresentation_surface s :
    normalizedPresentation core hcore extra (Sum.inr s) =
      commWord (normalizedLoops core hcore extra s)
        (finitePairs (normalizedGenus core hcore extra s)) :=
  (surfaceChoice core hcore (extra s)).word

/-- Every correction belongs to the normal subgroup of retained core
relators, for arbitrary cardinalities of the core and the extra family. -/
theorem coreCorrection_mem (N : Subgroup (FreeGroup (PairGen A Z)))
    (hN : ∀ c, FreeGroup.map (Sum.inl (β := Z × Bool)) (core c) ∈ N)
    (v : C →₀ ℤ) :
    FreeGroup.map (Sum.inl (β := Z × Bool)) (correctionWord core v) ∈ N := by
  rw [correctionWord, map_list_prod, List.map_map]
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  aesop

/-- Simultaneous rule 2 does not change the presented group. No ordering
or enumeration of the entire (possibly infinite) extra family is used. -/
theorem relSub_normalizedPresentation :
    relSub (normalizedPresentation core hcore extra) =
      relSub (beforeCorrection core extra) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · change normalizedWord core hcore (extra s) ∈ _
      rw [normalizedWord_eq]
      exact Subgroup.mul_mem _
        (Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)
        (coreCorrection_mem core (relSub (beforeCorrection core extra)) (fun c =>
          Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩) _)
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · have hw : normalizedWord core hcore (extra s) ∈
          relSub (normalizedPresentation core hcore extra) :=
          Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩
      have hc := coreCorrection_mem core
        (relSub (normalizedPresentation core hcore extra))
        (fun c => Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)
        (correctionCoefficients core hcore (extra s))
      rw [normalizedWord_eq] at hw
      exact (Subgroup.mul_mem_cancel_right _ hc).mp hw

/-- The final actual genus replacement of the normalized relative presentation. -/
def blockPresentation :
    C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s)) →
      FreeGroup (PairGen A Z ⊕ (Σ s, SpinePresentationGen
        (normalizedGenus core hcore extra s))) :=
  substPresF (normalizedPresentation core hcore extra)
    (familyFiniteSpineWordBlock (normalizedGenus core hcore extra)
      (normalizedLoops core hcore extra))

/-- The input word equality for the actual B1/B2 construction has been
derived from acyclicity of the core, not assumed of the extra relators. -/
def blockStructuralMap : PresMorFS (normalizedPresentation core hcore extra)
    (blockPresentation core hcore extra) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (normalizedPresentation core hcore extra)
    (normalizedGenus core hcore extra) (normalizedLoops core hcore extra)
    (normalizedPresentation_surface core hcore extra)) dSrc dTgt

end FiniteChains.RelativeNormalForm
end

/-! The terminal fixed-core conclusions for arbitrary presentations and block
families.  No generator, relator, core or family is assumed finite.  The actual
genus blocks themselves are finite.  All chains have finite support.
Pending Lean verification. -/


namespace FiniteChains.Davis.Genus

open BlockFamily

variable {A K M S : Type} [DecidableEq A] [DecidableEq K] [DecidableEq S]
  (core : M → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-- Every stable cap is a distinct unit row in the exponent-sum matrix. -/
theorem terminalSpineCore_expMatrix_cap c k :
    expMatrix (terminalSpineCore (K := K) core) c (Sum.inr k) = c (Sum.inr k) := by
  induction c using Finsupp.induction_linear with
  | single j n =>
      cases j with
      | inl m =>
          have hz : expEntry (terminalSpineCore (K := K) core)
              (Sum.inr k) (Sum.inl m) = 0 := by
            rw [← augPres_foxMatrixPres]
            erw [CoreSignedCollapse.matrix_core, map_zero]
          simp only [expMatrix, Finsupp.linearCombination_single,
            Finsupp.smul_apply, smul_eq_mul, expVec_apply]
          change n * expEntry (terminalSpineCore (K := K) core) (Sum.inr k) (Sum.inl m) = _
          simp [hz]
      | inr l =>
          simp [expMatrix, terminalSpineCore, corePres, expVec_apply, expSum_of,
            Finsupp.single_apply, eq_comm, mul_ite]

  | _ => simp_all
/-- Adding arbitrarily many stable generator-cap pairs preserves the genuine
supported exponent-sum injection of the original core. -/
theorem terminalSpineCore_expMatrix_injective
    (hcore : Function.Injective (expMatrix core)) :
    Function.Injective (expMatrix (terminalSpineCore (K := K) core)) := by
  intro c d h
  have hz : expMatrix (terminalSpineCore (K := K) core) (c - d) = 0 := by simp_all
  have hcap (k : K) : (c - d) (Sum.inr k) = 0 := by
    rw [← terminalSpineCore_expMatrix_cap core (c - d) k, hz]
    rfl
  exact sub_eq_zero.mp (corePres_expMatrix_kernel_reflect core
    (fun k => FreeGroup.of (Sum.inr k)) hcore (c - d) hz hcap)


theorem terminalSpine_fsIsCockcroft (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (terminalSpinePres core q u) :=
  CoreSignedCollapse.fsIsCockcroft (terminalSpineCore (K := K) core) (terminalSpineExtra q u)
    (terminalSpineWedge q) (terminalSpineReverse q) (terminalSpine_collapse_word q u)
    (terminalSpineCore_expMatrix_injective core hcore) ((fsIsCockcroft_sigmaWedgeRel (fun s => cappedSpinePresentation (q s))
                                                          (fun s => cappedSpinePresentation_isCockcroft (q s))))


theorem actualTerminalSpineFS_isCockcroft
    (ρ : M ⊕ S → FreeGroup (A ⊕ K))
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
      (terminalSpineCaps (A := A) (K := K) q)) := by
  rw [← terminalSpineQ_eq_actual core q u ρ hretained]
  exact (fun hcore => RelatorReindex.fsIsCockcroft_of (terminalSpineQ core q u) (terminalSpinePres core q u)
          terminalCapReindex (terminalSpineQ_reindex core q u)
          (terminalSpine_fsIsCockcroft core q u hcore)) hcore

variable (ρ : M ⊕ S → FreeGroup (A ⊕ K))
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual structural map with the equality instances of the terminal presentation. -/
def terminalStructuralMapFS :
    PresMorFS ρ (substPresF ρ (familyFiniteSpineWordBlock q u)) := by
  let dSrc : DecidableEq (A ⊕ K) := inferInstance
  let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
  letI : DecidableEq (A ⊕ K) := Classical.decEq _
  letI : DecidableEq S := Classical.decEq _
  let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap ρ q u hrho) dSrc dTgt

theorem terminalStructuralMapFS_generates : FSGenerates (terminalStructuralMapFS q u ρ hrho) := by
  let dSrc : DecidableEq (A ⊕ K) := inferInstance
  let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
  letI : DecidableEq (A ⊕ K) := Classical.decEq _
  letI : DecidableEq S := Classical.decEq _
  let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @FSGenerates.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _ _
    (finiteSpineFamilyStructuralMap_generates ρ q u hrho) dSrc dTgt

/-- The actual terminal inclusion, with supported chain modules. -/
def actualTerminalSpineMorFS :
    PresMorFS (substPresF ρ (familyFiniteSpineWordBlock q u))
      (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q)) :=
  addRelsMorFS (substPresF ρ (familyFiniteSpineWordBlock q u))
    (terminalSpineCaps (A := A) (K := K) q)

theorem actualTerminalSpineFS_composite_trivial
    (hcoreTriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1) :
    ∀ g, ((actualTerminalSpineMorFS q u ρ).comp
      (terminalStructuralMapFS q u ρ hrho)).hom g = 1 := by
  apply hom_eq_one_of_gens
  rintro (a | k)
  · grind
  · change (QuotientGroup.mk (FreeGroup.map Sum.inl (FreeGroup.of (Sum.inr k))) :
      PresGroup (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q))) = 1
    rw [FreeGroup.map.of]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨Sum.inr k, rfl⟩

include hrho in
theorem actualTerminalSpineFS_cells_zero (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1)
    v
    (hv : FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v) :
    (actualTerminalSpineMorFS q u ρ).cells v = 0 := by
  apply fsCells_eq_zero_of_generates_comp (terminalStructuralMapFS q u ρ hrho)
    (actualTerminalSpineMorFS q u ρ)
    (terminalStructuralMapFS_generates q u ρ hrho) ?_ hv
  intro y hy
  exact fsCells_eq_zero_of_isCockcroft_of_hom_trivial
    ((actualTerminalSpineMorFS q u ρ).comp (terminalStructuralMapFS q u ρ hrho))
    hP (actualTerminalSpineFS_composite_trivial q u ρ hrho hcoreTriv) y hy

include hrho in
/-- The arbitrary-core terminal step of Lemma 3.10.  The only core H2
assumption is injectivity of expMatrix on actual finitely supported chains.
Both the terminal Cockcroft and zero-pi2 conclusions are proved. -/
theorem actualTerminalSpineFS_conclusions
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q)) ∧
    (∀ v, FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v →
      (actualTerminalSpineMorFS q u ρ).cells v = 0) :=
  ⟨actualTerminalSpineFS_isCockcroft core q u ρ hretained hcore,
    fun v hv => actualTerminalSpineFS_cells_zero q u ρ hrho hP hcoreTriv v hv⟩

end FiniteChains.Davis.Genus

/-! Restrictions of the single ambient normalization. No correction or
commutator factorization is re-chosen when a stage is restricted.
The actual genus relators respect the resulting labelled inclusions.

-/


namespace FiniteChains.RelativeNormalForm

open Davis Davis.Genus BlockFamily

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def restrictedPresentation (p : S → Prop) : C ⊕ {s // p s} → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => normalizedWord core hcore (extra s.val))

def restrictedGenus (p : S → Prop) (s : {s // p s}) : ℕ :=
  normalizedGenus core hcore extra s.val

instance restrictedGenus_neZero (p : S → Prop) (s : {s // p s}) :
    NeZero (restrictedGenus core hcore extra p s) :=
  normalizedGenus_neZero core hcore extra s.val

def restrictedLoops (p : S → Prop) (s : {s // p s}) :
    Fin (restrictedGenus core hcore extra p s) × Bool → FreeGroup (PairGen A Z) :=
  normalizedLoops core hcore extra s.val

theorem restrictedPresentation_surface (p : S → Prop) s :
    restrictedPresentation core hcore extra p (Sum.inr s) =
      commWord (restrictedLoops core hcore extra p s)
        (finitePairs (restrictedGenus core hcore extra p s)) :=
  normalizedPresentation_surface core hcore extra s.val

def restrictedBlockPresentation (p : S → Prop) :
    C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s)) →
      FreeGroup (PairGen A Z ⊕
        (Σ s : {s // p s}, SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
  substPresF (restrictedPresentation core hcore extra p)
    (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
      (restrictedLoops core hcore extra p))

def restrictedStructuralMap (p : S → Prop) :
    PresMorFS (restrictedPresentation core hcore extra p)
      (restrictedBlockPresentation core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (restrictedPresentation core hcore extra p)
    (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p)
    (restrictedPresentation_surface core hcore extra p)) dSrc dTgt

theorem restrictedStructuralMap_generates (p : S → Prop) :
    FSGenerates (restrictedStructuralMap core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @FSGenerates.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _ _
    (finiteSpineFamilyStructuralMap_generates (restrictedPresentation core hcore extra p)
    (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p)
    (restrictedPresentation_surface core hcore extra p)) dSrc dTgt

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

def labelIncl (s : {s // p s}) : {s // t s} := ⟨s.val, hpt s.val s.property⟩

theorem labelIncl_injective : Function.Injective (labelIncl hpt) := by
  intro s s' h
  exact Subtype.ext (congrArg (fun x => x.val) h)

def oldCellIncl : C ⊕ {s // p s} → C ⊕ {s // t s} := Sum.map id (labelIncl hpt)

theorem oldCellIncl_injective : Function.Injective (oldCellIncl (C := C) hpt) :=
  Function.Injective.sumMap Function.injective_id (labelIncl_injective hpt)

def blockGenIncl :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen (restrictedGenus core hcore extra p s))) →
    (PairGen A Z ⊕ (Σ s : {s // t s}, SpinePresentationGen (restrictedGenus core hcore extra t s))) :=
  Sum.map id (fun z => ⟨labelIncl hpt z.1, z.2⟩)

def blockCellIncl :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) →
    (C ⊕ (Σ s : {s // t s}, NamedSpineRel (restrictedGenus core hcore extra t s))) :=
  Sum.map id (fun m => ⟨labelIncl hpt m.1, m.2⟩)

theorem sigma_labelIncl_injective {F : S → Type}
    : Function.Injective (fun z : Σ s : {s // p s}, F s.val =>
        (⟨labelIncl hpt z.1, z.2⟩ : Σ s : {s // t s}, F s.val)) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  have hs : s = s' := labelIncl_injective hpt (congrArg Sigma.fst h)
  subst s'
  grind

theorem blockGenIncl_injective :
    Function.Injective (blockGenIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => SpinePresentationGen
      (normalizedGenus core hcore extra s)) hpt)

theorem blockCellIncl_injective :
    Function.Injective (blockCellIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => NamedSpineRel
      (normalizedGenus core hcore extra s)) hpt)

/-- Literal compatibility of the corrected relators, with the core fixed. -/
theorem restrictedPresentation_incl c :
    restrictedPresentation core hcore extra t (oldCellIncl hpt c) =
      restrictedPresentation core hcore extra p c := by
  cases c <;> rfl

theorem blockGenIncl_genEmb s :
    (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
      (FreeGroup.map (genEmb (α := PairGen A Z)
        (Zt := fun r => SpinePresentationGen (restrictedGenus core hcore extra p r)) s)) =
    FreeGroup.map (genEmb (α := PairGen A Z)
      (Zt := fun r => SpinePresentationGen (restrictedGenus core hcore extra t r))
      (labelIncl hpt s)) := by aesop

/-- Actual genus relators, not an abstract presentation assignment, respect
the same ambient-label inclusion. -/
theorem restrictedBlockPresentation_incl
    m :
    restrictedBlockPresentation core hcore extra t (blockCellIncl core hcore extra hpt m) =
      FreeGroup.map (blockGenIncl core hcore extra hpt)
        (restrictedBlockPresentation core hcore extra p m) := by
  cases m with
  | inl c =>
      have h : (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
          (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        intro x
        simp [blockGenIncl]
      exact (congrArg (fun f => f (FreeGroup.map Sum.inl (core c))) h).symm
  | inr m =>
      exact (congrArg (fun f => f
        (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
          (restrictedLoops core hcore extra p) m.1 m.2))
        (blockGenIncl_genEmb core hcore extra hpt m.1)).symm

end FiniteChains.RelativeNormalForm

/-! Actual finite-support simultaneous rule 2. The correction chains are
chosen in the core-only presentation, before any extra relators are imposed.
Consequently all later stage maps use the same core chain choices.

-/


namespace FiniteChains.RelativeNormalForm
open Davis.Genus BlockFamily

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))

def pairCorePresentation : C → FreeGroup (PairGen A Z) :=
  fun c => FreeGroup.map Sum.inl (core c)

def pairCorrection (w : FreeGroup (A ⊕ Z)) : FreeGroup (PairGen A Z) :=
  FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

theorem pairCorrection_mem w :
    pairCorrection core hcore w ∈ relSub (pairCorePresentation (Z := Z) core) :=
  coreCorrection_mem core (relSub (pairCorePresentation (Z := Z) core))
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩) _

theorem pairCorrection_filling_exists w :
    ∃ v : C →₀ MonoidAlgebra ℤ (PresGroup (pairCorePresentation (Z := Z) core)),
      coverSecondBoundary (relSub (pairCorePresentation (Z := Z) core))
        (pairCorePresentation core) v =
      coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
        (pairCorrection core hcore w) := by
  apply (coverFoxGradient_mem_range_iff (relSub (pairCorePresentation (Z := Z) core))
    (pairCorePresentation (Z := Z) core)
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩)
    (pairCorrection_mem core hcore w)).mpr
  exact (le_sup_left : relSub (pairCorePresentation (Z := Z) core) ≤
    relSub (pairCorePresentation (Z := Z) core) ⊔
      ⁅relSub (pairCorePresentation (Z := Z) core),
        relSub (pairCorePresentation (Z := Z) core)⁆) (pairCorrection_mem core hcore w)

def pairCorrectionFilling (w : FreeGroup (A ⊕ Z)) :
    C →₀ MonoidAlgebra ℤ (PresGroup (pairCorePresentation (Z := Z) core)) :=
  Classical.choose (pairCorrection_filling_exists core hcore w)

theorem pairCorrectionFilling_boundary w :
    coverSecondBoundary (relSub (pairCorePresentation (Z := Z) core))
      (pairCorePresentation core) (pairCorrectionFilling core hcore w) =
    coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
      (pairCorrection core hcore w) :=
  Classical.choose_spec (pairCorrection_filling_exists core hcore w)

variable (extra : S → FreeGroup (A ⊕ Z))

def slideGroupHom : PresGroup (beforeCorrection core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rw [Subgroup.comap_id, relSub_normalizedPresentation core hcore extra])

def slideGroupInverse : PresGroup (normalizedPresentation core hcore extra) →*
    PresGroup (beforeCorrection core extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rw [Subgroup.comap_id, relSub_normalizedPresentation core hcore extra])


def pairCoreToNormalized : PresGroup (pairCorePresentation (Z := Z) core) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)

theorem ringMap_quotient_word {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] (f : (FreeGroup (PairGen A Z) ⧸ G) →*
      (FreeGroup (PairGen A Z) ⧸ H))
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    (x : FreeGroupRing (PairGen A Z)) :
    MonoidAlgebra.mapDomainRingHom ℤ f (proj G x) = proj H x := by
  induction x using MonoidAlgebra.induction_linear with
  | single w a => simp_all

  | _ => grind
theorem gradient_groupMap {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] (f : (FreeGroup (PairGen A Z) ⧸ G) →*
      (FreeGroup (PairGen A Z) ⧸ H))
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    (w : FreeGroup (PairGen A Z)) :
    (coverFoxGradient G w).mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _) =
      coverFoxGradient H w := by
  ext i : 1
  exact ringMap_quotient_word f hf (fox i w)

def slideCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore extra)

def slideCoreCoefficients :=
  MonoidAlgebra.mapDomainRingHom ℤ (pairCoreToNormalized core hcore extra)

/-- Actual correction columns in the target ring, obtained from fixed
core-only chains. There is no dependence of the choice on the stage group. -/
def slideColumns (s : S) :
    C →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra)) :=
  (pairCorrectionFilling core hcore (extra s)).mapRange
    (slideCoreCoefficients core hcore extra) (map_zero _)

def slideOldBoundary :
    ((C ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) →ₗ[
      MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))]
      (PairGen A Z →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) :=
  fsRingMapBoundary (slideCoefficients core hcore extra)
    (fun j => coverFoxGradient (relSub (beforeCorrection core extra))
      (beforeCorrection core extra j))

theorem slideOldBoundary_single k
    a :
    slideOldBoundary core hcore extra (Finsupp.single k a) =
      a • coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (beforeCorrection core extra k) := by
  rw [slideOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_single]
  congr 1
  exact gradient_groupMap (slideGroupHom core hcore extra) (fun _ => rfl) _

theorem slideColumns_boundary s :
    slideOldBoundary core hcore extra (fsOldOneIncl (slideColumns core hcore extra s)) =
      coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (pairCorrection core hcore (extra s)) := by
  have hm : (slideOldBoundary core hcore extra).comp fsOldOneIncl =
      fsRingMapBoundary (slideCoreCoefficients core hcore extra)
        (fun c => coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
          (pairCorePresentation core c)) := by
    apply Finsupp.lhom_ext
    intro c a
    simp [LinearMap.comp_apply, fsOldOneIncl_single, slideOldBoundary_single,
      fsRingMapBoundary, Finsupp.linearCombination_single]
    congr 1
    exact (gradient_groupMap (pairCoreToNormalized core hcore extra) (fun _ => rfl) _).symm
  change ((slideOldBoundary core hcore extra).comp fsOldOneIncl)
    ((pairCorrectionFilling core hcore (extra s)).mapRange
      (slideCoreCoefficients core hcore extra) (map_zero _)) = _
  rw [hm, fsRingMapBoundary_mapRange]
  erw [pairCorrectionFilling_boundary]
  exact gradient_groupMap (pairCoreToNormalized core hcore extra) (fun _ => rfl) _

/-- The actual normalized Fox boundary is the old boundary after the
explicit triangular correction. -/
theorem normalizationSlide_boundary
    x :
    coverSecondBoundary (relSub (normalizedPresentation core hcore extra))
      (normalizedPresentation core hcore extra) x =
    slideOldBoundary core hcore extra (coreSlideReverse (slideColumns core hcore extra) x) := by
  apply coreSlide_boundary (slideColumns core hcore extra)
    (slideOldBoundary core hcore extra) _ ?_ ?_ x
  · intro c
    rw [coverSecondBoundary_single, slideOldBoundary_single]
    rfl
  · intro s
    rw [coverSecondBoundary_single, one_smul, slideOldBoundary_single, one_smul,
      slideColumns_boundary]
    change coverFoxGradient _ (normalizedWord core hcore (extra s)) = _
    rw [normalizedWord_eq]
    exact coverFoxGradient_mul _ (by
      rw [relSub_normalizedPresentation]
      exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩) _

def normalizationSlideMap : PresMorFS (beforeCorrection core extra)
    (normalizedPresentation core hcore extra) where
  hom := slideGroupHom core hcore extra
  cells := fun x => coreSlideForward (slideColumns core hcore extra)
    (x.mapRange (slideCoefficients core hcore extra) (map_zero _))
  cells_add := by
    intro x y
    rw [Finsupp.mapRange_add, map_add]
    exact map_add _
  cells_smul := by
    intro a x
    have h : (a • x).mapRange (slideCoefficients core hcore extra) (map_zero _) =
        (slideCoefficients core hcore extra a) •
          x.mapRange (slideCoefficients core hcore extra) (map_zero _) := by
      ext k : 1
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
      exact map_mul _ _ _
    rw [h, map_smul]
    rfl
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    rw [normalizationSlide_boundary, coreSlideReverse_forward]
    change fsRingMapBoundary (slideCoefficients core hcore extra) _
      (x.mapRange _ _) = 0
    rw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx k
    apply coreSlideForward_aug_zero
    intro j
    exact (augQ_mapDomain (slideGroupHom core hcore extra) (x j)).trans (hx j)

/-- Genuine rule-2 generation for arbitrary cores and relator families.
All correction columns and all boundary equations are constructed above. -/
theorem normalizationSlideMap_generates :
    FSGenerates (normalizationSlideMap core hcore extra) := by
  intro x hx
  let y := coreSlideReverse (slideColumns core hcore extra) x
  have hy :=
    (normalizationSlide_boundary core hcore extra x).symm.trans hx
  have hspan := fs_cycle_mem_span_groupMap_cycles (slideGroupHom core hcore extra)
    ((by
       apply Function.LeftInverse.injective (g := slideGroupInverse core hcore extra)
       intro g
       induction g using QuotientGroup.induction_on with
       | H w => rfl))
    (fun j => coverFoxGradient (relSub (beforeCorrection core extra))
      (beforeCorrection core extra j)) y hy
  have he : coreSlideForward (slideColumns core hcore extra) y = x :=
    coreSlideForward_reverse _ _
  rw [← he]
  clear hx hy he
  generalize y = z at hspan ⊢
  clear y x
  induction hspan using Submodule.span_induction with
  | mem z hz => aesop
  | zero => simp
  | add z w _ _ hz hw => aesop
  | smul a z _ hz => aesop

end FiniteChains.RelativeNormalForm

section
/-! Simultaneous rule 1 is injective for arbitrary presentations. Independent
HNN receivers share the old group through a wide amalgam; no finite ordering
of the set of extra generators is needed. Awaiting final Lean verification.
-/

open scoped commutatorElement


namespace FiniteChains.RelativeNormalForm

section Receiver
variable {G : Type} [Group G]

abbrev PairReceiver (z : G) :=
  HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
    (Subgroup.zpowers (freeGen (G := G)))
    (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
    (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))

def pairReceiverBase (z : G) : G →* PairReceiver z :=
  (HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →* PairReceiver z).comp
    Monoid.Coprod.inl

def pairReceiverA (z : G) : PairReceiver z := HNNExtension.t
def pairReceiverB (z : G) : PairReceiver z := HNNExtension.of freeGen

theorem pairReceiver_commutator (z : G) :
    ⁅pairReceiverA z, pairReceiverB z⁆ = pairReceiverBase z z := by
  have hgen :
      (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
        ⟨freeGen (G := G), Subgroup.mem_zpowers _⟩ =
      ⟨Monoid.Coprod.inl z * freeGen, Subgroup.mem_zpowers _⟩ := by
    have hsymm : (zpowersEquivInt (not_isOfFinOrder_freeGen (G := G))).symm
        ⟨freeGen, Subgroup.mem_zpowers _⟩ = Multiplicative.ofAdd (1 : ℤ) := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext (by simp [zpowersEquivInt])
    change (zpowersEquivInt (not_isOfFinOrder_mul_freeGen z))
      ((zpowersEquivInt not_isOfFinOrder_freeGen).symm _) = _
    rw [hsymm]
    exact Subtype.ext (by simp [zpowersEquivInt])
  have hconj := HNNExtension.equiv_eq_conj
    (φ := zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
    ⟨freeGen (G := G), Subgroup.mem_zpowers _⟩
  rw [hgen] at hconj
  rw [map_mul] at hconj
  change pairReceiverBase z z * pairReceiverB z =
    pairReceiverA z * pairReceiverB z * (pairReceiverA z)⁻¹ at hconj
  rw [commutatorElement_def, ← hconj]
  group

theorem pairReceiverBase_injective (z : G) : Function.Injective (pairReceiverBase z) :=
  rule_one_embedding z

end Receiver

variable {A Z J : Type} (ρ : J → FreeGroup (A ⊕ Z))

def pairRel : J → FreeGroup (PairGen A Z) := fun j => pairSubstitution (ρ j)

def pairSubGroupHom : PresGroup ρ →* PresGroup (pairRel ρ) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨j, rfl⟩))

def familyPairBase (z : Z) : PresGroup ρ →*
    PairReceiver (QuotientGroup.mk (FreeGroup.of (Sum.inr z)) : PresGroup ρ) :=
  pairReceiverBase _

abbrev PairAmalgam := Monoid.PushoutI (familyPairBase ρ)

def pairReceiverLift : FreeGroup (PairGen A Z) →* PairAmalgam ρ :=
  FreeGroup.lift (Sum.elim
    (fun a => Monoid.PushoutI.base (familyPairBase ρ)
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a))))
    (fun p => Monoid.PushoutI.of p.1
      (if p.2 then pairReceiverB
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)) : PresGroup ρ)
       else pairReceiverA
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)) : PresGroup ρ))))

/-- The prescribed commutator of each pair is the corresponding original
generator in the common amalgamated base group. -/
theorem pairReceiverLift_comp :
    (pairReceiverLift ρ).comp (pairSubstitution (A := A) (Z := Z)) =
      (Monoid.PushoutI.base (familyPairBase ρ)).comp (QuotientGroup.mk' (relSub ρ)) := by
  apply FreeGroup.ext_hom
  intro x
  cases x with
  | inl a => simp [pairReceiverLift]
  | inr z =>
      simp
      change ⁅Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverA (QuotientGroup.mk (FreeGroup.of (Sum.inr z)) : PresGroup ρ)),
        Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverB (QuotientGroup.mk (FreeGroup.of (Sum.inr z)) : PresGroup ρ))⁆ = _
      rw [← map_commutatorElement, pairReceiver_commutator]
      exact Monoid.PushoutI.of_apply_eq_base (familyPairBase ρ) z _

def pairComparison : PresGroup (pairRel ρ) →* PairAmalgam ρ :=
  QuotientGroup.lift _ (pairReceiverLift ρ) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change pairReceiverLift ρ (pairSubstitution (ρ j)) = 1
    have h := congrArg (fun f : FreeGroup (A ⊕ Z) →* PairAmalgam ρ => f (ρ j))
      (pairReceiverLift_comp ρ)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
    rw [h]
    have hj : (QuotientGroup.mk (ρ j) : PresGroup ρ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
    rw [QuotientGroup.mk'_apply, hj, map_one])

theorem pairComparison_comp : (pairComparison ρ).comp (pairSubGroupHom ρ) =
    Monoid.PushoutI.base (familyPairBase ρ) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      exact congrArg (fun f => f w)
        (pairReceiverLift_comp ρ)

/-- Actual simultaneous generator substitution is injective, including for
an infinite or empty family of extra generators. -/
theorem pairSubGroupHom_injective : Function.Injective (pairSubGroupHom ρ) := by
  intro g h he
  apply Monoid.PushoutI.base_injective (φ := familyPairBase ρ)
    (fun z => pairReceiverBase_injective _)
  have hc := congrArg (pairComparison ρ) he
  change ((pairComparison ρ).comp (pairSubGroupHom ρ)) g =
    ((pairComparison ρ).comp (pairSubGroupHom ρ)) h at hc
  simpa [pairComparison_comp] using hc

end FiniteChains.RelativeNormalForm
end

/-! Actual simultaneous rule-1 generation. Distinct pairs have disjoint
Fox coordinates. The first coordinate of the pair at z is multiplied by
1−a_z b_z a_z⁻¹, whose right regularity follows from the b_z exponent map.
All cell and coefficient chains are finitely supported. Unverified source.
-/



namespace FiniteChains

theorem fox_subst_weighted_coordinate {I K : Type} [DecidableEq I] [DecidableEq K]
    (φ : FreeGroup I →* FreeGroup K)
    a b d
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then d else 0)
    w :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) * d := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp_all
  | inv_of i ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, groupRingMap_grp, map_inv]
      noncomm_ring
  | mul v w hv hw =>
      rw [map_mul, fox_mul, fox_mul, map_add, map_mul, groupRingMap_grp, hv, hw]
      noncomm_ring

namespace RelativeNormalForm
open BlockFamily

variable {A Z J : Type}

def pairOldCoordinate : PairGen A Z → A ⊕ Z :=
  Sum.elim Sum.inl (fun p => Sum.inr p.1)

def pairFoxWeight (i : PairGen A Z) : FreeGroupRing (PairGen A Z) :=
  fox i (pairSubstitution (FreeGroup.of (pairOldCoordinate i)))

theorem pairSubstitution_generator_fox (i : PairGen A Z) (j : A ⊕ Z) :
    fox i (pairSubstitution (FreeGroup.of j)) =
      if pairOldCoordinate i = j then pairFoxWeight i else 0 := by
  by_cases h : pairOldCoordinate i = j
  · aesop
  · rw [if_neg h]
    cases i with
    | inl a =>
        cases j with
        | inl b =>
            have hab : a ≠ b := by simpa [pairOldCoordinate] using h
            simp [fox_of, hab]
        | inr z =>
            simp [commutatorElement_def, fox_mul, fox_inv, fox_of]
    | inr p =>
        cases j with
        | inl a => simp [fox_of]
        | inr z =>
            have hpz : p.1 ≠ z := by simpa [pairOldCoordinate] using h
            obtain ⟨p, b⟩ := p
            simp [commutatorElement_def, fox_mul, fox_inv, fox_of, hpz]

theorem pairSubstitution_fox (i : PairGen A Z) (w : FreeGroup (A ⊕ Z)) :
    fox i (pairSubstitution w) =
      MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution (fox (pairOldCoordinate i) w) *
        pairFoxWeight i :=
  fox_subst_weighted_coordinate (pairSubstitution (A := A) (Z := Z))
    (pairOldCoordinate i) i (pairFoxWeight i) (pairSubstitution_generator_fox i) w

@[simp] theorem pairFoxWeight_core (a : A) : pairFoxWeight (Sum.inl (β := Z × Bool) a) = 1 := by
  simp [pairFoxWeight, pairOldCoordinate, fox_of]

def pairConjugate (z : Z) : FreeGroup (PairGen A Z) :=
  FreeGroup.of (Sum.inr (z, false)) * FreeGroup.of (Sum.inr (z, true)) *
    (FreeGroup.of (Sum.inr (z, false)))⁻¹

theorem pairFoxWeight_left (z : Z) :
    pairFoxWeight (Sum.inr (α := A) (z, false)) = 1 - grp (pairConjugate z) := by
  simp [pairFoxWeight, pairOldCoordinate, commutatorElement_def, fox_mul,
    fox_inv, fox_of, pairConjugate, grp_mul]
  noncomm_ring

variable (ρ : J → FreeGroup (A ⊕ Z))

def pairCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (pairSubGroupHom ρ)

theorem pairCoefficients_proj x :
    pairCoefficients ρ (proj (relSub ρ) x) =
      proj (relSub (pairRel ρ)) (MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (pairSubGroupHom ρ)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub (pairRel ρ)))
          (Finsupp.mapDomain pairSubstitution (Finsupp.single w a))
      simp [Finsupp.mapDomain_single]
      rfl

  | _ => grind
def pairOldBoundary := fsRingMapBoundary (pairCoefficients ρ)
  (fun j => coverFoxGradient (relSub ρ) (ρ j))

theorem pair_boundary_coordinate
    (x : J →₀ MonoidAlgebra ℤ (PresGroup (pairRel ρ))) (i : PairGen A Z) :
    coverSecondBoundary (relSub (pairRel ρ)) (pairRel ρ) x i =
      pairOldBoundary ρ x (pairOldCoordinate i) *
        proj (relSub (pairRel ρ)) (pairFoxWeight i) := by
  rw [fsCoverSecondBoundary_apply]
  have hcol (j : J) : foxMatrixPres (pairRel ρ) i j =
      pairCoefficients ρ (foxMatrixPres ρ (pairOldCoordinate i) j) *
        proj (relSub (pairRel ρ)) (pairFoxWeight i) := by
    change proj _ (fox i (pairSubstitution (ρ j))) = _
    rw [pairSubstitution_fox, map_mul, ← pairCoefficients_proj]
    rfl
  simp_rw [hcol, ← mul_assoc]
  rw [Finsupp.sum, ← Finset.sum_mul]
  congr 1
  simp [pairOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  rfl

def pairExponent (z : Z) : PresGroup (pairRel ρ) →* Multiplicative ℤ :=
  QuotientGroup.lift _ (expSum (Sum.inr (α := A) (z, true))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact pairSubstitution_exp_pair (ρ j) (z, true))

theorem pairConjugate_infinite_order z :
    ¬ IsOfFinOrder (QuotientGroup.mk (pairConjugate (A := A) z) : PresGroup (pairRel ρ)) := by
  apply not_isOfFinOrder_of_map (pairExponent ρ z)
  have he : pairExponent ρ z (QuotientGroup.mk (pairConjugate z)) =
      Multiplicative.ofAdd (1 : ℤ) := by
    change expSum (Sum.inr (z, true)) (pairConjugate z) = _
    simp [pairConjugate, expSum]
  rw [he]
  exact not_isOfFinOrder_ofAdd_one

/-- Every new cycle is an actual old Fox cycle over the enlarged coefficient
ring. This is the content of rule 1, before the injective base-change step. -/
theorem pair_cycle_reflection
    (x : J →₀ MonoidAlgebra ℤ (PresGroup (pairRel ρ)))
    (hx : FSIsFoxCycle (pairRel ρ) x) : pairOldBoundary ρ x = 0 := by
  ext i : 1
  cases i with
  | inl a =>
      have h := congrArg (fun c => c (Sum.inl a)) hx
      simpa [pair_boundary_coordinate, pairOldCoordinate, Sum.elim_inl, Sum.elim_inr, pairFoxWeight_core,
        map_one, mul_one, Finsupp.zero_apply] using h
  | inr z =>
      apply mul_one_sub_single_eq_zero (pairConjugate_infinite_order ρ z)
      have h := congrArg (fun c => c (Sum.inr (z, false))) hx
      simpa [pair_boundary_coordinate, pairOldCoordinate, Sum.elim_inl, Sum.elim_inr, pairFoxWeight_left,
        map_sub, map_one, proj_grp, qgrp, Finsupp.zero_apply] using h

def pairStructuralMap : PresMorFS ρ (pairRel ρ) where
  hom := pairSubGroupHom ρ
  cells := fun x => x.mapRange (pairCoefficients ρ) (map_zero _)
  cells_add := by
    intro x y
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    exact map_add _ _ _
  cells_smul := by
    intro a x
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    exact map_mul _ _ _
  cells_cycle := by
    intro x hx
    ext i : 1
    rw [pair_boundary_coordinate]
    change fsRingMapBoundary (pairCoefficients ρ) _ (x.mapRange _ _) _ * _ = 0
    rw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx j
    exact (augQ_mapDomain (pairSubGroupHom ρ) (x j)).trans (hx j)

/-- Equation (3.3) for simultaneous rule 1 with every input discharged. -/
theorem pairStructuralMap_generates : FSGenerates (pairStructuralMap ρ) := by
  intro x hx
  exact fs_cycle_mem_span_groupMap_cycles (pairSubGroupHom ρ)
    (pairSubGroupHom_injective ρ)
    (fun j => coverFoxGradient (relSub ρ) (ρ j)) x (pair_cycle_reflection ρ x hx)

end RelativeNormalForm
end FiniteChains

/-! All three actual structural rules over a fixed core, in finite-support
coordinates. No rule-1 injection, slide filling, commutator factorization,
or block-generation assumption remains. Unverified source.
-/


namespace FiniteChains.RelativeNormalForm

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def rawPresentation : C ⊕ S → FreeGroup (A ⊕ Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c)) extra

theorem pairRel_rawPresentation : pairRel (rawPresentation core extra) =
    beforeCorrection core extra := by
  funext j
  cases j with
  | inl c => exact pairSubstitution_map_core (core c)
  | inr s => rfl

def relativeRuleOneMap : PresMorFS (rawPresentation core extra) (beforeCorrection core extra) :=
  (pairStructuralMap (rawPresentation core extra)).castTarget (pairRel_rawPresentation core extra)

def pairGroupHomTo {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ) : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨j, (congrFun h j).symm⟩)

theorem pairCast_hom {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) h :
    ((pairStructuralMap ρ).castTarget h).hom = pairGroupHomTo ρ τ h := by
  cases h
  rfl

theorem pairCast_cells {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ)
    (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    ((pairStructuralMap ρ).castTarget h).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ ((pairStructuralMap ρ).castTarget h).hom)
        (map_zero _) := by
  cases h
  rfl

@[simp] theorem relativeRuleOneMap_hom_mk w :
    (relativeRuleOneMap core extra).hom (QuotientGroup.mk w) =
      QuotientGroup.mk (pairSubstitution w) := by
  rw [relativeRuleOneMap, pairCast_hom]
  rfl

theorem relativeRuleOneMap_cells
    (x : (C ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup (rawPresentation core extra))) :
    (relativeRuleOneMap core extra).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core extra).hom)
        (map_zero _) := pairCast_cells _ _ _ x

theorem relativeRuleOneMap_generates : FSGenerates (relativeRuleOneMap core extra) :=
  (pairStructuralMap_generates (rawPresentation core extra)).castTarget
    (pairRel_rawPresentation core extra)

/-- Rules 1 and 2 supply the normalized source used by the terminal theorem. -/
def relativeNormalizationMap : PresMorFS (rawPresentation core extra)
    (normalizedPresentation core hcore extra) :=
  (normalizationSlideMap core hcore extra).comp (relativeRuleOneMap core extra)


theorem normalizedPresentation_cockcroft (hP : FSIsCockcroft (rawPresentation core extra)) :
    FSIsCockcroft (normalizedPresentation core hcore extra) :=
  fsIsCockcroft_of_generates (relativeNormalizationMap core hcore extra)
    ((fun core hcore extra => (normalizationSlideMap_generates core hcore extra).comp
          (relativeRuleOneMap_generates core extra)) core hcore extra) hP

end FiniteChains.RelativeNormalForm

/-! Padding a presentation by any set of free generators preserves the
generation equation, including for infinite cell sets. This lets all
positive stages share one ambient alphabet and supplies a fresh terminal
cap when the original extra alphabet was empty. Unverified source.
-/


namespace FiniteChains
open BlockFamily

namespace FreePadding
variable {A B J : Type} (ρ : J → FreeGroup A) (f : A → B) (hf : Function.Injective f)

def rel : J → FreeGroup B := fun j => FreeGroup.map f (ρ j)

def groupHom : PresGroup ρ →* PresGroup (rel ρ f) :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_normalClosure ⟨j, rfl⟩)

def wordRetraction : FreeGroup B →* FreeGroup A :=
  FreeGroup.lift (fun b => if h : ∃ a, f a = b then FreeGroup.of h.choose else 1)

include hf in
theorem wordRetraction_map w :
    wordRetraction f (FreeGroup.map f w) = w := by
  have hmap : (wordRetraction f).comp (FreeGroup.map f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    have he : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp [MonoidHom.comp_apply, FreeGroup.map.of, wordRetraction, FreeGroup.lift_apply_of, MonoidHom.id_apply]
    exact congrArg FreeGroup.of (hf he.choose_spec)
  exact congrArg (fun h => h w) hmap

def groupRetraction : PresGroup (rel ρ f) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (wordRetraction f)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change QuotientGroup.mk (wordRetraction f (FreeGroup.map f (ρ j))) = 1
    rw [wordRetraction_map f hf]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩))

include hf in
theorem groupHom_injective : Function.Injective (groupHom ρ f) := by
  apply Function.LeftInverse.injective (g := groupRetraction ρ f hf)
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk (wordRetraction f (FreeGroup.map f w)) = QuotientGroup.mk w
      rw [wordRetraction_map f hf]

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ f)

theorem coefficients_proj x :
    coefficients ρ f (proj (relSub ρ) x) =
      proj (relSub (rel ρ f)) (freeRingMap f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (groupHom ρ f)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub (rel ρ f)))
          (Finsupp.mapDomain (FreeGroup.map f) (Finsupp.single w a))
      simp [Finsupp.mapDomain_single]
      rfl

  | _ => simp_all
variable [DecidableEq A] [DecidableEq B]

include hf in
theorem matrix_retained a j :
    foxMatrixPres (rel ρ f) (f a) j = coefficients ρ f (foxMatrixPres ρ a j) := by
  change proj _ (fox (f a) (FreeGroup.map f (ρ j))) = _
  rw [fox_map f hf, ← coefficients_proj]
  rfl

theorem matrix_fresh b (hb : b ∉ Set.range f) j :
    foxMatrixPres (rel ρ f) b j = 0 := by
  change proj _ (fox b (FreeGroup.map f (ρ j))) = 0
  rw [fox_map_of_not_mem_range f (fun a h => hb ⟨a, h.symm⟩), map_zero]

def oldBoundary := fsRingMapBoundary (coefficients ρ f)
  (fun j => coverFoxGradient (relSub ρ) (ρ j))

include hf in
theorem boundary_retained
    x a :
    coverSecondBoundary (relSub (rel ρ f)) (rel ρ f) x (f a) = oldBoundary ρ f x a := by
  rw [fsCoverSecondBoundary_apply]
  simp [oldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  apply Finsupp.sum_congr
  intro j hj
  rw [matrix_retained ρ f hf]
  rfl

def structuralMap : PresMorFS ρ (rel ρ f) where
  hom := groupHom ρ f
  cells := fun x => x.mapRange (coefficients ρ f) (map_zero _)
  cells_add := by
    intro x y
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    exact map_add _ _ _
  cells_smul := by
    intro a x
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    exact map_mul _ _ _
  cells_cycle := by
    intro x hx
    ext b : 1
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      rw [boundary_retained ρ f hf]
      change fsRingMapBoundary (coefficients ρ f) _ (x.mapRange _ _) a = 0
      rw [fsRingMapBoundary_mapRange]
      erw [hx]
      rfl
    · rw [fsCoverSecondBoundary_apply]
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [matrix_fresh ρ f b hb, mul_zero]
  cells_aug := by
    intro x hx j
    exact (augQ_mapDomain (groupHom ρ f) (x j)).trans (hx j)

theorem structuralMap_generates : FSGenerates (structuralMap ρ f hf) := by
  intro x hx
  have hz : oldBoundary ρ f x = 0 := by
    ext a : 1
    rw [← boundary_retained ρ f hf, hx]
    rfl
  exact fs_cycle_mem_span_groupMap_cycles (groupHom ρ f) (groupHom_injective ρ f hf)
    (fun j => coverFoxGradient (relSub ρ) (ρ j)) x hz

end FreePadding
end FiniteChains

/-! A concrete initial ambient presentation for every acyclic core.
The added alphabet contains a free padding generator, including when the
core alphabet is empty. All core generators and relators retain their
literal `Sum.inl` labels. No ordering or finiteness of the core is assumed
by the final construction. -/


namespace FiniteChains.InitialFS
open RelativeNormalForm

variable {A M : Type}

def chosenOrder (A : Type) : LinearOrder A :=
  IsWellOrder.linearOrder (@WellOrderingRel A)

abbrev ExtraGen (A : Type) := (A × Bool) ⊕ PUnit

def ExtraCell (A : Type) : Type :=
  letI : LinearOrder A := chosenOrder A
  A ⊕ CrossY A

/-- A canonical genuinely new generator, independent of whether `A` is empty. -/
def fresh (A : Type) : ExtraGen A := Sum.inr PUnit.unit


def generatorEmbedding : GenY A → A ⊕ ExtraGen A
  | Sum.inl a => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inl b)

theorem generatorEmbedding_injective :
    Function.Injective (generatorEmbedding (A := A)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [generatorEmbedding]

def baseRel (core : M → FreeGroup A) : M ⊕ ExtraCell A → FreeGroup (GenY A) :=
  letI : LinearOrder A := chosenOrder A
  relY core


def extra (core : M → FreeGroup A) : ExtraCell A → FreeGroup (A ⊕ ExtraGen A) :=
  fun c => FreeGroup.map generatorEmbedding (baseRel core (Sum.inr c))

theorem generatorEmbedding_map_core w :
    FreeGroup.map generatorEmbedding (FreeGroup.map Sum.inl w) =
      FreeGroup.map (Sum.inl (β := ExtraGen A)) w := by
  have h : (FreeGroup.map generatorEmbedding).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := ExtraGen A)) := by
    apply FreeGroup.ext_hom
    intro a
    simp [generatorEmbedding]
  exact congrArg (fun f => f w) h

theorem rawPresentation_eq_padding (core : M → FreeGroup A) :
    rawPresentation core (extra core) = FreePadding.rel (baseRel core) generatorEmbedding := by
  funext c
  cases c with
  | inl m => exact (generatorEmbedding_map_core (core m)).symm
  | inr c => rfl

theorem baseRel_isCockcroft (core : M → FreeGroup A)
    (hcore : Function.Bijective (expMatrix core)) : FSIsCockcroft (baseRel core) := by
  letI : LinearOrder A := chosenOrder A
  letI : DecidableEq A := Classical.decEq A
  exact fsIsCockcroft_relY_of_expMatrix_bijective core hcore

theorem baseRel_core_trivial (core : M → FreeGroup A)
    (hcore : Function.Surjective (expMatrix core)) a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (baseRel core)) = 1 := by
  letI : LinearOrder A := chosenOrder A
  letI : DecidableEq A := Classical.decEq A
  exact xEl_eq_one (r := core) (expSurjective_of_expMatrix_surjective core hcore) a

/-- The explicit initial pair is Cockcroft for arbitrary supported core
chains. The extra free generator preserves Cockcroftness by the actual
free-padding structural map and its proved generation theorem. -/
theorem isCockcroft (core : M → FreeGroup A)
    (hcore : Function.Bijective (expMatrix core)) :
    FSIsCockcroft (rawPresentation core (extra core)) := by grind [rawPresentation_eq_padding, fsIsCockcroft_of_generates, FreePadding.structuralMap, generatorEmbedding_injective, FreePadding.structuralMap_generates, baseRel_isCockcroft]

/-- The original core maps trivially into the actual padded initial group. -/
theorem core_trivial (core : M → FreeGroup A)
    (hcore : Function.Surjective (expMatrix core)) a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (extra core))) = 1 := by
  rw [rawPresentation_eq_padding]
  have h := congrArg (FreePadding.groupHom (baseRel core) generatorEmbedding)
    (baseRel_core_trivial core hcore a)
  tauto

end FiniteChains.InitialFS

/-! Literal labelled presentation inclusions as actual supported structural
maps. The boundary proof includes both generator and cell index changes.
Awaiting final Lean verification.
-/


namespace FiniteChains.PresInclusionFS
open BlockFamily

variable {A B J K : Type} (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

def groupHom : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.map _ _ (FreeGroup.map g) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply Subgroup.mem_comap.mpr
    rw [← hrel j]
    exact Subgroup.subset_normalClosure ⟨f j, rfl⟩)

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ τ g f hrel)

theorem coefficients_proj x :
    coefficients ρ τ g f hrel (proj (relSub ρ) x) =
      proj (relSub τ) (freeRingMap g x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (groupHom ρ τ g f hrel)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub τ))
          (Finsupp.mapDomain (FreeGroup.map g) (Finsupp.single w a))
      simp [Finsupp.mapDomain_single]
      rfl

  | _ => simp_all
variable [DecidableEq A] [DecidableEq B]

include hg in
theorem gradient j :
    coverFoxGradient (relSub τ) (τ (f j)) =
      Finsupp.mapDomain g ((coverFoxGradient (relSub ρ) (ρ j)).mapRange
        (coefficients ρ τ g f hrel) (map_zero _)) := by
  ext b : 1
  rw [hrel j]
  by_cases hb : b ∈ Set.range g
  · obtain ⟨a, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply_of_injective hg]
    change proj _ (fox (g a) (FreeGroup.map g (ρ j))) =
      coefficients ρ τ g f hrel (proj _ (fox a (ρ j)))
    rw [fox_map g hg, coefficients_proj]
  · rw [Finsupp.mapDomain_notin_range _ b hb]
    change proj _ (fox b (FreeGroup.map g (ρ j))) = 0
    rw [fox_map_of_not_mem_range g (fun a h => hb ⟨a, h.symm⟩), map_zero]

def cells (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    K →₀ MonoidAlgebra ℤ (PresGroup τ) :=
  Finsupp.mapDomain f (x.mapRange (coefficients ρ τ g f hrel) (map_zero _))

@[simp] theorem cells_single j a :
    cells ρ τ g f hrel (Finsupp.single j a) =
      Finsupp.single (f j) (coefficients ρ τ g f hrel a) := by
  simp [cells]

include hg in
theorem boundary (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    coverSecondBoundary (relSub τ) τ (cells ρ τ g f hrel x) =
      Finsupp.mapDomain g ((coverSecondBoundary (relSub ρ) ρ x).mapRange
        (coefficients ρ τ g f hrel) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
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
        exact map_mul _ _ _
      rw [hmap, Finsupp.mapDomain_smul]

  | _ => simp_all [cells, Finsupp.mapRange_add', Finsupp.mapDomain_add]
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
      exact map_mul _ _ _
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
      change augPres τ (Finsupp.mapDomain f _ (f j)) = 0
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact (augQ_mapDomain (groupHom ρ τ g f hrel) (x j)).trans (hx j)
    · change augPres τ (Finsupp.mapDomain f _ k) = 0
      rw [Finsupp.mapDomain_notin_range _ k hk, map_zero]

end FiniteChains.PresInclusionFS

/-! Composition and relabelling for literal supported presentation maps.
These identities are on the actual group-ring coefficients, not only on
homology classes. Awaiting the final Lean verification phase. -/


namespace FiniteChains.PresInclusionFS

section Square
variable {A B D E J K L M : Type}
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (σ : L → FreeGroup D) (υ : M → FreeGroup E)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hρτ : ∀ j, τ (f j) = FreeGroup.map g (ρ j))
  (a : A → D) (c : J → L) (ha : Function.Injective a) (hc : Function.Injective c)
  (hρσ : ∀ j, σ (c j) = FreeGroup.map a (ρ j))
  (b : B → E) (d : K → M) (hb : Function.Injective b) (hd : Function.Injective d)
  (hτυ : ∀ k, υ (d k) = FreeGroup.map b (τ k))
  (k : D → E) (l : L → M) (hk : Function.Injective k) (hl : Function.Injective l)
  (hσυ : ∀ z, υ (l z) = FreeGroup.map k (σ z))
  (hgen : ∀ x, k (a x) = b (g x)) (hcell : ∀ j, l (c j) = d (f j))

include hgen in
theorem square_group :
    (groupHom σ υ k l hσυ).comp (groupHom ρ σ a c hρσ) =
    (groupHom τ υ b d hτυ).comp (groupHom ρ τ g f hρτ) := by
  apply MonoidHom.ext
  intro z
  induction z using QuotientGroup.induction_on with
  | H w =>
      have hm : (FreeGroup.map k).comp (FreeGroup.map a) =
          (FreeGroup.map b).comp (FreeGroup.map g) := by
        apply FreeGroup.ext_hom
        intro x
        simp
        exact congrArg FreeGroup.of (hgen x)
      exact congrArg (fun h =>
        (QuotientGroup.mk (h w) : PresGroup υ)) hm

include hgen hcell in
theorem square_cells x :
    (mor σ υ k l hk hl hσυ).cells ((mor ρ σ a c ha hc hρσ).cells x) =
    (mor τ υ b d hb hd hτυ).cells ((mor ρ τ g f hg hf hρτ).cells x) := by
  induction x using Finsupp.induction_linear with
  | single j r =>
      change cells σ υ k l hσυ (cells ρ σ a c hρσ (Finsupp.single j r)) =
        cells τ υ b d hτυ (cells ρ τ g f hρτ (Finsupp.single j r))
      rw [cells_single, cells_single, cells_single, cells_single, hcell j]
      congr 1
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
        square_group ρ τ σ υ g f hρτ a c hρσ b d hτυ k l hσυ hgen]
  | _ => simp_all [PresMorFS.cells_add]
end Square

section Relabel
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A ≃ B) (f : J ≃ K)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

include hrel in
theorem inverse_rel k :
    ρ (f.symm k) = FreeGroup.map g.symm (τ k) := by
  have hk : τ k = FreeGroup.map g (ρ (f.symm k)) := by grind
  rw [hk]
  have hm : (FreeGroup.map g.symm).comp (FreeGroup.map g) = MonoidHom.id _ := by aesop
  simpa using (congrArg (fun h => h (ρ (f.symm k))) hm).symm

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
        have hw : (FreeGroup.map g).comp (FreeGroup.map g.symm) = MonoidHom.id _ := by aesop
        exact congrArg (fun h =>
          (QuotientGroup.mk (h w) : PresGroup τ)) hw
  induction x using Finsupp.induction_linear with
  | single j r =>
      change cells ρ τ g f hrel (cells τ ρ g.symm f.symm
        (inverse_rel ρ τ g f hrel) (Finsupp.single j r)) = _
      rw [cells_single, cells_single, Equiv.apply_symm_apply]
      congr 1
      erw [BlockMor.mapDomainRingHom_comp', hm]
      simp

  | _ => simp_all [PresMorFS.cells_add]
theorem relabel_generates : FSGenerates (mor ρ τ g f g.injective f.injective hrel) := by
  intro x hx
  let inv := mor τ ρ g.symm f.symm g.symm.injective f.symm.injective
    (inverse_rel ρ τ g f hrel)
  apply Submodule.subset_span
  exact ⟨inv.cells x, inv.cells_cycle x hx, (relabel_cells_inverse ρ τ g f hrel x).symm⟩
end Relabel

section PaddingRelabel
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (hg : Function.Injective g) (f : J ≃ K)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

theorem paddingRelabel_generates : FSGenerates (mor ρ τ g f hg f.injective hrel) := by
  let σ := FreePadding.rel ρ g
  have hσ : ∀ j, τ (f j) = FreeGroup.map (Equiv.refl B) (σ j) := by aesop
  let pad := FreePadding.structuralMap ρ g hg
  let relabel := mor σ τ (Equiv.refl B) f (Equiv.refl B).injective f.injective hσ
  have hc : ∀ x, (mor ρ τ g f hg f.injective hrel).cells x = relabel.cells (pad.cells x) := by
    intro x
    induction x using Finsupp.induction_linear with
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
    | _ => simp_all [PresMorFS.cells_add]
  have hgen := (relabel_generates σ τ (Equiv.refl B) f hσ).comp
    (FreePadding.structuralMap_generates ρ g hg)
  intro x hx
  have hs := hgen x hx
  apply Submodule.span_mono _ hs
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, hy, (hc y).symm⟩
end PaddingRelabel

end FiniteChains.PresInclusionFS

/-! Actual chain squares for restricted genus replacement. The filling
coefficients are the fixed marked-spine coefficients, transported by the
actual inclusion of stage groups. No commuting-square hypothesis is used.

-/



namespace FiniteChains.BlockFamily

variable {A C S : Type} {Z M : S → Type}
  (ρ : C ⊕ S → FreeGroup A) (b : ∀ s, M s → FreeGroup (A ⊕ Z s))
  (hfill : FilledF ρ b)
  (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b)))

theorem fsCellsF_single_extra s a :
    fsCellsF ρ b hfill c (Finsupp.single (Sum.inr s) a) =
      coeffF ρ b hfill a • fsSurfaceChain c s := by
  rw [fsCellsF, Finsupp.mapRange_single,
    ← Finsupp.smul_single_one (Sum.inr s) (coeffF ρ b hfill a),
    map_smul, fsCellsBase_single_inr]

end FiniteChains.BlockFamily

namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))
  {p t : S → Prop} (hpt : ∀ s, p s → t s)

def normalizedInclusion : PresMorFS (restrictedPresentation core hcore extra p)
    (restrictedPresentation core hcore extra t) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by
      intro j
      simpa using restrictedPresentation_incl core hcore extra hpt j)

def blockInclusion : PresMorFS (restrictedBlockPresentation core hcore extra p)
    (restrictedBlockPresentation core hcore extra t) :=
  PresInclusionFS.mor _ _ (blockGenIncl core hcore extra hpt)
    (blockCellIncl core hcore extra hpt)
    (blockGenIncl_injective core hcore extra hpt)
    (blockCellIncl_injective core hcore extra hpt)
    (restrictedBlockPresentation_incl core hcore extra hpt)

theorem blockInclusion_structural_group_square :
    (blockInclusion core hcore extra hpt).hom.comp
      (restrictedStructuralMap core hcore extra p).hom =
    (restrictedStructuralMap core hcore extra t).hom.comp
      (normalizedInclusion core hcore extra hpt).hom := by aesop

theorem blockInclusion_marked_group_square s :
    (blockInclusion core hcore extra hpt).hom.comp
      (finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra p)
        (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s) =
    finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      exact congrArg QuotientGroup.mk (congrArg
        (fun f => f (blockSubst
          (Zt := fun s => SpinePresentationGen (restrictedGenus core hcore extra p s))
          (restrictedLoops core hcore extra p) s w))
        (blockGenIncl_genEmb core hcore extra hpt s))

/-- The coefficient choices of a block are carried to the identical choices
in every later stage; no new filling is selected. -/
theorem blockInclusion_filling s :
    (finiteSpineFamilyFilling (restrictedPresentation core hcore extra p)
      (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s).mapRange
        (MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom) (map_zero _) =
    finiteSpineFamilyFilling (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  ext m : 1
  erw [BlockMor.mapDomainRingHom_comp']
  erw [blockInclusion_marked_group_square]
  rfl

theorem blockInclusion_surface_chain s
    x :
    (blockInclusion core hcore extra hpt).cells
      (Finsupp.mapDomain (fun m => Sum.inr ⟨s, m⟩) x) =
    Finsupp.mapDomain (fun m => Sum.inr ⟨labelIncl hpt s, m⟩)
      (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (blockInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | single m a =>
      simp
      change Finsupp.mapDomain (blockCellIncl core hcore extra hpt)
        ((Finsupp.single (Sum.inr ⟨s, m⟩) a).mapRange _ _) = _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
      rfl

  | _ => simp_all [Finsupp.mapDomain_add, PresMorFS.cells_add, Finsupp.mapRange_add']
def restrictedExtra (p : S → Prop) (s : {s // p s}) := extra s.val

def rawInclusion : PresMorFS (rawPresentation core (restrictedExtra extra p))
    (rawPresentation core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by intro j; cases j <;> simp [rawPresentation, oldCellIncl,
      restrictedExtra, labelIncl])

def pairInclusion : PresMorFS (beforeCorrection core (restrictedExtra extra p))
    (beforeCorrection core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by intro j; cases j <;> simp [beforeCorrection, oldCellIncl,
      restrictedExtra, labelIncl])

private theorem slide_group_square :
    (normalizedInclusion core hcore extra hpt).hom.comp
      (slideGroupHom core hcore (restrictedExtra extra p)) =
    (slideGroupHom core hcore (restrictedExtra extra t)).comp
      (pairInclusion core extra hpt).hom :=
  MonoidHom.ext fun g => QuotientGroup.induction_on g fun w => by
    change (QuotientGroup.mk (FreeGroup.map id w) :
      PresGroup (restrictedPresentation core hcore extra t)) = QuotientGroup.mk (FreeGroup.map id w)
    rfl

private theorem slide_core_group_square :
    (normalizedInclusion core hcore extra hpt).hom.comp
      (pairCoreToNormalized core hcore (restrictedExtra extra p)) =
    pairCoreToNormalized core hcore (restrictedExtra extra t) :=
  MonoidHom.ext fun g => QuotientGroup.induction_on g fun w => by
    change QuotientGroup.mk (FreeGroup.map id w) = QuotientGroup.mk w; simp

private theorem slide_columns_natural s :
    (slideColumns core hcore (restrictedExtra extra p) s).mapRange
      (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom) (map_zero _) =
    slideColumns core hcore (restrictedExtra extra t) (labelIncl hpt s) := by
  ext c : 1; erw [BlockMor.mapDomainRingHom_comp', slide_core_group_square]; rfl

private theorem normalizedInclusion_core_chain x :
    (normalizedInclusion core hcore extra hpt).cells (fsOldOneIncl x) =
      fsOldOneIncl (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (normalizedInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, PresMorFS.cells_add, hx, hy, Finsupp.mapRange_add', map_add]
  | single c a =>
      rw [fsOldOneIncl_single, Finsupp.mapRange_single, fsOldOneIncl_single]
      change Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single (Sum.inl c) a).mapRange _ _) = _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]; rfl

private theorem slide_correction_natural x :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideCorrection (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideCorrection (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, PresMorFS.cells_add, PresMorFS.cells_add, map_add, hx, hy]
  | single k a =>
      have hi : (normalizedInclusion core hcore extra hpt).cells (Finsupp.single k a) =
          Finsupp.single (oldCellIncl hpt k)
            (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a) := by
        change Finsupp.mapDomain _ ((Finsupp.single k a).mapRange _ _) = _
        rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]; rfl
      rw [hi]
      cases k with
      | inl c => simp [oldCellIncl]
      | inr s =>
          rw [coreSlideCorrection_single_inr, PresMorFS.cells_smul]
          erw [coreSlideCorrection_single_inr]
          exact congrArg (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a • ·)
            ((normalizedInclusion_core_chain core hcore extra hpt (slideColumns core hcore (restrictedExtra extra p) s)).trans
              (congrArg (fsOldOneIncl (Z := {s // t s})) (slide_columns_natural core hcore extra hpt s)))

private theorem slide_forward_natural
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ (PresGroup (restrictedPresentation core hcore extra p))) :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideForward (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideForward (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  change (normalizedInclusion core hcore extra hpt).cells (x - _) = _ - _
  rw [PresMorFS.cells_sub, slide_correction_natural]; rfl

private theorem slide_coefficient_chain_square x :
    (normalizedInclusion core hcore extra hpt).cells
      (x.mapRange (slideCoefficients core hcore (restrictedExtra extra p)) (map_zero _)) =
    ((pairInclusion core extra hpt).cells x).mapRange
      (slideCoefficients core hcore (restrictedExtra extra t)) (map_zero _) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [Finsupp.mapRange_add' (f := slideCoefficients core hcore (restrictedExtra extra p)) x y,
        PresMorFS.cells_add, PresMorFS.cells_add,
        Finsupp.mapRange_add' (f := slideCoefficients core hcore (restrictedExtra extra t)), hx, hy]
  | single j a =>
      rw [Finsupp.mapRange_single]
      change Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j _).mapRange _ _) =
        (Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j a).mapRange _ _)).mapRange _ _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single,
        Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore (restrictedExtra extra p)) a) =
        MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore (restrictedExtra extra t))
          (MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core extra hpt).hom a)
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', slide_group_square]; rfl

private theorem slide_preserves_zero
    (hzero : ∀ y, FSIsFoxCycle (beforeCorrection core (restrictedExtra extra p)) y →
      (pairInclusion core extra hpt).cells y = 0)
    {y} (hy : FSIsFoxCycle (restrictedPresentation core hcore extra p) y) :
    (normalizedInclusion core hcore extra hpt).cells y = 0 :=
  fsCells_eq_zero_of_generates (normalizationSlideMap core hcore (restrictedExtra extra p))
    (normalizationSlideMap core hcore (restrictedExtra extra t)) (pairInclusion core extra hpt)
    (normalizedInclusion core hcore extra hpt)
    (fun z => (slide_forward_natural core hcore extra hpt _).trans
      (congrArg (coreSlideForward (slideColumns core hcore (restrictedExtra extra t)))
        (slide_coefficient_chain_square core hcore extra hpt z)))
    hzero (normalizationSlideMap_generates core hcore (restrictedExtra extra p)) hy

/-- The full actual replacement preserves every zero inclusion between
positive stages. All three required chain squares have been proved. -/
theorem relativeReplacement_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (rawPresentation core (restrictedExtra extra p)) x →
      (rawInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (restrictedBlockPresentation core hcore extra p) x) :
    (blockInclusion core hcore extra hpt).cells x = 0 := by
  have h1 : ∀ y, FSIsFoxCycle (beforeCorrection core (restrictedExtra extra p)) y →
      (pairInclusion core extra hpt).cells y = 0 := fun y hy =>
    fsCells_eq_zero_of_generates (relativeRuleOneMap core (restrictedExtra extra p))
      (relativeRuleOneMap core (restrictedExtra extra t)) (rawInclusion core extra hpt)
      (pairInclusion core extra hpt) (fun z => by
        induction z using Finsupp.induction_linear with
        | single j a =>
            rw [relativeRuleOneMap_cells, Finsupp.mapRange_single]
            change Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j _).mapRange _ _) = _
            rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, relativeRuleOneMap_cells]
            change _ = (Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j a).mapRange _ _)).mapRange _ _
            rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
            congr 1
            change MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core extra hpt).hom
                (MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core (restrictedExtra extra p)).hom a) =
              MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core (restrictedExtra extra t)).hom
                (MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core extra hpt).hom a)
            rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
              show (pairInclusion core extra hpt).hom.comp (relativeRuleOneMap core (restrictedExtra extra p)).hom =
                (relativeRuleOneMap core (restrictedExtra extra t)).hom.comp (rawInclusion core extra hpt).hom from
                MonoidHom.ext fun g => QuotientGroup.induction_on g fun w => by
                  simp; change QuotientGroup.mk (FreeGroup.map id (pairSubstitution w)) =
                    (relativeRuleOneMap core (restrictedExtra extra t)).hom (QuotientGroup.mk (FreeGroup.map id w)); simp]
        | _ => simp_all [PresMorFS.cells_add])
      hzero (relativeRuleOneMap_generates core (restrictedExtra extra p)) hy
  refine fsCells_eq_zero_of_generates (restrictedStructuralMap core hcore extra p)
    (restrictedStructuralMap core hcore extra t) (normalizedInclusion core hcore extra hpt)
    (blockInclusion core hcore extra hpt) (fun z => by
      have hcoeff (a : MonoidAlgebra ℤ (PresGroup (restrictedPresentation core hcore extra p))) :
          MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom
            (MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra p).hom a) =
          MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra t).hom
            (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a) := by
        rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', blockInclusion_structural_group_square]
      induction z using Finsupp.induction_linear with
      | single k a =>
          have hi := PresInclusionFS.cells_single
            (restrictedPresentation core hcore extra p) (restrictedPresentation core hcore extra t)
            id (oldCellIncl hpt) (fun j => by simpa [FreeGroup.map.id] using restrictedPresentation_incl core hcore extra hpt j) k a
          change (normalizedInclusion core hcore extra hpt).cells (Finsupp.single k a) = _ at hi
          rw [hi]
          cases k with
          | inl c =>
              dsimp only [oldCellIncl, Sum.map_inl, id]
              rw [show (restrictedStructuralMap core hcore extra p).cells (Finsupp.single (Sum.inl c) a) = _ from
                finiteSpineFamilyStructuralMap_core_cell _ _ _ (restrictedPresentation_surface core hcore extra p) c a]
              rw [show (blockInclusion core hcore extra hpt).cells (Finsupp.single (Sum.inl c) _) = Finsupp.single (Sum.inl c) _ from
                PresInclusionFS.cells_single _ _ _ _ _ _ _]
              rw [show (restrictedStructuralMap core hcore extra t).cells (Finsupp.single (Sum.inl c) _) = _ from
                finiteSpineFamilyStructuralMap_core_cell _ _ _ (restrictedPresentation_surface core hcore extra t) c _]
              exact congrArg (Finsupp.single (Sum.inl c)) (hcoeff a)
          | inr s =>
              dsimp only [oldCellIncl, Sum.map_inr]
              change (blockInclusion core hcore extra hpt).cells (fsCellsF _ _ _ _ _) = fsCellsF _ _ _ _ _
              rw [fsCellsF_single_extra, fsCellsF_single_extra, PresMorFS.cells_smul]
              change _ • (blockInclusion core hcore extra hpt).cells (Finsupp.mapDomain (fun m => Sum.inr ⟨s, m⟩) _) = _
              rw [blockInclusion_surface_chain, blockInclusion_filling]
              exact congrArg (fun a => a • _) (hcoeff a)
      | _ => simp_all [PresMorFS.cells_add])
    (fun y hy => slide_preserves_zero core hcore extra hpt h1 hy) (restrictedStructuralMap_generates core hcore extra p) hx

end FiniteChains.RelativeNormalForm

/-! The actual fixed-core T/Q terminal step. Original extra words need not
already be products of commutators: normalization supplies them. No assumed
terminal Cockcroftness, generation, or pi1-killing conclusion remains.
Unverified proof source.
-/


namespace FiniteChains.RelativeNormalForm
open Davis.Genus BlockFamily

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

/-- The original relative group maps to its actual normalized group by
the prescribed pair substitution. -/
def rawToNormalizedGroup : PresGroup (rawPresentation core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [relSub_normalizedPresentation]
    cases j with
    | inl c =>
        change pairSubstitution (FreeGroup.map Sum.inl (core c)) ∈ _
        rw [pairSubstitution_map_core]
        exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    | inr s => exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)

theorem normalized_core_trivial
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (normalizedPresentation core hcore extra)) = 1 := by
  have h := congrArg (rawToNormalizedGroup core hcore extra) (htriv a)
  tauto

def terminalPresentation :=
  addRels (blockPresentation core hcore extra)
    (terminalSpineCaps (A := A) (K := Z × Bool) (normalizedGenus core hcore extra))

def relativeTerminalMap : PresMorFS (blockPresentation core hcore extra)
    (terminalPresentation core hcore extra) :=
  actualTerminalSpineMorFS (normalizedGenus core hcore extra)
    (normalizedLoops core hcore extra) (normalizedPresentation core hcore extra)

/-- A genuine fixed-core terminal step for an arbitrary relative source.
The source need only be Cockcroft with trivial core image. -/
theorem relativeTerminal_conclusions
    (hcoreInjective : Function.Injective (expMatrix core))
    (hP : FSIsCockcroft (rawPresentation core extra))
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    FSIsCockcroft (terminalPresentation core hcore extra) ∧
      (∀ v, FSIsFoxCycle (blockPresentation core hcore extra) v →
        (relativeTerminalMap core hcore extra).cells v = 0) :=
  actualTerminalSpineFS_conclusions core (normalizedGenus core hcore extra)
    (normalizedLoops core hcore extra) (normalizedPresentation core hcore extra)
    (normalizedPresentation_surface core hcore extra) (fun _ => rfl)
    hcoreInjective (normalizedPresentation_cockcroft core hcore extra hP)
    (normalized_core_trivial core hcore extra htriv)


def NextExtraGen := (Z × Bool) ⊕
  (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))

instance nextExtraGenDecidableEq : DecidableEq (NextExtraGen core hcore extra) :=
  Classical.decEq _

instance nextExtraGenFinite [Finite Z] [Finite S] : Finite (NextExtraGen core hcore extra) := by
  unfold NextExtraGen
  infer_instance

abbrev NextExtraCell :=
  (Σ s, NamedSpineRel (normalizedGenus core hcore extra s)) ⊕ (Z × Bool)

def flattenBlockGen :
    (PairGen A Z ⊕ (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))) ≃
      (A ⊕ NextExtraGen core hcore extra) := Equiv.sumAssoc _ _ _

def nextExtra : NextExtraCell core hcore extra → FreeGroup (A ⊕ NextExtraGen core hcore extra)
  | Sum.inl m => FreeGroup.map (flattenBlockGen core hcore extra)
      (blockPresentation core hcore extra (Sum.inr m))
  | Sum.inr k => FreeGroup.of (Sum.inr (Sum.inl k))

def nextPredicate (p : S → Prop) : NextExtraCell core hcore extra → Prop
  | Sum.inl m => p m.1
  | Sum.inr _ => False

theorem nextPredicate_mono {p t : S → Prop} (h : ∀ s, p s → t s) :
    ∀ s, nextPredicate core hcore extra p s → nextPredicate core hcore extra t s := by aesop

def stageNextGen (p : S → Prop) :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen
      (restrictedGenus core hcore extra p s))) → A ⊕ NextExtraGen core hcore extra
  | Sum.inl (Sum.inl a) => Sum.inl a
  | Sum.inl (Sum.inr z) => Sum.inr (Sum.inl z)
  | Sum.inr s => Sum.inr (Sum.inr ⟨s.1.val, s.2⟩)

theorem stageNextGen_injective (p : S → Prop) :
    Function.Injective (stageNextGen core hcore extra p) := by
  rintro (a | ⟨s, x⟩) (b | ⟨t, y⟩) h
  · cases a <;> cases b <;> simp_all [stageNextGen, NextExtraGen]
  · grind [stageNextGen]
  · grind [stageNextGen]
  · have hh := Sum.inr.inj (Sum.inr.inj h)
    have hs : s = t := Subtype.ext (congrArg Sigma.fst hh)
    subst t
    have hx : x = y := eq_of_heq (Sigma.mk.inj hh).2
    subst y
    rfl

def stageNextCell (p : S → Prop) :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra p s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨s, m⟩ => Sum.inr ⟨Sum.inl ⟨s.val, m⟩, s.property⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl ⟨s, m⟩, hs⟩ => Sum.inr ⟨⟨s, hs⟩, m⟩
    | Sum.inr ⟨Sum.inr _, hs⟩ => hs.elim
  left_inv := by rintro (c | ⟨⟨s, hs⟩, m⟩) <;> rfl
  right_inv := by
    rintro (c | ⟨⟨s, m⟩ | k, hs⟩)
    · rfl
    · rfl
    · exact hs.elim

def nextStage (p : S → Prop) :=
  rawPresentation core (restrictedExtra (nextExtra core hcore extra)
    (nextPredicate core hcore extra p))

theorem stageNext_rel (p : S → Prop)
    j :
    nextStage core hcore extra p (stageNextCell core hcore extra p j) =
      FreeGroup.map (stageNextGen core hcore extra p)
        (restrictedBlockPresentation core hcore extra p j) := by
  cases j with
  | inl c =>
      have hm : ((FreeGroup.map (stageNextGen core hcore extra p)).comp
          (FreeGroup.map Sum.inl)).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        intro a
        rfl
      exact (DFunLike.congr_fun hm (core c)).symm
  | inr m =>
      have hm : (FreeGroup.map (stageNextGen core hcore extra p)).comp
          (FreeGroup.map (genEmb (α := PairGen A Z)
            (Zt := fun s => SpinePresentationGen (restrictedGenus core hcore extra p s)) m.1)) =
        (FreeGroup.map (flattenBlockGen core hcore extra)).comp
          (FreeGroup.map (genEmb (α := PairGen A Z)
            (Zt := fun s => SpinePresentationGen (normalizedGenus core hcore extra s)) m.1.val)) := by
        apply FreeGroup.ext_hom
        intro x
        cases x with
        | inl x => cases x <;> rfl
        | inr x => rfl
      exact (DFunLike.congr_fun hm
        (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
          (restrictedLoops core hcore extra p) m.1 m.2)).symm

def stageNextMap (p : S → Prop) :
    PresMorFS (restrictedBlockPresentation core hcore extra p) (nextStage core hcore extra p) :=
  PresInclusionFS.mor _ _ (stageNextGen core hcore extra p) (stageNextCell core hcore extra p)
    (stageNextGen_injective core hcore extra p) (stageNextCell core hcore extra p).injective
    (stageNext_rel core hcore extra p)

theorem stageNextMap_generates (p : S → Prop) : FSGenerates (stageNextMap core hcore extra p) :=
  PresInclusionFS.paddingRelabel_generates _ _ (stageNextGen core hcore extra p)
    (stageNextGen_injective core hcore extra p) (stageNextCell core hcore extra p)
    (stageNext_rel core hcore extra p)

theorem nextStage_cockcroft (p : S → Prop)
    (hp : FSIsCockcroft (rawPresentation core (restrictedExtra extra p))) :
    FSIsCockcroft (nextStage core hcore extra p) := by
  apply fsIsCockcroft_of_generates (stageNextMap core hcore extra p)
    (stageNextMap_generates core hcore extra p)
  apply fsIsCockcroft_of_generates (restrictedStructuralMap core hcore extra p)
    (restrictedStructuralMap_generates core hcore extra p)
  exact normalizedPresentation_cockcroft core hcore (restrictedExtra extra p) hp

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

theorem nextStage_square
    x :
    (rawInclusion core (nextExtra core hcore extra)
      (nextPredicate_mono core hcore extra hpt)).cells ((stageNextMap core hcore extra p).cells x) =
    (stageNextMap core hcore extra t).cells ((blockInclusion core hcore extra hpt).cells x) := by
  apply PresInclusionFS.square_cells
  · aesop
  · aesop

theorem nextStage_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (rawPresentation core (restrictedExtra extra p)) x →
      (rawInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (nextStage core hcore extra p) x) :
    (rawInclusion core (nextExtra core hcore extra)
      (nextPredicate_mono core hcore extra hpt)).cells x = 0 := by
  apply fsCells_eq_zero_of_generates (stageNextMap core hcore extra p)
    (stageNextMap core hcore extra t) (blockInclusion core hcore extra hpt)
    (rawInclusion core (nextExtra core hcore extra) (nextPredicate_mono core hcore extra hpt))
    (nextStage_square core hcore extra hpt) ?_ (stageNextMap_generates core hcore extra p) hx
  intro y hy
  exact relativeReplacement_preserves_zero core hcore extra hpt hzero hy

theorem nextStage_strict s (hs : t s) (hsp : ¬ p s) :
    ∃ m, nextPredicate core hcore extra t m ∧ ¬ nextPredicate core hcore extra p m := by
  have hq := (surfaceChoice core hcore (extra s)).genus_ge_two
  let m : NamedSpineRel (normalizedGenus core hcore extra s) :=
    Sum.inr (⟨0, by change 0 < (surfaceChoice core hcore (extra s)).genus; omega⟩, false)
  aesop

end FiniteChains.RelativeNormalForm

/-! The appended terminal stage in the ambient indexing used for the
next iteration. No terminal vanishing or Cockcroft hypothesis is introduced.
Awaiting final Lean verification. -/



namespace FiniteChains.RelativeNormalForm
open Davis.Genus

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def fullNextCell :
    (C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra (fun _ => True) s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr m => Sum.inr ⟨Sum.inl m, trivial⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl m, _⟩ => Sum.inr m
    | Sum.inr ⟨Sum.inr _, h⟩ => h.elim
  left_inv := by rintro (c | m) <;> rfl
  right_inv := by rintro (c | ⟨m | k, h⟩); rfl; rfl; exact h.elim

theorem fullNext_rel j :
    nextStage core hcore extra (fun _ => True) (fullNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (blockPresentation core hcore extra j) := by
  cases j with
  | inr m => rfl
  | inl c =>
      have h : ((FreeGroup.map (flattenBlockGen core hcore extra)).comp
          (FreeGroup.map Sum.inl)).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        intro a
        rfl
      exact (DFunLike.congr_fun h (core c)).symm

def fullNextMap : PresMorFS (blockPresentation core hcore extra)
    (nextStage core hcore extra (fun _ => True)) :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (fullNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (fullNextCell core hcore extra).injective
    (fullNext_rel core hcore extra)


def terminalNextCell :
    ((C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ⊕ (Z × Bool)) ≃
      (C ⊕ NextExtraCell core hcore extra) := Equiv.sumAssoc _ _ _

theorem terminalNext_rel
    j :
    rawPresentation core (nextExtra core hcore extra) (terminalNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (terminalPresentation core hcore extra j) := by
  rcases j with (c | m) | k
  · exact fullNext_rel core hcore extra (Sum.inl c)
  · rfl
  · rfl

def terminalNextMap : PresMorFS (terminalPresentation core hcore extra)
    (rawPresentation core (nextExtra core hcore extra)) :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (terminalNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (terminalNextCell core hcore extra).injective
    (terminalNext_rel core hcore extra)


/-- A selected stage includes into the full presentation by forgetting
only the proof attached to its extra-cell labels. -/
def stageIntoFull {B T : Type} (r : T → FreeGroup (A ⊕ B)) (p : T → Prop) :
    PresMorFS (rawPresentation core (restrictedExtra r p)) (rawPresentation core r) :=
  PresInclusionFS.mor _ _ id (Sum.map id Subtype.val) Function.injective_id
    (Function.Injective.sumMap Function.injective_id Subtype.val_injective) (by
      intro j
      cases j <;> simp [rawPresentation, restrictedExtra])

theorem nextTerminal_square
    x :
    (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra (fun _ => True))).cells ((fullNextMap core hcore extra).cells x) =
    (terminalNextMap core hcore extra).cells ((relativeTerminalMap core hcore extra).cells x) := by
  have hgroup : (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra (fun _ => True))).hom.comp (fullNextMap core hcore extra).hom =
    (terminalNextMap core hcore extra).hom.comp (relativeTerminalMap core hcore extra).hom := by
    apply MonoidHom.ext
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
        change QuotientGroup.mk (FreeGroup.map id (FreeGroup.map
          (flattenBlockGen core hcore extra) w)) =
          QuotientGroup.mk (FreeGroup.map (flattenBlockGen core hcore extra) w)
        simp
  induction x using Finsupp.induction_linear with
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _
        (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a)) =
        PresInclusionFS.cells _ _ _ _ _ (addRelsCellsFS _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single,
        addRelsCellsFS_single, PresInclusionFS.cells_single]
      have hj : Sum.map id Subtype.val (fullNextCell core hcore extra j) =
          terminalNextCell core hcore extra (Sum.inl j) := by cases j <;> rfl
      rw [hj]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ
        (stageIntoFull core (nextExtra core hcore extra)
          (nextPredicate core hcore extra (fun _ => True))).hom
        (MonoidAlgebra.mapDomainRingHom ℤ (fullNextMap core hcore extra).hom a) =
        MonoidAlgebra.mapDomainRingHom ℤ (terminalNextMap core hcore extra).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (relativeTerminalMap core hcore extra).hom a)
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', hgroup]

  | _ => simp_all [PresMorFS.cells_add]
/-- The next ambient presentation is Cockcroft and the last replaced
stage maps to it by zero on every actual supported two-cycle. -/
theorem nextTerminal_conclusions
    (hinj : Function.Injective (expMatrix core))
    (hP : FSIsCockcroft (rawPresentation core extra))
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    FSIsCockcroft (rawPresentation core (nextExtra core hcore extra)) ∧
      (∀ x, FSIsFoxCycle (nextStage core hcore extra (fun _ => True)) x →
        (stageIntoFull core (nextExtra core hcore extra)
          (nextPredicate core hcore extra (fun _ => True))).cells x = 0) := by
  obtain ⟨hc, hz⟩ := relativeTerminal_conclusions core hcore extra hinj hP htriv
  refine ⟨fsIsCockcroft_of_generates (terminalNextMap core hcore extra)
    ((fun core hcore extra => PresInclusionFS.relabel_generates _ _ (flattenBlockGen core hcore extra)
          (terminalNextCell core hcore extra) (terminalNext_rel core hcore extra)) core hcore extra) hc, ?_⟩
  intro x hx
  apply fsCells_eq_zero_of_generates (fullNextMap core hcore extra)
    (terminalNextMap core hcore extra) (relativeTerminalMap core hcore extra)
    (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra (fun _ => True)))
    (nextTerminal_square core hcore extra) hz ((fun core hcore extra => PresInclusionFS.relabel_generates _ _ (flattenBlockGen core hcore extra)
          (fullNextCell core hcore extra) (fullNext_rel core hcore extra)) core hcore extra) hx

theorem block_core_trivial
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl (Sum.inl a))) :
      PresGroup (blockPresentation core hcore extra)) = 1 := by
  have hn := normalized_core_trivial core hcore extra htriv a
  have h := congrArg (blockStructuralMap core hcore extra).hom hn
  tauto

theorem nextStage_core_trivial (p : S → Prop)
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
        PresGroup (rawPresentation core (restrictedExtra extra p))) = 1) a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (nextStage core hcore extra p)) = 1 := by
  have h := congrArg (stageNextMap core hcore extra p).hom
    (block_core_trivial core hcore (restrictedExtra extra p) htriv a)
  tauto

theorem nextFull_core_trivial
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (nextExtra core hcore extra))) = 1 := by
  have h := congrArg ((terminalNextMap core hcore extra).hom.comp
    (relativeTerminalMap core hcore extra).hom) (block_core_trivial core hcore extra htriv a)
  tauto

/-- Acyclicity of the core is used through its actual supported exponent
matrix. It does not assert that the core has trivial second homotopy group. -/
theorem core_fsIsCockcroft (hinj : Function.Injective (expMatrix core)) : FSIsCockcroft core := by
  intro x hx
  have h : x.mapRange (augPres core) (map_zero _) = 0 := by
    apply hinj
    rw [expMatrix_augmentation, hx, map_zero]
    exact Finsupp.mapRange_zero
  intro c
  exact DFunLike.congr_fun h c

def coreIntoRaw : PresMorFS core (rawPresentation core extra) :=
  PresInclusionFS.mor _ _ Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective (fun _ => rfl)

theorem coreIntoRaw_zero (hinj : Function.Injective (expMatrix core))
    (htriv : ∀ a,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    x (hx : FSIsFoxCycle core x) :
    (coreIntoRaw core extra).cells x = 0 := by
  apply fsCells_eq_zero_of_isCockcroft_of_hom_trivial (coreIntoRaw core extra)
    (core_fsIsCockcroft core hinj) ?_ x hx
  apply hom_eq_one_of_gens
  intro a
  exact htriv a

end FiniteChains.RelativeNormalForm

/-! Concrete fixed-core chains in one ambient alphabet. Their fields
describe actual relators and actual coefficient maps; the replacement
and terminal conclusions used below are already proved constructions.
 -/


namespace FiniteChains.RelativeNormalForm
open Davis.Genus

variable {A C : Type} (core : C → FreeGroup A)

def stageCellEquivFull {S : Type} (p : S → Prop) (hall : ∀ s, p s) :
    (C ⊕ {s // p s}) ≃ (C ⊕ S) where
  toFun := Sum.map id Subtype.val
  invFun := Sum.map id (fun s => ⟨s, hall s⟩)
  left_inv := by rintro (c | ⟨s, hs⟩) <;> rfl
  right_inv := by rintro (c | s) <;> rfl

theorem stageIntoFull_generates {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    (p : S → Prop) (hall : ∀ s, p s) : FSGenerates (stageIntoFull core extra p) :=
  PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
    (stageCellEquivFull (C := C) p hall) (by
      intro j
      cases j <;> simp [rawPresentation, restrictedExtra, stageCellEquivFull])

def fullIntoStage {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    (p : S → Prop) (hall : ∀ s, p s) :
    PresMorFS (rawPresentation core extra) (rawPresentation core (restrictedExtra extra p)) :=
  PresInclusionFS.mor _ _ id (stageCellEquivFull (C := C) p hall).symm
    Function.injective_id (stageCellEquivFull (C := C) p hall).symm.injective (by
      intro j
      cases j <;> simp [rawPresentation, restrictedExtra, stageCellEquivFull])

theorem fullIntoStage_generates {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    (p : S → Prop) (hall : ∀ s, p s) : FSGenerates (fullIntoStage core extra p hall) :=
  PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
    (stageCellEquivFull (C := C) p hall).symm (by
      intro j
      cases j <;> simp [rawPresentation, restrictedExtra, stageCellEquivFull])

theorem rawInclusion_factor_full {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    {p t : S → Prop} (hpt : ∀ s, p s → t s) (hall : ∀ s, t s)
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (rawPresentation core (restrictedExtra extra p)))) :
    (rawInclusion core extra hpt).cells x =
      (fullIntoStage core extra t hall).cells ((stageIntoFull core extra p).cells x) := by
  have hg : (rawInclusion core extra hpt).hom =
      (fullIntoStage core extra t hall).hom.comp (stageIntoFull core extra p).hom := by
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with
    | H w => change QuotientGroup.mk (FreeGroup.map id w) =
        QuotientGroup.mk (FreeGroup.map id (FreeGroup.map id w)); simp
  induction x using Finsupp.induction_linear with
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a) =
        PresInclusionFS.cells _ _ _ _ _ (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single, PresInclusionFS.cells_single]
      have hj : oldCellIncl hpt j = (stageCellEquivFull (C := C) t hall).symm
          (Sum.map id Subtype.val j) := by cases j <;> rfl
      rw [hj]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core extra hpt).hom a =
        MonoidAlgebra.mapDomainRingHom ℤ (fullIntoStage core extra t hall).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (stageIntoFull core extra p).hom a)
      rw [BlockMor.mapDomainRingHom_comp', ← hg]

  | _ => simp_all [PresMorFS.cells_add]
/-- There are `n+1` positive stages after the unchanged core. The last
stage contains every ambient extra relator. All alphabets may be infinite. -/
structure AmbientChain (n : ℕ) where
  extraGen : Type
  extraCell : Type
  fresh : extraGen
  rel : extraCell → FreeGroup (A ⊕ extraGen)
  stage : ℕ → extraCell → Prop
  saturated : ∀ i, n ≤ i → ∀ s, stage i s
  mono : ∀ i s, stage i s → stage (i + 1) s
  strict : ∀ i, i < n → ∃ s, stage (i + 1) s ∧ ¬ stage i s
  cockcroft : ∀ i, FSIsCockcroft (rawPresentation core (restrictedExtra rel (stage i)))
  core_trivial : ∀ i a,
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (restrictedExtra rel (stage i)))) = 1
  zero : ∀ i, i < n → ∀ x,
    FSIsFoxCycle (rawPresentation core (restrictedExtra rel (stage i))) x →
      (rawInclusion core rel (mono i)).cells x = 0

namespace AmbientChain
variable {core} {n : ℕ} (c : AmbientChain core n)

theorem full_cockcroft : FSIsCockcroft (rawPresentation core c.rel) :=
  fsIsCockcroft_of_generates (stageIntoFull core c.rel (c.stage n))
    (stageIntoFull_generates core c.rel (c.stage n) (c.saturated n le_rfl)) (c.cockcroft n)

theorem full_core_trivial a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core c.rel)) = 1 := by
  have h := congrArg (stageIntoFull core c.rel (c.stage n)).hom (c.core_trivial n a)
  tauto

/-- A literal initial pair, such as the actual FS `relY`, seeds the
induction. No replacement or terminal hypotheses are part of this input. -/
def initial {Z S : Type} (z : Z) (extra : S → FreeGroup (A ⊕ Z))
    (hc : FSIsCockcroft (rawPresentation core extra))
    (ht : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    AmbientChain core 0 where
  extraGen := Z
  extraCell := S
  fresh := z
  rel := extra
  stage := fun _ _ => True
  saturated := by intros; trivial
  mono := by intros; trivial
  strict := by intro i hi; omega
  cockcroft := fun _ => fsIsCockcroft_of_generates (fullIntoStage core extra _ (fun _ => trivial))
    (fullIntoStage_generates core extra _ (fun _ => trivial)) hc
  core_trivial := by
    intro i a
    have h := congrArg (fullIntoStage core extra (fun _ => True) (fun _ => trivial)).hom (ht a)
    change QuotientGroup.mk (FreeGroup.map id (FreeGroup.of (Sum.inl a))) =
      (fullIntoStage core extra (fun _ => True) (fun _ => trivial)).hom 1 at h
    simpa using h
  zero := by intro i hi; omega

variable (hcore : Function.Surjective (expMatrix core))

def stepStage (i : ℕ) : NextExtraCell core hcore c.rel → Prop :=
  if i ≤ n then nextPredicate core hcore c.rel (c.stage i) else fun _ => True

theorem stepStage_eq_of_le i (hi : i ≤ n) :
    c.stepStage hcore i = nextPredicate core hcore c.rel (c.stage i) := if_pos hi

theorem stepStage_eq_of_not_le i (hi : ¬ i ≤ n) :
    c.stepStage hcore i = fun _ => True := if_neg hi

theorem stepStage_mono i : ∀ s,
    c.stepStage hcore i s → c.stepStage hcore (i + 1) s := by
  intro s hs
  by_cases hi : i + 1 ≤ n
  · simp only [stepStage, if_pos hi, if_pos (by omega : i ≤ n)] at *
    exact nextPredicate_mono core hcore c.rel (c.mono i) s hs
  · simp only [stepStage, if_neg hi]

theorem stepStage_strict i (hi : i < n + 1) :
    ∃ s, c.stepStage hcore (i + 1) s ∧ ¬ c.stepStage hcore i s := by
  by_cases hin : i < n
  · obtain ⟨s, hs, hsp⟩ := c.strict i hin
    simpa only [stepStage, if_pos (by omega : i ≤ n), if_pos (by omega : i + 1 ≤ n)] using
      nextStage_strict core hcore c.rel (p := c.stage i) (t := c.stage (i + 1)) s hs hsp
  · have he : i = n := by omega
    subst i
    refine ⟨Sum.inr (c.fresh, false), ?_, ?_⟩
    · simp [stepStage]
    · simp [stepStage, nextPredicate]

theorem lastStage_eq : c.stage n = fun _ => True := by
  funext s
  exact propext ⟨fun _ => trivial, fun _ => c.saturated n le_rfl s⟩

theorem stepStage_zero (hinj : Function.Injective (expMatrix core))
    i (hi : i < n + 1) (x :
      (C ⊕ {s // c.stepStage hcore i s}) →₀ MonoidAlgebra ℤ
        (PresGroup (rawPresentation core (restrictedExtra
          (nextExtra core hcore c.rel) (c.stepStage hcore i)))))
    (hx : FSIsFoxCycle (rawPresentation core (restrictedExtra
      (nextExtra core hcore c.rel) (c.stepStage hcore i))) x) :
    (rawInclusion core (nextExtra core hcore c.rel) (c.stepStage_mono hcore i)).cells x = 0 := by
  let P (p t : NextExtraCell core hcore c.rel → Prop) :=
    ∀ (hpt : ∀ s, p s → t s)
      (y : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
        (PresGroup (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p)))),
      FSIsFoxCycle (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p)) y →
        (rawInclusion core (nextExtra core hcore c.rel) hpt).cells y = 0
  have hz : P (c.stepStage hcore i) (c.stepStage hcore (i + 1)) := by
    by_cases hin : i < n
    · rw [c.stepStage_eq_of_le hcore i (by omega),
        c.stepStage_eq_of_le hcore (i + 1) (by omega)]
      intro hpt y hy
      exact nextStage_preserves_zero core hcore c.rel (c.mono i) (c.zero i hin) hy
    · have he : i = n := by omega
      subst i
      rw [c.stepStage_eq_of_le hcore n le_rfl,
        c.stepStage_eq_of_not_le hcore (n + 1) (by omega), c.lastStage_eq]
      intro hpt y hy
      rw [rawInclusion_factor_full core (nextExtra core hcore c.rel) hpt (fun _ => trivial)]
      have ht := (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft
        c.full_core_trivial).2 y hy
      rw [ht, PresMorFS.cells_zero]
  tauto

/-- The simultaneous fixed-core step `(D,L₁,…,Lₘ)` to
`(D,T L₁,…,T Lₘ,Q Lₘ)`, in actual repeated-use ambient coordinates. -/
def step (hinj : Function.Injective (expMatrix core)) : AmbientChain core (n + 1) where
  extraGen := NextExtraGen core hcore c.rel
  extraCell := NextExtraCell core hcore c.rel
  fresh := Sum.inl (c.fresh, false)
  rel := nextExtra core hcore c.rel
  stage := c.stepStage hcore
  saturated := by
    intro i hi s
    simp only [stepStage, if_neg (by omega : ¬ i ≤ n)]
  mono := c.stepStage_mono hcore
  strict := c.stepStage_strict hcore
  cockcroft := by
    intro i
    let P (p : NextExtraCell core hcore c.rel → Prop) : Prop :=
      FSIsCockcroft (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p))
    change P (c.stepStage hcore i)
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      exact nextStage_cockcroft core hcore c.rel (c.stage i) (c.cockcroft i)
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      exact fsIsCockcroft_of_generates
        (fullIntoStage core (nextExtra core hcore c.rel) (fun _ => True) (fun _ => trivial))
        (fullIntoStage_generates core (nextExtra core hcore c.rel) (fun _ => True) (fun _ => trivial))
        (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft c.full_core_trivial).1
  core_trivial := by
    intro i a
    let P (p : NextExtraCell core hcore c.rel → Prop) : Prop :=
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup
        (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p))) = 1
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      exact nextStage_core_trivial core hcore c.rel (c.stage i) (c.core_trivial i) a
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      have h := congrArg (fullIntoStage core (nextExtra core hcore c.rel)
        (fun _ => True) (fun _ => trivial)).hom
        (nextFull_core_trivial core hcore c.rel c.full_core_trivial a)
      change QuotientGroup.mk (FreeGroup.map id (FreeGroup.of (Sum.inl a))) =
        (fullIntoStage core (nextExtra core hcore c.rel) (fun _ => True) (fun _ => trivial)).hom 1 at h
      exact (show (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup
        (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) (fun _ => True)))) = 1
        from by simpa using h)
  zero := c.stepStage_zero hcore hinj

end AmbientChain

/-- Iterating the actual construction produces all finite chain lengths
over the same core. Only the initial concrete relative presentation is
an argument; all replacement and terminal obligations are discharged. -/
def ambientChains (hcore : Function.Bijective (expMatrix core))
    (initial : AmbientChain core 0) : (n : ℕ) → AmbientChain core n
  | 0 => initial
  | n + 1 => (ambientChains hcore initial n).step hcore.2 hcore.1

end FiniteChains.RelativeNormalForm

section
/-! The explicit once-around circle traversal represents its literal
four-edges-per-letter word as an actual based path homotopy.
Pending Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.PresModel
open Comb RelativeAttachment ContinuousEdgeWords

variable {A J : Type} (w : J → List (A × Bool)) (j : J) (hn : 0 < (w j).length)

def circleWordVertex (i : Fin (relatorCircleSize w j + 2)) : TCirc w :=
  (relatorCircleEnumeration w j hn i).val

def circleWordGerm (i : Fin (relatorCircleSize w j + 2)) : (orderCx (TCirc w)).E × Bool :=
  circleIndexedGerm w j (Fin.cast (relatorCircleSize_add_two w j hn) i)

theorem circleWordGerm_src i :
    circleWordVertex w j hn i =
      germSrc (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleWordGerm w j hn i) := by
  rw [circleWordGerm, circleIndexedGerm_src]
  rfl

theorem circleWordGerm_tgt (i : Fin (relatorCircleSize w j + 1)) :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (circleWordGerm w j hn i.castSucc) = circleWordVertex w j hn i.succ := by
  rw [circleWordGerm, circleIndexedGerm_tgt w j hn]
  exact congrArg Subtype.val (relatorCircleEnumeration_next w j hn i)

theorem circleWordGerm_last_tgt :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))) =
        circleWordVertex w j hn 0 := by
  rw [circleWordGerm, circleIndexedGerm_tgt w j hn]
  exact congrArg Subtype.val (relatorCircleEnumeration_last_next w j hn)

theorem circleWordGerms_eq : List.ofFn (circleWordGerm w j hn) = circLoop w j := by
  rw [List.ofFn_congr (relatorCircleSize_add_two w j hn)]
  have he : (fun i => circleWordGerm w j hn
      (Fin.cast (relatorCircleSize_add_two w j hn).symm i)) = circleIndexedGerm w j := by
    funext i
    rfl
  rw [he, circleIndexedGerm_ofFn]

def circleWordEdge (i : Fin (relatorCircleSize w j + 1)) :
    Path (orderNerveRealizationVertex (circleWordVertex w j hn i.castSucc))
      (orderNerveRealizationVertex (circleWordVertex w j hn i.succ)) :=
  orderNerveComparablePath (P := TCirc w) ((relatorCircleCycle w j hn).consecutive i)

def circleWordLastEdge :
    Path (orderNerveRealizationVertex
      (circleWordVertex w j hn (Fin.last (relatorCircleSize w j + 1))))
        (orderNerveRealizationVertex (circleWordVertex w j hn 0)) :=
  orderNerveComparablePath (P := TCirc w) (relatorCircleCycle w j hn).closing

def circleFullLoop :
    Path (orderNerveRealizationVertex (circleWordVertex w j hn 0))
      (orderNerveRealizationVertex (circleWordVertex w j hn 0)) :=
  (arcConcat (relatorCircleSize w j)
    (orderNerveRealizationVertex ∘ circleWordVertex w j hn) (circleWordEdge w j hn)).trans
      (circleWordLastEdge w j hn)

theorem circleTraversal_to_full t :
    orderNerveRealizationMap (Subtype.val : RelatorCircle w j → TCirc w) (fun _ _ h => h)
      (relatorCircleTraversal w j hn t) = circleFullLoop w j hn t := by
  have he (i : Fin (relatorCircleSize w j + 1)) (s : I) :=
    orderNerveComparablePath_natural Subtype.val (fun _ _ h => h)
      ((relatorCircleCycle w j hn).consecutive i)
      ((relatorCircleCycle w j hn).consecutive i) s
  have hp := arcConcat_natural
    (orderNerveRealizationMap (Subtype.val : RelatorCircle w j → TCirc w) (fun _ _ h => h))
    (relatorCircleSize w j)
    (orderNerveRealizationVertex ∘ (relatorCircleCycle w j hn).vertex)
    (orderNerveRealizationVertex ∘ circleWordVertex w j hn)
    (relatorCircleCycle w j hn).edge (circleWordEdge w j hn) he
  change orderNerveRealizationMap Subtype.val (fun _ _ h => h)
    (((relatorCircleCycle w j hn).prefix.trans (relatorCircleCycle w j hn).lastEdge) t) = _
  simp [circleFullLoop, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact orderNerveComparablePath_natural Subtype.val (fun _ _ h => h)
      (relatorCircleCycle w j hn).closing (relatorCircleCycle w j hn).closing _

def circleWordIndexedValid :
    IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (List.ofFn (circleWordGerm w j hn)) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ (relatorCircleSize w j + 1) (circleWordVertex w j hn)
    (fun i => circleWordGerm w j hn i.castSucc)
    (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)).append
    ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩

def circleWordValid : IsPath (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
    (circLoop w j) (circleWordVertex w j hn 0) (circleWordVertex w j hn 0) := by
  rw [← circleWordGerms_eq w j hn]
  exact circleWordIndexedValid w j hn

theorem circleFullLoop_homotopic_word :
    (circleFullLoop w j hn).Homotopic
      (affineOrderWordPath (circLoop w j) (circleWordValid w j hn)) := by
  have hp := (arcConcat_homotopic_concat (relatorCircleSize w j)
      (orderNerveRealizationVertex ∘ circleWordVertex w j hn) (circleWordEdge w j hn)).trans
    (concat_homotopic_realize_ofFn (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (orderNerveRealizationVertex (P := TCirc w))
      (fun e => orderNerveAffineEdgePath (P := TCirc w) e.property)
      (relatorCircleSize w j + 1) (circleWordVertex w j hn)
      (fun i => circleWordGerm w j hn i.castSucc)
      (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn)
      (circleWordEdge w j hn) (fun i => comparablePath_homotopic_single (P := TCirc w)
        ((relatorCircleCycle w j hn).consecutive i) _
        (circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn i)))
  have hl := comparablePath_homotopic_single (P := TCirc w) (relatorCircleCycle w j hn).closing
    (circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1)))
    (circleWordGerm_src w j hn _) (circleWordGerm_last_tgt w j hn)
  have H := (hp.hcomp hl).trans
    (realize_append (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt
      (orderNerveRealizationVertex (P := TCirc w))
      (fun e => orderNerveAffineEdgePath (P := TCirc w) e.property)
      (List.ofFn (fun i => circleWordGerm w j hn i.castSucc))
      [circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))]
      (isPath_ofFn _ _ (relatorCircleSize w j + 1) (circleWordVertex w j hn)
        (fun i => circleWordGerm w j hn i.castSucc)
        (fun i => circleWordGerm_src w j hn i.castSucc) (circleWordGerm_tgt w j hn))
      ⟨circleWordGerm_src w j hn _, circleWordGerm_last_tgt w j hn⟩)
  have hw : List.ofFn (fun i => circleWordGerm w j hn i.castSucc) ++
      [circleWordGerm w j hn (Fin.last (relatorCircleSize w j + 1))] = circLoop w j := by
    rw [← List.concat_eq_append, ← List.ofFn_succ', circleWordGerms_eq]
  aesop

end FiniteChains.PresModel
end

