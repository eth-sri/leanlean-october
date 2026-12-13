module

public import RequestProject.SpineCoordinates

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
open scoped Classical

namespace FiniteChains.Davis

open RACG Mirror Comb Nerve
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {att : NeSpx A →o X}

/-! Every one-cycle of the actual lifted base star has a finite filling there. -/

theorem qLiftedBaseStar_oneCycle_filling (a : Qpos A X att)
    (hc : IsConnected (orderCx (Qpos A X att)))
    c (hi : c ∈ Inc _)
    (hd : lengthProjection 2 c = c) (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Inc (QLiftedBaseStar a), Nerve.bdry y = c :=
  filling_of_lower_composite (qLiftedStarRetraction a hc) (qBaseIntoStar a)
    (qLiftedStarRetraction_monotone a hc) (qBaseIntoStar_monotone a)
    (qLiftedStarRetraction_le a hc) 2
    (nerve_oneCycle_filling_of_simplyConnected (qLiftedBase_simplyConnected a hc))
    c hi hd hcyc

theorem qUniversal_baseStar_fillsDegree_two x (hx : IsConnected (orderCx X)) :
    FillsDegreeIn
      (fun p : UOrder (Qpos A X att) (qNew x) => InQBaseStar (uOrderEnd p)) 2 := by
  letI : Nonempty X := ⟨x⟩
  have hc : IsConnected (orderCx (Qpos A X att)) :=
    qpos_isConnected_of_zpos (zpos_isConnected hx)
  apply fillsDegreeIn_of_subtype
  · obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover hc).surj (qNew x)
    exact ⟨p, by rw [hp]; trivial⟩
  · exact qLiftedBaseStar_oneCycle_filling (qNew x) hc

/-! Actual relative degree-two vanishing for the old/attaching pair in the Q cover. -/

/-- An old two-chain whose boundary is on the attaching locus is an attaching
two-chain modulo an old three-boundary, with exactly the same boundary.
In particular, the original chain is not assumed to be an absolute cycle. -/
theorem qUniversal_old_relative_filling x (hx : IsConnected (orderCx X))
    (z : Ch (UOrder (Qpos A X att) (qNew x)))
    (hz : z ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hd : lengthProjection 3 z = z)
    (hdz : Nerve.bdry z ∈ IncOn
      fun p => InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)) :
    ∃ t ∈ IncOn fun p => InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p),
      lengthProjection 3 t = t ∧ Nerve.bdry t = Nerve.bdry z ∧
      ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
        lengthProjection 4 y = y ∧ z = t + Nerve.bdry y := by
  have hgen : GeneratesDegreeIn (fun _ : UOrder (Qpos A X att) (qNew x) => True)
      (fun p => InQBaseStar (uOrderEnd p)) 3 := by
    intro c hc hdc hcyc
    obtain ⟨b, hb, y, hy, hbc, he⟩ := qUniversal_generatesDegreeIn_base x hx c hc hdc hcyc
    exact ⟨b, incOn_mono (fun _ h => inQBase_in_star h) hb, y, hy, hbc, he⟩
  exact relative_filling_intersection_of_ambient
    (fun _ _ => True.intro) (fun _ _ => True.intro)
    (fun a b hab _ _ => qOld_baseStar_unmixed _ _ (uOrderEnd_monotone hab))
    hgen (qUniversal_baseStar_fillsDegree_two x hx) z hz hd
    (incOn_mono (fun _ h => h.2) hdz)

/-! Relative old-cell fillings with the prescribed boundary in the actual attaching cover. -/

/-- A relative old two-chain is replaced by a two-chain on the genuine
attaching cover, with its prescribed boundary there. No zero-boundary input
is imposed on the original chain. -/
theorem qUniversal_old_relative_chain_from_attaching x
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    z
    (hz : z ∈ IncOn fun p => InQOld (uOrderEnd p))
    (hd : lengthProjection 3 z = z)
    b (hb : b ∈ Inc _)
    (hbz : Nerve.bdry z = cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew (att := att) x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
        lengthProjection 4 y = y ∧ z = cmap Subtype.val c + Nerve.bdry y := by
  letI : Nonempty X := ⟨x⟩
  let J := fun p : UOrder (Qpos A X att) (qNew x) =>
    InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)
  have hnonempty : ∃ p, J p := by
    have hc : IsConnected (orderCx (Qpos A X att)) :=
      qpos_isConnected_of_zpos (zpos_isConnected hx)
    obtain ⟨p, hp⟩ := (uOrderEnd_isPosetCover hc).surj
      (Sum.inl (posQCube σ))
    refine ⟨p, ?_⟩
    change InQOld (uOrderEnd p) ∧ InQBaseStar (uOrderEnd p)
    rw [hp]
    exact ⟨trivial, rfl⟩
  have hdz : Nerve.bdry z ∈ IncOn J := by
    rw [hbz]
    exact cmap_val_mem_incOn J hb
  obtain ⟨t, ht, htd, hdt, y, hy, hyd, he⟩ :=
    qUniversal_old_relative_filling x hx z hz hd hdz
  obtain ⟨c, hc, hct⟩ := exists_preimage_of_mem_incOn J ht
  refine ⟨c, hc, ?_, ?_, y, hy, hyd, ?_⟩
  · apply cmap_val_injective J hnonempty
    rw [← lengthProjection_cmap, hct, htd]
  · apply cmap_val_injective J hnonempty
    rw [cmap_bdry, hct, hdt, hbz]
  · rw [hct]
    exact he

end FiniteChains.Davis

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P] {a : P}

/-! Convert genuine universal-cover cellular chains into lifted-order nerve chains.
The conversion preserves coefficients, boundaries, projection, and subposet support. -/

/-- The actual cover edges, expressed in lifted-order nerve coordinates. -/
def universalNerveChain1 :
    (UE (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain1.comp (chain1 uOrderHomInv)

/-- The actual cover faces, expressed in lifted-order nerve coordinates. -/
def universalNerveChain2 :
    (UF (orderCx P) a →₀ ℤ) →ₗ[ℤ] Nerve.Ch (UOrder P a) :=
  ordNerveChain2.comp (chain2 uOrderHomInv)

theorem uOrderHomInv_edge_projection (e : UE (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onE (uOrderHomInv.onE e) = e.1.2 := congrArg (fun e : UE (orderCx P) a => e.1.2)
    (homInv_onE_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e)

theorem uOrderHomInv_face_projection (t : UF (orderCx P) a) :
    (orderCxMap uOrderEnd uOrderEnd_monotone).onF (uOrderHomInv.onF t) = t.1.2 := congrArg (fun t : UF (orderCx P) a => t.1.2)
    (homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ t)

/-- This is an equality for arbitrary chains, including relative chains. -/
theorem universalNerveChain2_bdry c :
    Nerve.bdry (universalNerveChain2 c) =
      universalNerveChain1 (Comb.bdry2 (uCover (orderCx P) a) c) := by
  change Nerve.bdry (ordNerveChain2 (chain2 uOrderHomInv c)) =
    ordNerveChain1 (chain1 uOrderHomInv (Comb.bdry2 (uCover (orderCx P) a) c))
  rw [← ordNerveChain1_bdry2, bdry2_chain2]

theorem universalNerveChain2_lengthProjection (c : UF (orderCx P) a →₀ ℤ) :
    Nerve.lengthProjection 3 (universalNerveChain2 c) = universalNerveChain2 c :=
  ordNerveChain2_lengthProjection _

theorem universalNerveChain2_mem_inc c :
    universalNerveChain2 c ∈ Nerve.Inc (UOrder P a) :=
  ordNerveChain2_mem_inc _

theorem universalNerveChain2_single (t : UF (orderCx P) a) n :
    universalNerveChain2 (Finsupp.single t n) =
      n • FreeAbelianGroup.of [(uOrderHomInv.onF t).1.1,
        (uOrderHomInv.onF t).1.2.1, (uOrderHomInv.onF t).1.2.2] := by
  change ordNerveChain2 (Finsupp.mapDomain uOrderHomInv.onF (Finsupp.single t n)) = _
  simp [ordNerveChain2]

/-- A face whose projection lies in a subposet has all lifted vertices over that subposet. -/
theorem universalNerveChain2_single_mem_incOn S
    (t : UF (orderCx P) a) n (ht : t.1.2 ∈ ordTriOn S) :
    universalNerveChain2 (Finsupp.single t n) ∈
      Nerve.IncOn fun v => S (uOrderEnd v) := by
  rw [universalNerveChain2_single]
  apply AddSubgroup.zsmul_mem
  apply Nerve.of_mem_incOn
  · grind
  · rw [← uOrderHomInv_face_projection] at ht
    simpa

/-- Finite cellular support over a subposet becomes nerve support over that same subposet.
No cycle or connectedness hypothesis is required. -/
theorem universalNerveChain2_mem_incOn S
    (c : UF (orderCx P) a →₀ ℤ)
    (hc : ∀ t ∈ c.support, t.1.2 ∈ ordTriOn S) :
    universalNerveChain2 c ∈ Nerve.IncOn fun v => S (uOrderEnd v) := by
  have he : c = ∑ t ∈ c.support, Finsupp.single t (c t) :=
    (Finsupp.sum_single c).symm
  rw [he, map_sum]
  apply AddSubgroup.sum_mem
  intro t ht
  exact universalNerveChain2_single_mem_incOn S t (c t) (hc t ht)

end FiniteChains.Comb

namespace FiniteChains.Davis

open RACG Mirror Comb Nerve in
variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {att : NeSpx A →o X} in
/-- The relative attaching-chain theorem applied to the actual supported cellular chain
in the quotient's universal cover. Its boundary is prescribed through the exact
degree-one conversion; the original chain need not be a cycle. -/
theorem qUniversal_old_cellular_relative_chain_from_attaching x
    (hx : IsConnected (orderCx X)) (σ : NeSpx A)
    z
    (hz : ∀ t ∈ z.support, t.1.2 ∈ ordTriOn InQOld)
    b (hb : b ∈ Inc _)
    (hbz : universalNerveChain1 (Comb.bdry2 (uCover (orderCx (Qpos A X att)) (qNew x)) z) =
      cmap Subtype.val b) :
    ∃ c : Ch (QLiftedAttaching (qNew x)),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧ Nerve.bdry c = b ∧
      ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
        lengthProjection 4 y = y ∧
          universalNerveChain2 z = cmap Subtype.val c + Nerve.bdry y := by
  apply qUniversal_old_relative_chain_from_attaching x hx σ (universalNerveChain2 z)
    (universalNerveChain2_mem_incOn InQOld z hz)
    (universalNerveChain2_lengthProjection z) b hb
  simp_all [universalNerveChain2_bdry]

end FiniteChains.Davis

namespace FiniteChains.Comb

variable {P : Type u} [PartialOrder P] {a : P}

/-! The actual quotient correction stays over the old subposet, before and after
deck translation and conversion to nerve chains. -/

/-- Actual cover faces whose projected triangle lies in the chosen subposet. -/
def supportedUniversalFaces (S : P → Prop) :
    Submodule ℤ (UF (orderCx P) a →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {t | t.1.2 ∈ ordTriOn S}

theorem mem_supportedUniversalFaces_iff S
    (c : UF (orderCx P) a →₀ ℤ) :
    c ∈ supportedUniversalFaces S ↔ ∀ t ∈ c.support, t.1.2 ∈ ordTriOn S := Iff.rfl

theorem chain2_mem_supportedUniversalFaces {K : Complex2}
    S (f : Hom K (uCover (orderCx P) a))
    (hf : ∀ t, (f.onF t).1.2 ∈ ordTriOn S) c :
    chain2 f c ∈ supportedUniversalFaces S := by
  apply Finsupp.supported_comap_lmapDomain ℤ ℤ f.onF {t | t.1.2 ∈ ordTriOn S}
  intro t _ <;> simp_all

/-- Deck translation changes the sheet and leaves every projected face unchanged. -/
theorem deck_mem_supportedUniversalFaces S
    g c
    (hc : c ∈ supportedUniversalFaces S) :
    (univDeck (orderCx P) a).faceChains g c ∈ supportedUniversalFaces S := by
  apply Finsupp.supported_comap_lmapDomain ℤ ℤ (deckF g) {t | t.1.2 ∈ ordTriOn S}
  exact hc

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineToQuotient_face_old t :
    ((receivedSpineToQuotient q ρ u hrho).onF t).1.2 ∈ ordTriOn InQOld := by
  solve_by_elim

theorem receivedSpineToQuotient_chain_old
    c :
    chain2 (receivedSpineToQuotient q ρ u hrho) c ∈ supportedUniversalFaces InQOld :=
  chain2_mem_supportedUniversalFaces InQOld (receivedSpineToQuotient q ρ u hrho)
    (receivedSpineToQuotient_face_old q ρ u hrho) c

theorem oldCoverToNamedQuotient_face_old
    t :
    ((oldCoverToNamedQuotient q ρ u).onF t).1.2 ∈ ordTriOn InQOld := by
  solve_by_elim

theorem oldCoverToNamedQuotient_chain_old
    c :
    chain2 (oldCoverToNamedQuotient q ρ u) c ∈ supportedUniversalFaces InQOld :=
  chain2_mem_supportedUniversalFaces InQOld (oldCoverToNamedQuotient q ρ u)
    (oldCoverToNamedQuotient_face_old q ρ u) c

theorem quotientMarkingCorrection_old
    g i :
    quotientMarkingCorrection q ρ u hrho g i ∈ supportedUniversalFaces InQOld :=
  deck_mem_supportedUniversalFaces InQOld (finiteSpineToQuotient ρ q u hrho g)
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))
    (oldCoverToNamedQuotient_chain_old q ρ u (spineOldMarkingCorrection q i))

theorem quotientMarkingCorrections_old
    c :
    quotientMarkingCorrections q ρ u hrho c ∈ supportedUniversalFaces InQOld := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa using Submodule.add_mem _ hc hd
  | single x n =>
      simpa [quotientMarkingCorrections] using Submodule.smul_mem _ n (quotientMarkingCorrection_old q ρ u hrho x.1 x.2)

/-- Both the received faces and the explicit marking correction are supported on old faces. -/
theorem quotientCorrectedRelativeChain_old
    β :
    quotientCorrectedRelativeChain q ρ u hrho β ∈ supportedUniversalFaces InQOld :=
  Submodule.sub_mem _
    (receivedSpineToQuotient_chain_old q ρ u hrho _)
    (quotientMarkingCorrections_old q ρ u hrho _)

theorem quotientCorrectedRelativeChain_face_support
    β :
    ∀ t ∈ (quotientCorrectedRelativeChain q ρ u hrho β).support,
      t.1.2 ∈ ordTriOn InQOld :=
  (mem_supportedUniversalFaces_iff InQOld _).mp
    (quotientCorrectedRelativeChain_old q ρ u hrho β)

def quotientCorrectedRelativeNerveChain
    β :=
  universalNerveChain2 (quotientCorrectedRelativeChain q ρ u hrho β)

theorem quotientCorrectedRelativeNerveChain_boundary
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho β) =
      universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i))) := by
  simp_all [quotientCorrectedRelativeNerveChain, universalNerveChain2_bdry, quotientCorrectedRelativeChain_boundary]

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! Lift the actual surface markings to the genuine attaching cover and apply
the relative old-chain filling theorem. -/

variable {P : Type u} [PartialOrder P] {a : P} in
theorem universalNerveChain1_uOrderHom (c : OrdEdge (UOrder P a) →₀ ℤ) :
    universalNerveChain1 (chain1 uOrderHom c) = ordNerveChain1 c := by
  change ordNerveChain1
    (Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain uOrderHom.onE c)) = _
  erw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv (a := a)).onE ∘ uOrderHom.onE = id := by
    funext e
    exact homInv_onE_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  erw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis

open RACG Mirror Comb in
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [PartialOrder X]
  {att : NeSpx A →o X} in
/-- The attaching-cover projection reconstructs its actual endpoint in the quotient. -/
theorem qAttachingCoverEnd_spec a p :
    qOldIncl (att := att) (posQCube (qAttachingCoverEnd a p)) = uOrderEnd p.1 := congrArg Subtype.val
    ((qPositiveOldOrderIso).symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedAttachingCover := QLiftedAttaching (namedQuotientBase ρ q u)

theorem namedAttachingEnd_isPosetCover :
    IsPosetCover (qAttachingCoverEnd (namedQuotientBase ρ q u)) :=
  qAttachingCoverEnd_isPosetCover (namedAtt ρ q u (gBase q))
    (namedBasePos_isConnected ρ q u)

def namedAttachingProjection :=
  orderCxMap (qAttachingCoverEnd (namedQuotientBase ρ q u))
    (namedAttachingEnd_isPosetCover q ρ u).mono

theorem namedAttachingProjection_isCovering :
    IsCovering (namedAttachingProjection q ρ u) :=
  isCovering_orderCxMap (namedAttachingEnd_isPosetCover q ρ u)

def namedAttachingIntoUniversal :
    Hom (orderCx (namedAttachingCover q ρ u))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  uOrderHom.comp (orderCxMap Subtype.val fun _ _ h => h)

def namedSurfaceIntoQuotient :=
  (oldIntoNamedQuotient q ρ u).comp (surfCx (cmpRel (GenusVertex q)))

theorem namedAttachingIntoUniversal_projects :
    (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
      (namedAttachingIntoUniversal q ρ u) =
      (namedSurfaceIntoQuotient q ρ u).comp (namedAttachingProjection q ρ u) := by
  apply Hom.ext'
  · funext p
    exact (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) p).symm
  · funext e
    apply Subtype.ext
    exact Prod.ext
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) e.1.1).symm
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) e.1.2).symm
  · funext t
    apply Subtype.ext
    exact Prod.ext
      (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.1).symm
      (Prod.ext
        (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.2.1).symm
        (qAttachingCoverEnd_spec (namedQuotientBase ρ q u) t.1.2.2).symm)

def namedAttachingReference
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :
    namedAttachingCover q ρ u :=
  ⟨deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u), by
    change InQOld (endV (deckV (finiteSpineToQuotient ρ q u hrho g)
        (quotientCylinderVertex q ρ u))) ∧
      InQBaseStar (endV (deckV (finiteSpineToQuotient ρ q u hrho g)
        (quotientCylinderVertex q ρ u)))
    simp only [endV_deckV, quotientCylinderVertex_end]
    exact ⟨trivial, rfl⟩⟩

theorem namedAttachingReference_projects
    g :
    (namedAttachingProjection q ρ u).onV (namedAttachingReference q ρ u hrho g) =
      gBase q := by
  apply (qPositiveOldOrderIso (att := namedAtt ρ q u)).symm.injective
  apply Subtype.ext
  change qOldIncl
    (posQCube (qAttachingCoverEnd (namedQuotientBase ρ q u)
      (namedAttachingReference q ρ u hrho g))) =
    qOldIncl (posQCube (gBase q))
  erw [qAttachingCoverEnd_spec]
  change endV (deckV _ (quotientCylinderVertex q ρ u)) = _
  erw [endV_deckV, quotientCylinderVertex_end]
  rfl

theorem exists_namedAttachingMarkingPath
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    ∃ p : List ((orderCx (namedAttachingCover q ρ u)).E × Bool),
      ∃ b : namedAttachingCover q ρ u,
        IsPath (orderCx (namedAttachingCover q ρ u)).src
          (orderCx (namedAttachingCover q ρ u)).tgt p
          (namedAttachingReference q ρ u hrho g) b ∧
        mapPath (namedAttachingProjection q ρ u) p = gSig q (i.1.val, i.2) := by
  apply exists_liftPathAt (namedAttachingProjection_isCovering q ρ u)
    (gSig q (i.1.val, i.2)) (namedAttachingReference q ρ u hrho g) (gBase q)
  erw [namedAttachingReference_projects]
  exact isPath_gSig q (i.1.val, i.2)

def namedAttachingMarkingPath
    g i :=
  Classical.choose (exists_namedAttachingMarkingPath q ρ u hrho g i)

def namedAttachingMarkingEnd
    g i :=
  Classical.choose (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

theorem namedAttachingMarkingPath_spec
    g i :
    IsPath (orderCx (namedAttachingCover q ρ u)).src
      (orderCx (namedAttachingCover q ρ u)).tgt (namedAttachingMarkingPath q ρ u hrho g i)
      (namedAttachingReference q ρ u hrho g) (namedAttachingMarkingEnd q ρ u hrho g i) ∧
    mapPath (namedAttachingProjection q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      gSig q (i.1.val, i.2) :=
  Classical.choose_spec (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

/-- The image of the path lifted in the attaching cover is the actual universal-cover lift. -/
theorem namedAttachingMarkingPath_image
    g i :
    mapPath (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u)) := by
  have hp := isPath_mapPath (namedAttachingIntoUniversal q ρ u)
    (namedAttachingMarkingPath_spec q ρ u hrho g i).1
  have he := eq_uLiftPath_of_isPath _ _ _ hp
  have hproj : mapPath
      (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (mapPath (namedAttachingIntoUniversal q ρ u)
        (namedAttachingMarkingPath q ρ u hrho g i)) =
      mapPath (namedSurfaceIntoQuotient q ρ u) (gSig q (i.1.val, i.2)) := by
    calc
      _ = mapPath
          ((univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
            (namedAttachingIntoUniversal q ρ u))
          (namedAttachingMarkingPath q ρ u hrho g i) := mapPath_comp ..
      _ = mapPath ((namedSurfaceIntoQuotient q ρ u).comp (namedAttachingProjection q ρ u))
          (namedAttachingMarkingPath q ρ u hrho g i) :=
        congrArg (fun f => mapPath f (namedAttachingMarkingPath q ρ u hrho g i))
          (namedAttachingIntoUniversal_projects q ρ u)
      _ = mapPath (namedSurfaceIntoQuotient q ρ u)
          (mapPath (namedAttachingProjection q ρ u)
            (namedAttachingMarkingPath q ρ u hrho g i)) := (mapPath_comp ..).symm
      _ = _ := congrArg (mapPath (namedSurfaceIntoQuotient q ρ u))
        (namedAttachingMarkingPath_spec q ρ u hrho g i).2
  have hsurf :=
    (mapPath_comp (oldIntoNamedQuotient q ρ u) (surfCx _) (gSig q (i.1.val, i.2))).symm
  erw [hproj, hsurf] at he
  exact he

def namedAttachingMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    fun x => pathChain (namedAttachingMarkingPath q ρ u hrho x.1 x.2)

theorem namedAttachingMarkingChains_image
    c :
    chain1 (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingChains q ρ u hrho c) =
      quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => erw [map_add, map_add, hc, hd, map_add]
  | single x n =>
      erw [namedAttachingMarkingChains, quotientSurfaceMarkingChains,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg fun z => n • z
      change Finsupp.mapDomain (namedAttachingIntoUniversal q ρ u).onE
        (pathChain (namedAttachingMarkingPath q ρ u hrho x.1 x.2)) = _
      erw [← pathChain_map]
      exact congrArg pathChain (namedAttachingMarkingPath_image q ρ u hrho x.1 x.2)

def namedAttachingNerveBoundary :=
  ordNerveChain1.comp (namedAttachingMarkingChains q ρ u hrho)

theorem namedAttachingNerveBoundary_mem_inc
    c :
    namedAttachingNerveBoundary q ρ u hrho c ∈ Inc (namedAttachingCover q ρ u) :=
  ordNerveChain1_mem_inc _

theorem namedAttachingNerveBoundary_image
    c :
    universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho c) =
      cmap Subtype.val (namedAttachingNerveBoundary q ρ u hrho c) := by
  erw [← namedAttachingMarkingChains_image]
  change universalNerveChain1 (chain1
      (uOrderHom.comp (orderCxMap Subtype.val fun _ _ h => h))
      (namedAttachingMarkingChains q ρ u hrho c)) =
    cmap Subtype.val (ordNerveChain1 (namedAttachingMarkingChains q ρ u hrho c))
  erw [chain1_comp_apply, universalNerveChain1_uOrderHom, ordNerveChain1_chain1]

/-- The actual B2 coordinate equation supplies an actual attaching-cover two-chain
with the original marked boundary, and an old three-chain correcting its image. -/
theorem quotientCorrectedRelative_attaching_filling
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    ∃ c : Ch (namedAttachingCover q ρ u),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧
      Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) ∧
      ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
        lengthProjection 4 y = y ∧
        quotientCorrectedRelativeNerveChain q ρ u hrho β =
          cmap Subtype.val c + Nerve.bdry y := by
  apply qUniversal_old_cellular_relative_chain_from_attaching
    (namedAtt ρ q u (gBase q)) (namedBasePos_isConnected ρ q u) (gBase q)
    (quotientCorrectedRelativeChain q ρ u hrho β)
    (quotientCorrectedRelativeChain_face_support q ρ u hrho β)
    (namedAttachingNerveBoundary q ρ u hrho
      ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)))
    (namedAttachingNerveBoundary_mem_inc q ρ u hrho _)
  simp_all [quotientCorrectedRelativeChain_boundary, namedAttachingNerveBoundary_image]

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {K Y Z : Complex2}

/-! The received spine is mapped into the genuine pulled-back old-cover spine. -/

theorem Hom.comp_left_cancel_of_injective (f : Hom Y Z)
    (hv : Function.Injective f.onV) (he : Function.Injective f.onE)
    (hf : Function.Injective f.onF) (r s : Hom K Y)
    (h : f.comp r = f.comp s) : r = s := by
  apply Hom.ext'
  · funext a
    exact hv (congrArg (fun k : Hom K Z => k.onV a) h)
  · funext e
    exact he (congrArg (fun k : Hom K Z => k.onE e) h)
  · funext t
    exact hf (congrArg (fun k : Hom K Z => k.onF t) h)

theorem uOrderHomInv_projection_square {P : Type} [PartialOrder P] a :
    (orderCxMap uOrderEnd uOrderEnd_monotone).comp uOrderHomInv =
      univProj (orderCx P) a := by
  apply Hom.ext'
  · funext x
    change uOrderEnd (uOrderHomInv.onV x) = endV x
    erw [uOrderHomInv_vertex]
    rfl
  · funext e
    exact uOrderHomInv_edge_projection e
  · funext t
    exact uOrderHomInv_face_projection t

theorem deckV_injective_in_group {X : Complex2} a v :
    Function.Injective fun g : Pi1 X a => deckV g v := by
  intro g h he
  obtain ⟨d, _, hu⟩ := isRegular_univProj.simply_transitive
    v (deckV g v) (endV_deckV g v).symm
  exact (hu g rfl).trans (hu h he.symm).symm

end FiniteChains.Comb

namespace FiniteChains.Davis

open RACG Mirror Comb in
variable {V : Type} [DecidableEq V] {A : CommRel V} {X : Type} [PartialOrder X]
  {att : NeSpx A →o X} in
theorem qOldCover_projection_square a
    hf :
    (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone).comp
      (orderCxMap (qOldCoverEnd a) hf) =
      (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        (orderCxMap Subtype.val
          fun _ _ h => h) := by
  apply Hom.ext'
  · funext p
    exact qOldCoverEnd_spec a p
  · funext e
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a e.1.1) (qOldCoverEnd_spec a e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a t.1.1)
      (Prod.ext (qOldCoverEnd_spec a t.1.2.1) (qOldCoverEnd_spec a t.1.2.2))

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)

abbrev namedOldCover := QLiftedOld (namedQuotientBase ρ q u)

def namedOldCoverProjection :=
  qOldCoverEnd (namedQuotientBase ρ q u)

theorem namedOldCoverProjection_isPosetCover : IsPosetCover (namedOldCoverProjection q ρ u) :=
  qOldCoverEnd_isPosetCover (namedAtt ρ q u (gBase q)) (namedBasePos_isConnected ρ q u)

variable {P : Type} [PartialOrder P] (f : P → QOld (cmpRel (GenusVertex q))) in
/-- The fibre product over the surviving spine is precisely the old-cover
spine used by the proved chain-faithfulness theorem. -/
def spinePullbackOldCoverOrderIso :
    PosetCoverPullback f (genusSpineCellToOld q) ≃o OldCoveredSpine q f where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def coveredSpineToStrictSpine :=
  (strictPullbackProjection (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm
        (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm.strictMono)

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.ReceivedTree

variable {K : Complex2.{u}} (T : SpanningTree K) {G H : Type u} [Group G] [Group H]
  (φ : PresGroup (SpanningTree.treeRel T) →* G) (η : G →* H)

/-! The received spine on every sheet of the actual quotient group.
The change of coefficient group is a cellular map, and old-cover
three-boundaries are reflected before restricting coefficients again. -/

/-- Changing the sheet group commutes with every lifted attaching path. -/
theorem liftPath_map_group p g :
    (liftPath T φ p g).map (fun eb => ((η eb.1.1, eb.1.2), eb.2)) =
      liftPath T (η.comp φ) p (η g) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
      erw [liftPath_cons, List.map_cons, liftPath_cons]
      have he : ((η (liftGerm T φ g e).1.1, (liftGerm T φ g e).1.2),
          (liftGerm T φ g e).2) = liftGerm T (η.comp φ) (η g) e := by
        obtain ⟨e, b⟩ := e
        cases b <;> simp [liftGerm, germValue, map_mul]
      erw [he, ih]
      apply congrArg (List.cons (liftGerm T (η.comp φ) (η g) e))
      apply congrArg (liftPath T (η.comp φ) p)
      exact map_mul η g (germValue T φ e)

/-- An actual cellular map, retaining the original cell in each dimension. -/
def changeGroup : Hom (cover T φ) (cover T (η.comp φ)) where
  onV x := (η x.1, x.2)
  onE x := (η x.1, x.2)
  onF x := (η x.1, x.2)
  src_onE _ := rfl
  tgt_onE x := by
    change (η x.1 * η (germValue T φ (x.2, true)), _) =
      (η (x.1 * germValue T φ (x.2, true)), _)
    erw [map_mul]
    rfl
  base_onF _ := rfl
  att_onF x := (liftPath_map_group T φ η (K.att x.2) x.1).symm

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def allQuotientSpineReceiver :=
  (finiteSpineToQuotient ρ q u hrho).comp
    (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)

abbrev allQuotientReceivedSpineCover :=
  ReceivedTree.cover (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def allQuotientReceivedSpineProjection :=
  ReceivedTree.projection (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def receivedSpineChangeToAllQuotient :=
  ReceivedTree.changeGroup (markedSpineTree q)
    (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)
    (finiteSpineToQuotient ρ q u hrho)

def allQuotientSpineOldRootReceiver :=
  pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))

theorem allQuotientSpineOldRootReceiver_compatible :
    (allQuotientSpineOldRootReceiver q ρ u).comp (allQuotientSpineReceiver q ρ u hrho) =
      (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := finiteSpineOldRootReceiver_compatible q ρ u hrho

def allQuotientReceivedSpineToQuotientOldRoot :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (allQuotientSpineReceiver q ρ u hrho) (allQuotientSpineOldRootReceiver q ρ u)
    (allQuotientSpineOldRootReceiver_compatible q ρ u hrho)

def allQuotientReceivedSpineToQuotient :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (allQuotientReceivedSpineToQuotientOldRoot q ρ u hrho)

theorem allQuotientReceivedSpineToQuotient_projects :
    (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
      (allQuotientReceivedSpineToQuotient q ρ u hrho) =
      (markedSpineToNamedQuotient q ρ u).comp
        (allQuotientReceivedSpineProjection q ρ u hrho) := by
  apply Hom.ext'
  · funext x
    change endV (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)
      (ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
        (allQuotientSpineOldRootReceiver q ρ u) x.1 x.2)) = _
    erw [endV_pathTransportV, ReceivedTree.receiverVertex_end]
    rfl
  · rfl
  · rfl

theorem allQuotientReceivedSpineToQuotient_changeGroup :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).comp
      (receivedSpineChangeToAllQuotient q ρ u hrho) =
      receivedSpineToQuotient q ρ u hrho := rfl

theorem allQuotientReceivedSpineToQuotient_chain2_changeGroup
    c :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x =>
        (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) =
      chain2 (receivedSpineToQuotient q ρ u hrho) c := by
  change chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
    (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) c) = _
  erw [← chain2_comp_apply, allQuotientReceivedSpineToQuotient_changeGroup]

theorem allQuotientReceivedSpineToQuotient_deckV
    g h
    a :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g * h, a) =
      deckV g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (h, a)) := by
  have hs : ReceivedTree.receiverVertex (markedSpineTree q)
      (markedSpineToNamedQuotient q ρ u) (allQuotientSpineOldRootReceiver q ρ u) (g * h) a =
      deckV (allQuotientSpineOldRootReceiver q ρ u g)
        (ReceivedTree.receiverVertex (markedSpineTree q)
          (markedSpineToNamedQuotient q ρ u) (allQuotientSpineOldRootReceiver q ρ u) h a) := by
    simp [ReceivedTree.receiverVertex, deckV_mul]
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
      (allQuotientSpineOldRootReceiver q ρ u) (g * h) a) = _
  erw [hs, uCoverPathTransport_deckV]
  change deckV (pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
    (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u)) g)) _ = _
  erw [pi1Conj_cancel_reverse]
  rfl

theorem allQuotientReceivedSpineToQuotient_deckF
    g h
    f :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onF (g * h, f) =
      deckF g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onF (h, f)) := by
  apply Subtype.ext
  exact Prod.ext (allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g h _) rfl

def allQuotientReceivedSpineOrderMap :=
  uOrderHomInv.comp (allQuotientReceivedSpineToQuotient q ρ u hrho)

theorem allQuotientReceivedSpineOrderMap_old a :
    InQOld (uOrderEnd ((allQuotientReceivedSpineOrderMap q ρ u hrho).onV a)) := by
  change InQOld (endV (uOrderHomInv.onV ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV a)))
  erw [uOrderHomInv_vertex]
  have h := congrArg
    (fun k : Hom (allQuotientReceivedSpineCover q ρ u hrho) (orderCx (namedQuotientPos ρ q u)) => k.onV a)
    (allQuotientReceivedSpineToQuotient_projects q ρ u hrho)
  change endV ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV a) =
    (markedSpineToNamedQuotient q ρ u).onV a.2 at h
  erw [h]
  trivial

def allQuotientReceivedSpineToOldCover :=
  orderCxRestrict (allQuotientReceivedSpineOrderMap q ρ u hrho)
    (fun p => InQOld (uOrderEnd p)) (allQuotientReceivedSpineOrderMap_old q ρ u hrho)

def allQuotientReceivedSpineToStrictSpine :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (allQuotientReceivedSpineProjection q ρ u hrho)

theorem allQuotientReceivedSpine_old_square :
    (orderCxMap (namedOldCoverProjection q ρ u)
      (namedOldCoverProjection_isPosetCover q ρ u).mono).comp
      (allQuotientReceivedSpineToOldCover q ρ u hrho) =
      (orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
        ((strictOrderIncl (GenusSpineCell q)).comp (allQuotientReceivedSpineToStrictSpine q ρ u hrho)) := by
  let j := orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone
  have hv : Function.Injective j.onV := fun _ _ h => Sum.inl.inj h
  have he : Function.Injective j.onE := by
    intro e f h
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (congrArg (fun t : OrdEdge (namedQuotientPos ρ q u) => t.1.1) h))
      (Sum.inl.inj (congrArg (fun t : OrdEdge (namedQuotientPos ρ q u) => t.1.2) h))
  have ht : Function.Injective j.onF := by
    intro e f h
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (congrArg (fun t : OrdTri (namedQuotientPos ρ q u) => t.1.1) h))
      (Prod.ext (Sum.inl.inj (congrArg (fun t : OrdTri (namedQuotientPos ρ q u) => t.1.2.1) h))
        (Sum.inl.inj (congrArg (fun t : OrdTri (namedQuotientPos ρ q u) => t.1.2.2) h)))
  apply Hom.comp_left_cancel_of_injective j hv he ht
  calc
    _ = (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        ((orderCxMap Subtype.val fun _ _ h => h).comp
          (allQuotientReceivedSpineToOldCover q ρ u hrho)) := by
      change (j.comp (orderCxMap (namedOldCoverProjection q ρ u)
        (namedOldCoverProjection_isPosetCover q ρ u).mono)).comp _ = _
      dsimp only [j, namedOldCoverProjection]
      erw [qOldCover_projection_square]
      rfl
    _ = (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        (allQuotientReceivedSpineOrderMap q ρ u hrho) := by
      erw [allQuotientReceivedSpineToOldCover, orderCxRestrict_projects]
    _ = (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
        (allQuotientReceivedSpineToQuotient q ρ u hrho) := by
      change ((orderCxMap uOrderEnd uOrderEnd_monotone).comp uOrderHomInv).comp _ = _
      erw [uOrderHomInv_projection_square]
    _ = _ := allQuotientReceivedSpineToQuotient_projects q ρ u hrho

def allQuotientReceivedSpineToPullback :=
  strictOrderPullbackHom (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q) (allQuotientReceivedSpineToOldCover q ρ u hrho)
    (allQuotientReceivedSpineToStrictSpine q ρ u hrho) (allQuotientReceivedSpine_old_square q ρ u hrho)

def allQuotientReceivedSpineToCoveredSpine :=
  (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u))
    (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).strictMono).comp
      (allQuotientReceivedSpineToPullback q ρ u hrho)

theorem allQuotientReceivedSpineToCoveredSpine_first :
    (orderCxMap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
      (oldCoveredSpineToOld_monotone q (namedOldCoverProjection q ρ u))).comp
      ((strictOrderIncl _).comp (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)) =
      allQuotientReceivedSpineToOldCover q ρ u hrho := rfl

theorem allQuotientReceivedSpineToCoveredSpine_vertex_old a :
    (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u)
      ((allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV a)).1 =
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV a := uOrderHomInv_vertex _

/-- Faithfulness of the group receiver preserves the individual sheets over
every spine vertex, including vertices away from the chosen root. -/
theorem allQuotientReceivedSpineToQuotient_sheet_injective a :
    Function.Injective fun g : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) =>
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g, a) := by
  intro g h hgh
  apply deckV_injective_in_group (X := orderCx (namedQuotientPos ρ q u))
    (namedQuotientBase ρ q u)
    ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (1, a))
  have hg := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g 1 a
  have hh := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho h 1 a
  simp_all

/-- The actual map into the pullback spine is injective on faces: its
spine projection retains the original face, and its old-cover projection
retains the sheet through the proved faithful receiver. -/
theorem allQuotientReceivedSpineToCoveredSpine_onF_injective :
    Function.Injective (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onF := by
  rintro ⟨g, t⟩ ⟨h, s⟩ he
  have hs := congrArg (coveredSpineToStrictSpine q ρ u).onF he
  change (allQuotientReceivedSpineToStrictSpine q ρ u hrho).onF (g, t) =
    (allQuotientReceivedSpineToStrictSpine q ρ u hrho).onF (h, s) at hs
  have hts : t = s := Subtype.ext hs
  subst s
  have hv : (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
      ((allQuotientReceivedSpineCover q ρ u hrho).base (g, t)) =
      (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
        ((allQuotientReceivedSpineCover q ρ u hrho).base (h, t)) := by
    erw [← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF,
      ← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF, he]
  have hv' := congrArg (fun a =>
    (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u) a).1) hv
  erw [allQuotientReceivedSpineToCoveredSpine_vertex_old, allQuotientReceivedSpineToCoveredSpine_vertex_old] at hv'
  have hg := allQuotientReceivedSpineToQuotient_sheet_injective q ρ u hrho
    ((markedSpineCx q).base t) hv'
  exact Prod.ext hg rfl

theorem allQuotientReceivedSpineToCoveredSpine_chain2_injective :
    Function.Injective (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)) :=
  Finsupp.mapDomain_injective (allQuotientReceivedSpineToCoveredSpine_onF_injective q ρ u hrho)

/-- A received spine cycle which bounds in the actual old cover is zero
already in the original group-indexed face chain. No abstract identification
of covered chains or extra injectivity hypothesis is used. -/
theorem allQuotientReceivedSpine_cycle_zero_of_old_boundary
    c
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ Inc (namedOldCover q ρ u), Nerve.bdry y =
      cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) : c = 0 := by
  have hz : chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c = 0 := by
    apply genus_old_cover_spine_chain_zero_of_boundary q (namedOldCoverProjection q ρ u)
      (namedOldCoverProjection_isPosetCover q ρ u) _ _ hbound
    simp_all [bdry2_chain2]
  apply allQuotientReceivedSpineToCoveredSpine_chain2_injective q ρ u hrho
  simpa

theorem allQuotientReceivedSpineCoveredChain_nerve_image
    c :
    cmap Subtype.val
      (cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) =
      universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c) := by
  change cmap Subtype.val
    (cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
      (ordNerveChain2 (chain2 (strictOrderIncl _)
        (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) =
    ordNerveChain2 (chain2 uOrderHomInv
      (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c))
  erw [← ordNerveChain2_chain2 _ (oldCoveredSpineToOld_monotone q
    (namedOldCoverProjection q ρ u))]
  erw [← ordNerveChain2_chain2]
  apply congrArg ordNerveChain2
  have hfirst := congrArg (fun k => chain2 k c)
    (allQuotientReceivedSpineToCoveredSpine_first q ρ u hrho)
  simp only [chain2_comp_apply] at hfirst
  erw [hfirst]
  have hrestrict := congrArg (fun k => chain2 k c)
    (orderCxRestrict_projects (allQuotientReceivedSpineOrderMap q ρ u hrho)
      (fun p => InQOld (uOrderEnd p)) (allQuotientReceivedSpineOrderMap_old q ρ u hrho))
  simp only [allQuotientReceivedSpineOrderMap, chain2_comp_apply] at hrestrict
  exact hrestrict

/-- This is the precise reflection needed after the old/star relative
filling: a three-boundary supported on actual old cells forces the original
received two-cycle, with its individual sheet coefficients, to vanish. -/
theorem allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary
    c
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ IncOn fun p : UOrder (namedQuotientPos ρ q u)
        (namedQuotientBase ρ q u) => InQOld (uOrderEnd p),
      Nerve.bdry y = universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) :
    c = 0 := by
  obtain ⟨y, hy, hdy⟩ := hbound
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn
    (fun p =>
      InQOld (uOrderEnd p)) hy
  apply allQuotientReceivedSpine_cycle_zero_of_old_boundary q ρ u hrho c hc
  refine ⟨b, hb, ?_⟩
  have hne : ∃ p : UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u),
      InQOld (uOrderEnd p) :=
    ⟨(allQuotientReceivedSpineOrderMap q ρ u hrho).onV (1, (markedSpineTree q).root),
      allQuotientReceivedSpineOrderMap_old q ρ u hrho _⟩
  apply cmap_val_injective _ hne
  erw [cmap_bdry, hby, hdy]
  exact (allQuotientReceivedSpineCoveredChain_nerve_image q ρ u hrho c).symm

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.ReceivedTree

variable {G H I : Type} [Group G] [Group H]

/-! Exact group-ring coefficient recovery from the original lifted surface
markings in the actual quotient. -/

def translateCellChain g (c : (G × I) →₀ ℤ) :=
  Finsupp.mapDomain (fun x : G × I => (g * x.1, x.2)) c

def multiplyCellChain (c : (G × I) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun g => translateCellChain g c).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem cellCoefficient_translate (g : G) c (i : I) :
    cellCoefficient i (translateCellChain g c) =
      MonoidAlgebra.single g 1 * cellCoefficient i c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [translateCellChain]
  | add c d hc hd =>
      simp_all [translateCellChain, Finsupp.mapDomain_add, map_add, mul_add]
  | single x n =>
      erw [translateCellChain, Finsupp.mapDomain_single, cellCoefficient_single,
        cellCoefficient_single]
      simp

theorem cellCoefficient_multiply (w : MonoidAlgebra ℤ G)
    c (i : I) :
    cellCoefficient i (multiplyCellChain c w) = w * cellCoefficient i c := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all [map_add, add_mul]
  | single g n =>
      erw [multiplyCellChain]
      erw [Finsupp.linearCombination_single]
      erw [map_smul, cellCoefficient_translate]
      erw [← smul_mul_assoc]
      congr 1
      simp [MonoidAlgebra.smul_single]

theorem cellCoefficient_map_group (f : G →* H) c i :
    cellCoefficient i (Finsupp.mapDomain (fun x : G × I => (f x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ f (cellCoefficient i c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [Finsupp.mapDomain_add, map_add, hc, hd]
  | single x n =>
      erw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
      by_cases h : x.2 = i <;> simp_all

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb PresModel BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedSurfaceIntoQuotient_onV_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onV := by
  intro σ τ h
  have ho := Sum.inl.inj h
  exact Subtype.ext (congrArg (fun c : QOld (cmpRel (GenusVertex q)) => c.1.spx) ho)

theorem namedSurfaceIntoQuotient_onE_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onE := by
  intro e f h
  apply Subtype.ext
  exact Prod.ext
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.1) h))
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.2) h))

def quotientMarkingFirstEdge i :=
  (namedSurfaceIntoQuotient q ρ u).onE (markingFirstEdge q i)

def quotientMarkingTail i :=
  mapPath (namedSurfaceIntoQuotient q ρ u) (markingTail q i)

theorem quotientSurfaceMarking_first_edge i :
    mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i) =
      (quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i := by
  change mapPath (oldIntoNamedQuotient q ρ u)
    (mapPath (surfCx _) (gSig q (i.1.val, i.2))) = _
  exact (mapPath_comp (oldIntoNamedQuotient q ρ u) (surfCx _) _).trans (congrArg (mapPath (namedSurfaceIntoQuotient q ρ u)) (gSig_first_edge q i))

theorem quotientMarkingFirstEdge_injective :
    Function.Injective (quotientMarkingFirstEdge q ρ u) :=
  (namedSurfaceIntoQuotient_onE_injective q ρ u).comp (markingFirstEdge_injective q)

theorem quotientMarkingTail_avoids i j
    c
    (hc : c ∈ quotientMarkingTail q ρ u j) : c.1 ≠ quotientMarkingFirstEdge q ρ u i := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  intro h
  exact markingTail_avoids_firstEdge q i j d hd
    (namedSurfaceIntoQuotient_onE_injective q ρ u h)

def allQuotientMarkingVertex
    g :=
  deckV g (quotientCylinderVertex q ρ u)

theorem allQuotientMarkingVertex_end (g) :
    endV (allQuotientMarkingVertex q ρ u g) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) := by
  erw [allQuotientMarkingVertex, endV_deckV, quotientCylinderVertex_end]

theorem quotientSurfaceMarking_isPath i :
    IsPath (orderCx (namedQuotientPos ρ q u)).src (orderCx (namedQuotientPos ρ q u)).tgt
      ((quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i)
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
  erw [← quotientSurfaceMarking_first_edge]
  exact isPath_mapPath _ (surfaceOldMarking_isPath q i)

def allQuotientSurfaceMarkingChains :=
  liftedMarkingChainMap (quotientMarkingFirstEdge q ρ u) (quotientMarkingTail q ρ u)
    (allQuotientMarkingVertex q ρ u)

/-- Every individual sheet coefficient is retained by the actual geometric
marking chains. -/
theorem allQuotientSurfaceMarkingChains_injective :
    Function.Injective (allQuotientSurfaceMarkingChains q ρ u) := liftedMarkingChainMap_injective _ _ _ (quotientSurfaceMarking_isPath q ρ u)
    _ (allQuotientMarkingVertex_end q ρ u) (quotientMarkingFirstEdge_injective q ρ u)
    (deckV_injective_in_group _ (quotientCylinderVertex q ρ u))
    (quotientMarkingTail_avoids q ρ u)

theorem quotientSurfaceMarkingChains_factor
    c :
    quotientSurfaceMarkingChains q ρ u hrho c =
      allQuotientSurfaceMarkingChains q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, Finsupp.mapDomain_add]
  | single x n =>
      simp only [Finsupp.mapDomain_single, quotientSurfaceMarkingChains,
        allQuotientSurfaceMarkingChains, liftedMarkingChainMap,
        Finsupp.linearCombination_single, quotientSurfaceMarking_first_edge,
        allQuotientMarkingVertex]

theorem allQuotientSurfaceMarkingChains_translate
    g (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.translateCellChain g c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [ReceivedTree.translateCellChain]
  | add c d hc hd =>
      simp_all [ReceivedTree.translateCellChain, Finsupp.mapDomain_add, map_add]
  | single x n =>
      erw [ReceivedTree.translateCellChain, Finsupp.mapDomain_single]
      simp only [allQuotientSurfaceMarkingChains, liftedMarkingChainMap]
      erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg fun z => n • z
      have hp := quotientSurfaceMarking_isPath q ρ u x.2
      erw [← allQuotientMarkingVertex_end] at hp
      erw [univDeck_pathChain _ _ _ hp]
      simp only [allQuotientMarkingVertex, deckV_mul]

theorem allQuotientSurfaceMarkingChains_multiply
    w (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
          (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [ReceivedTree.multiplyCellChain, LinearEquiv.coe_toLinearMap, allQuotientSurfaceMarkingChains_translate]

end

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)

/-! Old-chain corrections with coefficients in the entire quotient deck
group. -/

abbrev QuotientMarkingGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

def allQuotientMarkingCorrection g i :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

def allQuotientMarkingCorrections :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => allQuotientMarkingCorrection q ρ u x.1 x.2

theorem allQuotientMarkingCorrections_translate g
    c :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (allQuotientMarkingCorrections q ρ u c) := by
  induction c using Finsupp.induction_linear <;> simp_all [ReceivedTree.translateCellChain, allQuotientMarkingCorrections, allQuotientMarkingCorrection, DeckAction.faceChains_mul]

theorem allQuotientMarkingCorrections_multiply
    w
    c :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [ReceivedTree.multiplyCellChain, LinearEquiv.coe_toLinearMap, allQuotientMarkingCorrections_translate]

/-- The marked boundary detects the exact correction chain even when the
scalar has support outside the substituted subgroup. -/
theorem allQuotientMarkingCorrections_eq_of_boundary_multiple
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    c d
    (h : allQuotientSurfaceMarkingChains q ρ u c =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (allQuotientSurfaceMarkingChains q ρ u d)) w.coeff) :
    allQuotientMarkingCorrections q ρ u c =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u d)) w.coeff := by
  erw [← allQuotientSurfaceMarkingChains_multiply] at h
  erw [allQuotientSurfaceMarkingChains_injective q ρ u h,
    allQuotientMarkingCorrections_multiply]

/-- Consequently the correction cancels from the relative difference as an
equality of actual two-chains, before applying old-cover faithfulness. -/
theorem allQuotientCorrection_cancel_difference
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    c d
    x y
    (h : allQuotientSurfaceMarkingChains q ρ u c =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (allQuotientSurfaceMarkingChains q ρ u d)) w.coeff) :
    (x - allQuotientMarkingCorrections q ρ u c) -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (y - allQuotientMarkingCorrections q ρ u d)) w.coeff =
    x - Finsupp.linearCombination ℤ (fun g =>
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g y) w.coeff := by
  have hs : Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (y - allQuotientMarkingCorrections q ρ u d)) w.coeff =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g y) w.coeff -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u d)) w.coeff := by
    clear h
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add w z hw hz => erw [MonoidAlgebra.coeff_add, map_add, map_add, map_add, hw, hz]; abel
    | single g n => simp only [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, map_sub, smul_sub]
  simp_all [hs, allQuotientMarkingCorrections_eq_of_boundary_multiple q ρ u w c d h]

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem quotientMarkingCorrections_factor
    c :
    quotientMarkingCorrections q ρ u hrho c =
      allQuotientMarkingCorrections q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear <;> simp_all [quotientMarkingCorrections, allQuotientMarkingCorrections, quotientMarkingCorrection, allQuotientMarkingCorrection]

/-- Reflect the same polygon scalar on both parts of the named relation
vector at once. This avoids choosing unrelated scalars for faces and markings. -/
theorem quotientNamedCoefficients_reflect_multiple
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    w
    (hf : Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
        ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm fun j => β (Sum.inl j)) =
      ReceivedTree.multiplyCellChain
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
          ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm fun j => γ (Sum.inl j))) w)
    (hm : Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) =
      ReceivedTree.multiplyCellChain
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => γ (Sum.inr i))) w) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  apply finiteSpineCoefficientMap_reflect_multiple ρ q u hrho β γ w
  intro m
  cases m with
  | inl j =>
      have h := congrArg (ReceivedTree.cellCoefficient j) hf
      simpa only [ReceivedTree.cellCoefficient_map_group,
        ReceivedTree.cellCoefficient_multiply, ReceivedTree.cellCoefficient_coordinates_symm,
        finiteSpineCoefficientMap] using h
  | inr i =>
      have h := congrArg (ReceivedTree.cellCoefficient i) hm
      simpa only [ReceivedTree.cellCoefficient_map_group,
        ReceivedTree.cellCoefficient_multiply, ReceivedTree.cellCoefficient_coordinates_symm,
        finiteSpineCoefficientMap] using h

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.ReceivedTree

open SpanningTree
variable {K : Complex2} (T : SpanningTree K) {G H I : Type} [Group G] [Group H]
  (φ : PresGroup (treeRel T) →* G)

/-! Recover the entire named relation vector from its genuine geometric
relative class. -/

theorem bdry2_translateCellChain g c :
    Comb.bdry2 (cover T φ) (translateCellChain g c) =
      translateCellChain g (Comb.bdry2 (cover T φ) c) :=
  DeckAction.faceChains_boundary (deck T φ) g c

theorem bdry2_multiplyCellChain w c :
    Comb.bdry2 (cover T φ) (multiplyCellChain c w) =
      multiplyCellChain (Comb.bdry2 (cover T φ) c) w := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [multiplyCellChain, bdry2_translateCellChain]

theorem markedChainMap_translate p
    g (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (translateCellChain g c) =
      translateCellChain g (markedChainMap T φ p c) := by
  change markedChainMap T φ p (translateCellChain g c) =
    chain1 ((deck T φ).cellHom g) (markedChainMap T φ p c)
  induction c using Finsupp.induction_linear with
  | zero => simp [translateCellChain]
  | add c d hc hd =>
      simp_all [translateCellChain, Finsupp.mapDomain_add, map_add]
  | single x n =>
      erw [translateCellChain, Finsupp.mapDomain_single, markedChainMap_single,
        markedChainMap_single, map_smul]
      congr 1
      erw [liftPath_translate]
      exact pathChain_map ((deck T φ).cellHom g) (liftPath T φ (p x.2) x.1)

theorem markedChainMap_multiply p
    w (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (multiplyCellChain c w) =
      multiplyCellChain (markedChainMap T φ p c) w := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [multiplyCellChain, markedChainMap_translate]

theorem markedChainMap_changeGroup (η : G →* H) p
    c :
    chain1 (changeGroup T φ η) (markedChainMap T φ p c) =
      markedChainMap T (η.comp φ) p
        (Finsupp.mapDomain (fun x : G × I => (η x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [map_add, Finsupp.mapDomain_add]
  | single x n =>
      erw [Finsupp.mapDomain_single, markedChainMap_single, markedChainMap_single, map_smul]
      congr 1
      change Finsupp.mapDomain (changeGroup T φ η).onE (pathChain _) = _
      erw [← pathChain_map]
      exact congrArg pathChain (liftPath_map_group T φ η (p x.2) x.1)

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineFaceChain_marked_boundary
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 (singleReceivedSpineCover q ρ u)
      (receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit β) =
      ReceivedTree.markedChainMap (markedSpineTree q)
        (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)
        (fun i => (treeMarkedSpineLoop q i).1)
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) := by
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    (markedSpineTree q)
    (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)
    (treeMarkedSpineLoop q) (fun i => β (Sum.inr i))
    (receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit β)
  intro z
  let βF := β
  have hz0 := receivedSpineFaceChain_relative_boundary ρ (fun _ : PUnit => q)
    (fun _ => u) PUnit.unit βF
  have hwords : familyFiniteSpineWordBlock (fun _ : PUnit => q) (fun _ => u) =
      finiteSpineWordBlock q u := by
    funext s
    cases s
    rfl
  have hz := hz0 (by
    intro t
    with_reducible
      convert hβ t using 1
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      all_goals first
        | exact Subsingleton.elim ..
        | rfl
        | exact congrArg (substPresF ρ) hwords) z
  refine hz.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg fun a => βF (Sum.inr i) * a
  exact (receivedSpineWordReceiver_coeff ρ (fun _ : PUnit => q)
    (fun _ => u) PUnit.unit (fox z (spinePresentationMarkedWord q i))).symm

theorem allQuotientReceivedSpineToQuotient_chain2_translate
    g
    c :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
  erw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply congrArg fun f => Finsupp.mapDomain f c
  funext x
  exact allQuotientReceivedSpineToQuotient_deckF q ρ u hrho g x.1 x.2

theorem allQuotientReceivedSpineToQuotient_chain2_multiply
    w
    c :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear <;> simp_all [ReceivedTree.multiplyCellChain, LinearEquiv.coe_toLinearMap, allQuotientReceivedSpineToQuotient_chain2_translate]

/-- Once polygon reconstruction identifies the genuine relative geometric
class, all named coefficients are a single multiple of the reference vector.
The only remaining inputs are explicit geometric equalities of actual chains. -/
theorem finiteSpine_relative_class_principal
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (hmark : quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (quotientSurfaceMarkingChains q ρ u hrho
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i))))) w.coeff)
    (hrel : ∃ y ∈ IncOn (fun p : UOrder (namedQuotientPos ρ q u)
        (namedQuotientBase ρ q u) => InQOld (uOrderEnd p)),
      Nerve.bdry y = universalNerveChain2
        (quotientCorrectedRelativeChain q ρ u hrho β -
          Finsupp.linearCombination ℤ (fun g =>
            (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
              (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff)) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  let F : PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      QuotientMarkingGroup q ρ u := finiteSpineToQuotient ρ q u hrho
  let cβ : (singleReceivedSpineCover q ρ u).F →₀ ℤ :=
    receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β
  let cγ : (singleReceivedSpineCover q ρ u).F →₀ ℤ :=
    receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit γ
  let c : (QuotientMarkingGroup q ρ u × (markedSpineCx q).F) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2)) cβ
  let d : (QuotientMarkingGroup q ρ u × (markedSpineCx q).F) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2)) cγ
  let m : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2))
    ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))
  let n : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2))
    ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i)))
  have hm : allQuotientSurfaceMarkingChains q ρ u m =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (allQuotientSurfaceMarkingChains q ρ u n)) w.coeff := by
    simpa only [quotientSurfaceMarkingChains_factor] using hmark
  have hmn : m = ReceivedTree.multiplyCellChain n w := by
    erw [← allQuotientSurfaceMarkingChains_multiply] at hm
    exact allQuotientSurfaceMarkingChains_injective q ρ u hm
  let M := ReceivedTree.markedChainMap (markedSpineTree q)
    (allQuotientSpineReceiver q ρ u hrho) (fun i => (treeMarkedSpineLoop q i).1)
  have hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = M m := by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cβ) = _
    erw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u β hβ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _
  have hd : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) d = M n := by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cγ) = _
    erw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u γ hγ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _
  have hcycle : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho)
      (c - ReceivedTree.multiplyCellChain d w) = 0 := by
    erw [map_sub, hc, ReceivedTree.bdry2_multiplyCellChain, hd, hmn]
    change M (ReceivedTree.multiplyCellChain n w) - ReceivedTree.multiplyCellChain (M n) w = 0
    erw [ReceivedTree.markedChainMap_multiply, sub_self]
  have hcmap : chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c =
      chain2 (receivedSpineToQuotient q ρ u hrho) cβ :=
    allQuotientReceivedSpineToQuotient_chain2_changeGroup q ρ u hrho cβ
  have hdmap : chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) d =
      chain2 (receivedSpineToQuotient q ρ u hrho) cγ :=
    allQuotientReceivedSpineToQuotient_chain2_changeGroup q ρ u hrho cγ
  have hcorr : quotientCorrectedRelativeChain q ρ u hrho β -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff =
      chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
        (c - ReceivedTree.multiplyCellChain d w) := by
    erw [map_sub, allQuotientReceivedSpineToQuotient_chain2_multiply, hcmap, hdmap]
    simp only [quotientCorrectedRelativeChain, quotientMarkingCorrections_factor]
    exact allQuotientCorrection_cancel_difference q ρ u w m n
      (chain2 (receivedSpineToQuotient q ρ u hrho) cβ)
      (chain2 (receivedSpineToQuotient q ρ u hrho) cγ) hm
  have hcd : c = ReceivedTree.multiplyCellChain d w := by
    apply sub_eq_zero.mp
    apply allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary q ρ u hrho _ hcycle
    simpa only [hcorr] using hrel
  apply quotientNamedCoefficients_reflect_multiple q ρ u hrho β γ w
  · convert hcd using 1 <;> rfl
  · simpa only [m, n, F] using hmn

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {K Y Z : Complex2.{u}}

/-! The full pulled-back spine in the universal old cover has actual named
tree-cover coordinates before substitution. -/

theorem universal_pi1Map_comp f (g : Hom Y Z) (a : K.V)
    z :
    pi1Map (g.comp f) a z = pi1Map g (f.onV a) (pi1Map f a z) := by
  refine Quotient.inductionOn z ?_
  intro p
  apply congrArg Pi1.mk <;> simp_all [mapPath, Hom.comp, List.map_map, Function.comp_def]

theorem universal_chain2_comp f (g : Hom Y Z) (c : K.F →₀ ℤ) :
    chain2 (g.comp f) c = chain2 g (chain2 f c) := by
  change Finsupp.mapDomain (g.onF ∘ f.onF) c =
    Finsupp.mapDomain g.onF (Finsupp.mapDomain f.onF c)
  erw [Finsupp.mapDomain_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

def universalSpineToOld :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

abbrev universalSpineOldBase :=
  (universalSpineToOld q).onV (markedSpineTree q).root

theorem universalSpineToOld_pi1_bijective :
    Function.Bijective (pi1Map (universalSpineToOld q) (markedSpineTree q).root) := by
  erw [markedSpineTree_root]
  have he : pi1Map (universalSpineToOld q) (markedSpineBase q) =
      (genusSpineToOldPi1Equiv q).toMonoidHom.comp (markedSpinePi1Equiv q).toMonoidHom := by
    apply MonoidHom.ext
    intro z
    exact universal_pi1Map_comp (componentIncl (genusSpineCx q) (spineBase q))
      (genusSpineToOld q) (markedSpineBase q) z
  erw [he]
  exact (genusSpineToOldPi1Equiv q).bijective.comp (markedSpinePi1Equiv q).bijective

/-- The receiver is the actual geometric fundamental-group equivalence,
with named generators folded back to the tree presentation. -/
def universalSpineOldReceiver :=
  (ReceivedTree.canonicalReceiver (markedSpineTree q) (universalSpineToOld q)).comp
    (namedSpineGroupEquiv q).symm.toMonoidHom

theorem universalSpineOldReceiver_bijective :
    Function.Bijective (universalSpineOldReceiver q) :=
  (universalSpineToOld_pi1_bijective q).comp
    ((spinePresentationPi1Equiv q).symm.bijective.comp (namedSpineGroupEquiv q).symm.bijective)

def universalSpineWordReceiver :=
  (namedSpineGroupEquiv q).toMonoidHom

theorem universalSpineOldReceiver_compatible :
    (universalSpineOldReceiver q).comp (universalSpineWordReceiver q) =
      (pi1Map (universalSpineToOld q) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by
  aesop

abbrev universalNamedSpineCover :=
  ReceivedTree.cover (markedSpineTree q) (universalSpineWordReceiver q)

def universalNamedSpineComparison :=
  ReceivedTree.comparison (markedSpineTree q) (universalSpineToOld q)
    (universalSpineWordReceiver q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_compatible q)

abbrev universalOldOrder :=
  UOrder (QOld (cmpRel (GenusVertex q))) (universalSpineOldBase q)

theorem universalOldEnd_isPosetCover :
    IsPosetCover (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
      (a := universalSpineOldBase q)) := by
  letI : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩
  exact uOrderEnd_isPosetCover isConnected_orderCx_qOld

def universalReceivedOrderMap :=
  uOrderHomInv.comp (universalNamedSpineComparison q)

def universalReceivedStrictSpine :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (ReceivedTree.projection (markedSpineTree q) (universalSpineWordReceiver q))

theorem universalReceived_spine_square :
    (orderCxMap uOrderEnd (universalOldEnd_isPosetCover q).mono).comp
      (universalReceivedOrderMap q) =
      (orderCxMap (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
        ((strictOrderIncl (GenusSpineCell q)).comp (universalReceivedStrictSpine q)) := by
  apply Hom.ext'
  · funext a
    change uOrderEnd (uOrderHomInv.onV
      (ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
        (universalSpineOldReceiver q) a.1 a.2)) = _
    erw [uOrderHomInv_vertex]
    exact ReceivedTree.receiverVertex_end ..
  · funext e
    exact uOrderHomInv_edge_projection
      (ReceivedTree.receiverEdge (markedSpineTree q) (universalSpineToOld q)
        (universalSpineOldReceiver q) e.1 e.2)
  · funext t
    exact uOrderHomInv_face_projection
      (ReceivedTree.receiverFace (markedSpineTree q) (universalSpineToOld q)
        (universalSpineOldReceiver q) t.1 t.2)

abbrev universalSpinePullback :=
  PosetCoverPullback (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
    (a := universalSpineOldBase q)) (genusSpineCellToOld q)

def universalReceivedToPullback :=
  strictOrderPullbackHom uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
    (universalReceivedOrderMap q) (universalReceivedStrictSpine q)
    (universalReceived_spine_square q)

theorem universalPullbackFace_ext
    t s
    (hp : (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF t =
      (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF s)
    (hs : (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF t =
      (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF s) : t = s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun t => t.1.1) hp) (congrArg (fun t => t.1.1) hs)
  · apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.1) hp) (congrArg (fun t => t.1.2.1) hs)
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.2) hp) (congrArg (fun t => t.1.2.2) hs)

/-- Every actual pulled-back spine face has named tree-cover coordinates.
The two ingredients are full-spine connectivity and the pre-substitution
geometric receiver equivalence. -/
theorem universalReceivedToPullback_onF_surjective :
    Function.Surjective (universalReceivedToPullback q).onF := by
  intro t
  let original := strictPullbackOriginal
    (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q))
    (genusSpineCellToOld q)
  let projection := strictPullbackProjection
    (uOrderEnd (P := QOld (cmpRel (GenusVertex q))))
    (universalOldEnd_isPosetCover q) (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
  obtain ⟨s, hs⟩ := markedSpine_component_onF_surjective q (projection.onF t)
  have ht : (uOrderFace (original.onF t)).1.2 =
      (universalSpineToOld q).onF s := by
    have hpair : (uOrderFace (original.onF t)).1.2 =
        (genusSpineToOld q).onF (projection.onF t) := by
      apply Subtype.ext
      exact Prod.ext t.1.1.2 (Prod.ext t.1.2.1.2 t.1.2.2.2)
    exact hpair.trans (congrArg (genusSpineToOld q).onF hs).symm
  obtain ⟨g, hg⟩ := ReceivedTree.receiverFace_fiber_surjective
    (markedSpineTree q) (universalSpineToOld q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_bijective q).2 s (uOrderFace (original.onF t)) ht
  refine ⟨(g, s), universalPullbackFace_ext q _ t ?_ ?_⟩
  · change (universalReceivedOrderMap q).onF (g, s) = original.onF t
    apply uOrderFace_injective
    exact (homInv_onF_apply uOrderHom Function.bijective_id ⟨uOrderEdge_injective, uOrderEdge_surjective⟩ ⟨uOrderFace_injective, uOrderFace_surjective⟩ _).trans hg
  · exact hs

def universalSpinePullbackOldOrderIso :
    universalSpinePullback q ≃o OldCoveredSpine q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)) where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def universalReceivedToCoveredSpine :=
  (strictOrderCxMap (universalSpinePullbackOldOrderIso q)
    (universalSpinePullbackOldOrderIso q).strictMono).comp (universalReceivedToPullback q)

theorem universalReceivedToCoveredSpine_onF_surjective :
    Function.Surjective (universalReceivedToCoveredSpine q).onF := by
  intro t
  obtain ⟨c, hc⟩ := universalReceivedToPullback_onF_surjective q
    ((strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
      (universalSpinePullbackOldOrderIso q).symm.strictMono).onF t)
  refine ⟨c, ?_⟩
  change (strictOrderCxMap (universalSpinePullbackOldOrderIso q)
    (universalSpinePullbackOldOrderIso q).strictMono).onF
      ((universalReceivedToPullback q).onF c) = t
  simp_all [strictOrderCxMap, OrderIso.apply_symm_apply]

/-- This is the concrete pre-substitution chain lift needed for the normalized
marked reference filling. It applies to every finite chain on the full geometric spine. -/
theorem universalReceivedToCoveredSpine_chain2_surjective :
    Function.Surjective (chain2 (universalReceivedToCoveredSpine q)) :=
  Finsupp.mapDomain_surjective (universalReceivedToCoveredSpine_onF_surjective q)

/-- Keeping the underlying spine edge and its actual initial lift retains
both coordinates of a received edge. -/
def universalCoveredSpineToStrictSpine :=
  (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
        (universalSpinePullbackOldOrderIso q).symm.strictMono)

theorem universalReceivedToCoveredSpine_vertex_old
    a :
    oldCoveredSpineToOld q uOrderEnd ((universalReceivedToCoveredSpine q).onV a) =
      (universalNamedSpineComparison q).onV a := uOrderHomInv_vertex _

theorem universalReceivedToCoveredSpine_onE_injective :
    Function.Injective (universalReceivedToCoveredSpine q).onE := by
  rintro ⟨g, e⟩ ⟨h, d⟩ he
  have hed : e = d := Subtype.ext
    (congrArg (universalCoveredSpineToStrictSpine q).onE he)
  subst d
  have hv : (universalReceivedToCoveredSpine q).onV
      ((universalNamedSpineCover q).src (g, e)) =
      (universalReceivedToCoveredSpine q).onV
        ((universalNamedSpineCover q).src (h, e)) := by
    erw [← (universalReceivedToCoveredSpine q).src_onE,
      ← (universalReceivedToCoveredSpine q).src_onE, he]
  have hv' := congrArg (oldCoveredSpineToOld q uOrderEnd) hv
  erw [universalReceivedToCoveredSpine_vertex_old,
    universalReceivedToCoveredSpine_vertex_old] at hv'
  have hg := ReceivedTree.receiverVertex_fiber_injective
    (markedSpineTree q) (universalSpineToOld q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_bijective q).1 ((markedSpineCx q).src e) hv'
  exact Prod.ext hg rfl

theorem universalReceivedToCoveredSpine_chain1_injective :
    Function.Injective (chain1 (universalReceivedToCoveredSpine q)) :=
  Finsupp.mapDomain_injective (universalReceivedToCoveredSpine_onE_injective q)

theorem universalReceivedCoveredChain_nerve_image
    d :
    Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
      (ordNerveChain2 (ordStrictInclusion2
        (chain2 (universalReceivedToCoveredSpine q) d))) =
      universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) := by
  have hfirst :
      (orderCxMap (oldCoveredSpineToOld q uOrderEnd)
        (oldCoveredSpineToOld_monotone q uOrderEnd)).comp
        ((strictOrderIncl _).comp (universalReceivedToCoveredSpine q)) =
        universalReceivedOrderMap q := rfl
  change Nerve.cmap _ (ordNerveChain2 (chain2 (strictOrderIncl _)
    (chain2 (universalReceivedToCoveredSpine q) d))) =
    ordNerveChain2 (chain2 uOrderHomInv (chain2 (universalNamedSpineComparison q) d))
  erw [← ordNerveChain2_chain2]
  apply congrArg ordNerveChain2
  have he := congrArg (fun k => chain2 k d) hfirst
  simpa only [universal_chain2_comp, universalReceivedOrderMap] using he

/-- The geometric adjustment lifts back to genuine pre-substitution tree
coordinates with its exact boundary preserved. The prescribed geometric
class is an explicit input here, rather than a claimed canonical choice. -/
theorem universalSpine_adjust_filling
    d
    z
    (hz : z ∈ Nerve.Inc (universalOldOrder q))
    (hd : Nerve.lengthProjection 3 z = z)
    (hb : Nerve.bdry z = Nerve.bdry
      (Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (universalReceivedToCoveredSpine q) d))))) :
    ∃ d' : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d' = Comb.bdry2 (universalNamedSpineCover q) d ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        z = Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
          (ordNerveChain2 (ordStrictInclusion2
            (chain2 (universalReceivedToCoveredSpine q) d'))) + Nerve.bdry y := by
  obtain ⟨c, hcb, y, hy, hzy⟩ := genus_old_cover_spine_adjust_filling q
    uOrderEnd (universalOldEnd_isPosetCover q)
    (chain2 (universalReceivedToCoveredSpine q) d) z hz hd hb
  obtain ⟨d', hd'⟩ := universalReceivedToCoveredSpine_chain2_surjective q c
  refine ⟨d', ?_, y, hy, ?_⟩
  · apply universalReceivedToCoveredSpine_chain1_injective q
    erw [← bdry2_chain2, ← bdry2_chain2, hd']
    exact hcb
  · erw [hd']
    exact hzy

/-- Cellular form of the actual geometric adjustment: equality of the
specified old-cover boundaries is sufficient, with no support premise added. -/
theorem universalSpine_adjust_to_chain
    d
    z
    (hz : Comb.bdry2 _ z = chain1 (universalNamedSpineComparison q)
      (Comb.bdry2 (universalNamedSpineCover q) d)) :
    ∃ d' : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d' = Comb.bdry2 (universalNamedSpineCover q) d ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 z = universalNerveChain2
          (chain2 (universalNamedSpineComparison q) d') + Nerve.bdry y := by
  obtain ⟨d', hbd, y, hy, hzy⟩ := universalSpine_adjust_filling q d
    (universalNerveChain2 z) (universalNerveChain2_mem_inc z)
    (universalNerveChain2_lengthProjection z) (by
      simp_all [universalReceivedCoveredChain_nerve_image, universalNerveChain2_bdry, bdry2_chain2])
  refine ⟨d', hbd, y, hy, ?_⟩
  simp_all [universalReceivedCoveredChain_nerve_image]

end

section

open RACG Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q]

/-! Convert a geometrically normalized pre-substitution spine filling to the
full named Fox filling, preserving the marked coefficients and the original
face coordinates. -/

theorem sum_namedSpineRel {M : Type*} [AddCommMonoid M]
    (f : NamedSpineRel q → M) :
    (∑ m, f m) = (∑ j : SpinePresentationRel q, f (Sum.inl j)) +
      ∑ i : Fin q × Bool, f (Sum.inr i) := by
  have hu : (Finset.univ : Finset (NamedSpineRel q)) =
      @Finset.univ (NamedSpineRel q)
        (instFintypeSum (SpinePresentationRel q) (Fin q × Bool)) :=
    congrArg (@Finset.univ (NamedSpineRel q)) (Subsingleton.elim ..)
  simp_all

def namedSpineSurfaceWord : FreeGroup (NamedSpineGen q) :=
  commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inr i)) (finitePairs q)

def namedSpineSurfaceMarkingCoefficient i :=
  quotRingHom ℤ (relSub (namedSpinePresentation q))
    (fox (Sum.inr i) (namedSpineSurfaceWord q))

def normalizedNamedSpineVector (d : (universalNamedSpineCover q).F →₀ ℤ) :=
  Sum.elim (fun j => ReceivedTree.cellCoefficient j d) (namedSpineSurfaceMarkingCoefficient q)

theorem universalSpineWordCoefficient x :
    ReceivedTree.coefficientMap (markedSpineTree q) (universalSpineWordReceiver q) x =
      NamedPresentation.wordCoefficientMap (spinePresentation q) (spinePresentationMarkedWord q) x := by
  change MonoidAlgebra.mapDomainRingHom ℤ (universalSpineWordReceiver q)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (spinePresentation q))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (namedSpinePresentation q)))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.inl) x)
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

theorem namedSpineSurfaceWord_fox_internal z :
    fox (Sum.inl z) (namedSpineSurfaceWord q) = 0 := by
  have hw : namedSpineSurfaceWord q = FreeGroup.map Sum.inr
      (commWord (fun i : Fin q × Bool => FreeGroup.of i) (finitePairs q)) := by
    simp [namedSpineSurfaceWord, map_commWord, FreeGroup.map.of]
  erw [hw]
  exact fox_map_of_not_mem_range Sum.inr (fun _ => Sum.inl_ne_inr) _

/-- An initial filling with this exact boundary exists before geometric
normalization. Its arbitrary homology class will subsequently be adjusted to
the explicitly constructed degree-one polygon. -/
theorem exists_universalNamedSpine_markedFilling :
    ∃ d : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) := by
  have hw : namedSpineSurfaceWord q ∈ relSub (namedSpinePresentation q) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (relSub (namedSpinePresentation q))) (namedSpineSurfaceWord q) = 1
    erw [namedSpineSurfaceWord, map_commWord]
    exact namedSpine_surface_filling q
  obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure
    (N := relSub (namedSpinePresentation q)) (ρ := namedSpinePresentation q)
    (fun m => Subgroup.subset_normalClosure ⟨m, rfl⟩) hw
  have hrow a :
      (∑ m, c m * foxMatrixPres (namedSpinePresentation q) a m) =
        quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q)) := by
    have h := congrArg (fun x => x a) hc
    erw [fsCoverSecondBoundary_apply, Finsupp.sum_fintype _ _ fun _ => zero_mul _] at h
    exact h
  have hm i : c (Sum.inr i) = namedSpineSurfaceMarkingCoefficient q i := by
    have h := hrow (Sum.inr i)
    erw [sum_namedSpineRel] at h
    simpa [namedSpinePresentation,
      NamedPresentation.matrix_marked_relator, NamedPresentation.matrix_marked_name,
      namedSpineSurfaceMarkingCoefficient] using h
  let d :=
    (ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm fun j => c (Sum.inl j)
  refine ⟨d, ?_⟩
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    (markedSpineTree q) (universalSpineWordReceiver q)
    (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) d
  intro z
  erw [ReceivedTree.cellCoefficient_bdry2]
  simp only [d, ReceivedTree.cellCoefficient_coordinates_symm,
    universalSpineWordCoefficient, treeMarkedSpineLoop]
  have hz := hrow (Sum.inl z)
  erw [namedSpineSurfaceWord_fox_internal, map_zero] at hz
  erw [sum_namedSpineRel] at hz
  simp only [namedSpinePresentation, NamedPresentation.matrix_internal_relator,
    NamedPresentation.matrix_internal_name, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at hz
  refine (sub_eq_zero.mp hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => x * NamedPresentation.wordCoefficientMap
    (spinePresentation q) (spinePresentationMarkedWord q)
    (fox z (spinePresentationMarkedWord q i))) (hm i)

/-- Every actual filling with the prescribed marked boundary gives all Fox
coordinates, including the name-relator coordinates, with their exact signs. -/
theorem normalizedNamedSpineVector_boundary
    d
    (hd : Comb.bdry2 (universalNamedSpineCover q) d =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q))
    a :
    (∑ m, normalizedNamedSpineVector q d m * foxMatrixPres (namedSpinePresentation q) a m) =
      quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q)) := by
  cases a with
  | inl z =>
      have h := congrArg (ReceivedTree.cellCoefficient z.1) hd
      erw [ReceivedTree.cellCoefficient_bdry2, ReceivedTree.cellCoefficient_markedChain] at h
      simp only [universalSpineWordCoefficient, treeMarkedSpineLoop] at h
      erw [namedSpineSurfaceWord_fox_internal, map_zero]
      simp_all [sum_namedSpineRel, namedSpinePresentation, NamedPresentation.matrix_internal_relator, NamedPresentation.matrix_internal_name, normalizedNamedSpineVector, Sum.elim_inl, Sum.elim_inr, spinePresentation, spinePresentationMarkedWord]
  | inr i =>
      simp [sum_namedSpineRel, namedSpinePresentation, NamedPresentation.matrix_marked_relator, NamedPresentation.matrix_marked_name, normalizedNamedSpineVector, namedSpineSurfaceMarkingCoefficient]

theorem spineReorderHom_fox a w :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a w)) =
    quotRingHom ℤ (relSub (markedSpineBeta q))
      (fox (Sum.swap a) (FreeGroup.map Sum.swap w)) := by
  simpa only [fox_map Sum.swap (Equiv.sumComm ..).injective] using
    spineReorderHom_coeff q (fox a w)

theorem spineReorderHom_matrix a m :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (foxMatrixPres (namedSpinePresentation q) a m) =
    foxMatrixPres (markedSpineBeta q) (Sum.swap a) m :=
  spineReorderHom_fox q a (namedSpinePresentation q m)

def normalizedMarkedSpineFilling d :=
  Finsupp.equivFunOnFinite.symm fun m =>
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m)

@[simp] theorem normalizedMarkedSpineFilling_apply
    d m :
    normalizedMarkedSpineFilling q d m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m) := by
  simp [normalizedMarkedSpineFilling]

/-- This is the full pre-substitution B1 certificate for the normalized
reference; it can replace the arbitrary Crowell choice without changing any
of the later substitution or family arguments. -/
theorem normalizedMarkedSpineFilling_boundary
    d
    (hd : Comb.bdry2 (universalNamedSpineCover q) d =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q))
    a :
    (∑ m, normalizedMarkedSpineFilling q d m * foxMatrixPres (markedSpineBeta q) a m) =
      quotRingHom ℤ (relSub (markedSpineBeta q))
        (fox a (commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inl i)) (finitePairs q))) := by
  have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q))
    (normalizedNamedSpineVector_boundary q d hd (Sum.swap a))
  simp only [map_sum, map_mul, spineReorderHom_matrix, spineReorderHom_fox,
    Sum.swap_swap] at h
  simp_all [namedSpineSurfaceWord, map_commWord, FreeGroup.map.of, Sum.swap_inr, normalizedMarkedSpineFilling_apply]

end

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Equivariant cap fillings obtained by translating one actual filling per disk. -/

abbrev fullCubeMarkBase := (markedSpineToFullCube q).onV (markedSpineBase q)

abbrev fullCubeMarkCover := uCover (orderCx (QCube (cmpRel (GenusVertex q)))) (fullCubeMarkBase q)

def fullCubeBaseCapChain x :=
  fullCubeCoverCapChain q x (UV.base _ (fullCubeMarkBase q)) rfl

/-! Genuine old-block cover chains correcting the surviving-spine marking to its surface loop. -/

abbrev markingOldCover :=
  uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q))

/-- The marking correction is supported on actual old-block cover faces. -/
theorem exists_lifted_marking_correction x :
    ∃ d : (markingOldCover q).F →₀ ℤ,
      Comb.bdry2 (fullCubeMarkCover q)
        (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) d) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) -
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  have hp := (spineMarkedLoop_toOld_htpy q x).symm.isPath
    (isPath_mapPath (surfCx _) (isPath_gSig q (x.1.val, x.2)))
  obtain ⟨d, hd⟩ := @exists_mapped_lifted_homotopy_chain
    (orderCx (QOld (cmpRel (GenusVertex q)))) (orderCx (QCube (cmpRel (GenusVertex q))))
    (posQCube (gBase q)) (oldToFullCube q)
    (UV.base (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)))
    (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1)
    (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2)))
    (posQCube (gBase q)) hp (spineMarkedLoop_toOld_htpy q x)
  refine ⟨d, ?_⟩
  have he1 : mapPath (oldToFullCube q)
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1) =
      mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1 := by
    convert congrArg (fun p => mapPath (oldToFullCube q)
      (mapPath (genusSpineToOld q) p)) (markedSpineLoop_inclusion q x).symm using 1 <;>
      simp only [markedSpineToFullCube, mapPath, Hom.comp, List.map_map, Function.comp_def] <;> rfl
  have he2 : mapPath (oldToFullCube q)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) =
      mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)) := by
    simp only [mapPath, List.map_map]
    rfl
  erw [he1, he2] at hd
  exact hd

def liftedMarkingCorrection x :=
  Classical.choose (exists_lifted_marking_correction q x)

theorem liftedMarkingCorrection_boundary x :
    Comb.bdry2 (fullCubeMarkCover q)
      (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q)))
        (liftedMarkingCorrection q x)) =
    pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
      (UV.base _ (fullCubeMarkBase q))) -
    pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
      (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
      (UV.base _ (fullCubeMarkBase q))) :=
  Classical.choose_spec (exists_lifted_marking_correction q x)

/-! Controlled cap fillings in the actual full cube universal cover. -/

def markingCornerLift :=
  extend (coneRadial (surfaceFullCube (cmpRel (GenusVertex q)))
    (positiveCorner _) (positiveCorner_le_surface _) (gBase q), false)
    (UV.base _ (fullCubeMarkBase q))

theorem markingCornerLift_end : endV (markingCornerLift q) =
    positiveCorner (cmpRel (GenusVertex q)) :=
  endV_extend (by rfl)

theorem markingCornerLift_reference_base :
    coneCoverReference (surfaceFullCube (cmpRel (GenusVertex q)))
      (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q) (gBase q) =
      UV.base _ (fullCubeMarkBase q) := by
  have h := extend_revGerm
    (c := UV.base _ (fullCubeMarkBase q))
    (eb := (coneRadial (surfaceFullCube (cmpRel (GenusVertex q)))
      (positiveCorner _) (positiveCorner_le_surface _) (gBase q), false)) (by rfl)
  exact h

def markingCoverConeFan (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  coneCoverFan (surfaceFullCube (cmpRel (GenusVertex q))) (surfaceFullCube_monotone _)
    (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q)
    (markingCornerLift_end q) (pathChain (gSig q (x.1.val, x.2)))

theorem markingCoverConeFan_boundary x :
    Comb.bdry2 (fullCubeMarkCover q) (markingCoverConeFan q x) =
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  erw [markingCoverConeFan, coneCoverFan_loop_lift_boundary _ _ _ _ _ _
    (isPath_gSig q (x.1.val, x.2)), markingCornerLift_reference_base]

def markingOldImage (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) (liftedMarkingCorrection q x)

def controlledCoverCap x :=
  markingOldImage q x + markingCoverConeFan q x

/-- The old-cover correction and the controlled cone fan fill the exact lifted cap loop. -/
theorem controlledCoverCap_boundary x :
    Comb.bdry2 (fullCubeMarkCover q) (controlledCoverCap q x) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) := by
  simp [controlledCoverCap, markingOldImage, liftedMarkingCorrection_boundary, markingCoverConeFan_boundary]

/-- Its projection splits into old-block faces and the explicit positive-corner cone fan. -/
theorem controlledCoverCap_hurewicz x :
    hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) =
      chain2 (oldToFullCube q) (hurewicz _ (posQCube (gBase q)) (liftedMarkingCorrection q x)) +
        surfaceCornerFan (cmpRel (GenusVertex q)) (pathChain (gSig q (x.1.val, x.2))) := by
  erw [controlledCoverCap, map_add]
  apply congrArg₂ (· + ·)
  · exact hurewicz_univLift_chain2 (posQCube (gBase q)) (oldToFullCube q)
      (liftedMarkingCorrection q x)
  · erw [markingCoverConeFan, coneCoverFan_hurewicz]
    rfl

end FiniteChains.Davis.Genus
