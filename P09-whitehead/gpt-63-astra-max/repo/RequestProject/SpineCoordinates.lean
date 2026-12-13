module

public import RequestProject.Monodromy
public import RequestProject.Realization
public import RequestProject.SpineBlocks
public import RequestProject.TreeCoordinates

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u v w
open scoped Classical

namespace FiniteChains.Comb

/-! The actual capped spine and the Fox complex of its genuine presentation agree. -/

 theorem coverCycles_cockcroft_iff {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
    (ρ : J → FreeGroup α) :
    (∀ c : (univCover ρ).F →₀ ℤ, bdry2 (univCover ρ) c = 0 →
      Finsupp.mapDomain Prod.snd c = 0) ↔ _root_.FiniteChains.IsCockcroft ρ := by
  constructor
  · intro h v hv j
    let c := (coords (relSub ρ) J).symm v
    have hcoords : coords (relSub ρ) J c = v := LinearEquiv.apply_symm_apply _ v
    have hcycle : bdry2 (univCover ρ) c = 0 := by
      apply (univCover_bdry2_eq_zero_iff ρ c).mpr
      intro i
      rw [hcoords]
      exact hv i
    have hz := h c hcycle
    have ha := augQ_coords ρ c j
    rw [hcoords, hz] at ha
    exact ha
  · intro h c hc
    have hv := (univCover_bdry2_eq_zero_iff ρ c).mp hc
    apply Finsupp.ext
    intro j
    rw [← augQ_coords]
    exact h _ hv j

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

instance : Fintype (SpinePresentationGen q) := Fintype.ofFinite _

instance : Fintype (SpinePresentationRel q) := Fintype.ofFinite _

instance : Fintype (SpinePresentationRel q ⊕ (Fin q × Bool)) := Fintype.ofFinite _

end

open RACG Mirror Comb BlockFamily

section
variable (q₀ : ℕ) [NeZero q₀]

/-! Exact relative boundary of a genuinely substituted finite genus spine. -/

/-- Reordering distinguished and internal generators in the actual presentation. -/
def spineReorderHom : PresGroup (namedSpinePresentation q₀) →*
    PresGroup (markedSpineBeta q₀) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (markedSpineBeta q₀))).comp (FreeGroup.map Sum.swap)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩))

theorem spineReorderHom_coeff x :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (quotRingHom ℤ (relSub (namedSpinePresentation q₀)) x) =
    quotRingHom ℤ (relSub (markedSpineBeta q₀)) (freeRingMap Sum.swap x) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (namedSpinePresentation q₀))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (markedSpineBeta q₀)))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.swap) x)
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

theorem spineReorderHom_fox_internal z m :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q₀)
      (foxMatrixPres (namedSpinePresentation q₀) (Sum.inl z) m) =
    foxMatrixPres (markedSpineBeta q₀) (Sum.inr z) m := by
  rw [foxMatrixPres, spineReorderHom_coeff, foxMatrixPres]
  change _ = quotRingHom ℤ _
    (fox (Sum.swap (Sum.inl z)) (FreeGroup.map Sum.swap (namedSpinePresentation q₀ m)))
  rw [fox_map Sum.swap (Equiv.sumComm ..).injective]

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

/-- The constructed receiver from the genuine named spine into the actual
simultaneously substituted group. No injectivity of this receiver is asserted. -/
def familySpineHom s : PresGroup (namedSpinePresentation (q s)) →*
    PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  (markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s).comp (spineReorderHom (q s))

theorem familySpine_matrix_internal s z
    m :
    foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
      (foxMatrixPres (namedSpinePresentation (q s)) (Sum.inl z) m) := by
  have h := foxMatrix_markedBlock_internal
    ρ u (fun s => markedSpineBeta (q s)) s z m
  rw [← spineReorderHom_fox_internal, BlockMor.mapDomainRingHom_comp'] at h
  assumption

/-- The actual internal Fox boundary equals the boundary of the named spine
over precisely the group ring of the simultaneous substitution. -/
theorem familySpine_internalBoundary s
    β
    z :
    (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) =
    NamedPresentation.receivedFoxBoundary (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) β (Sum.inl z) := Finset.sum_congr (by ext; simp) fun m _ => congrArg (β m * ·) (familySpine_matrix_internal ρ q u s z m)

/-- The hypothesis on one block in B2 is exactly a prescribed marked boundary
in its original spine presentation, with the full group-ring coefficients. -/
theorem familySpine_internal_zero_iff s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) :
    (∀ z : SpinePresentationGen (q s),
      (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0) ↔
    ∀ z : SpinePresentationGen (q s),
      (∑ j, β (Sum.inl j) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentation (q s) j))) =
      ∑ i, β (Sum.inr i) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentationMarkedWord (q s) i)) := by
  simp only [familySpine_internalBoundary]
  exact NamedPresentation.receivedFoxBoundary_internal_zero_iff _ _ _ β

end

variable {A Jr S : Type} (ρ : Jr ⊕ S → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup A)

/-! A genuine spine cover with the actual substituted group as its sheet set. -/

def receivedSpineWordReceiver s :=
  (familySpineHom ρ q u s).comp
    (NamedPresentation.inclusion (spinePresentation (q s)) (spinePresentationMarkedWord (q s)))

abbrev receivedSpineCover s :=
  ReceivedTree.cover (markedSpineTree (q s)) (receivedSpineWordReceiver ρ q u s)

/-- Its word coefficients are exactly the coefficient map in the relative Fox
boundary already proved for the substituted family. -/
theorem receivedSpineWordReceiver_coeff s x :
    MonoidAlgebra.mapDomainRingHom ℤ (receivedSpineWordReceiver ρ q u s)
      (quotRingHom ℤ (relSub (spinePresentation (q s))) x) =
    NamedPresentation.receivedWordCoefficientMap (spinePresentation (q s))
      (spinePresentationMarkedWord (q s)) (familySpineHom ρ q u s) x := by
  unfold NamedPresentation.receivedWordCoefficientMap NamedPresentation.wordCoefficientMap
  change MonoidAlgebra.mapDomainRingHom ℤ (receivedSpineWordReceiver ρ q u s)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (spinePresentation (q s)))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
      (MonoidAlgebra.mapDomainRingHom ℤ
        (QuotientGroup.mk' (relSub (namedSpinePresentation (q s))))
        (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.inl) x))
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

theorem familySpineHom_marked s i :
    familySpineHom ρ q u s (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (u s i)) := by
  change QuotientGroup.mk (FreeGroup.map (genEmb s)
      (blockSubst u s (FreeGroup.map Sum.swap (FreeGroup.of (Sum.inr i))))) = _
  erw [FreeGroup.map.of, Sum.swap_inr, blockSubst_of_inl]
  have h : (FreeGroup.map (genEmb (α := A) s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) := by
    apply FreeGroup.ext_hom
    simp [genEmb]
  exact congrArg QuotientGroup.mk (DFunLike.congr_fun h (u s i))

/-- The old-face part of a named coefficient vector as an actual finite chain
in the constructed cover, with every group coefficient retained. -/
def receivedSpineFaceChain s
    (β : NamedSpineRel (q s) → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)))) :=
  (ReceivedTree.cellCoordinates (SpinePresentationRel (q s))).symm fun j => β (Sum.inl j)

theorem receivedSpineFaceChain_coefficient s
    β j :
    ReceivedTree.cellCoefficient j (receivedSpineFaceChain ρ q u s β) = β (Sum.inl j) :=
  ReceivedTree.cellCoefficient_coordinates_symm ..

/-- The actual two-boundary of the old face chain has the prescribed marked-word
coordinates whenever the genuine B2 internal-coordinate condition holds. -/
theorem receivedSpineFaceChain_relative_boundary s
    β
    (hβ : ∀ z : SpinePresentationGen (q s),
      (∑ m, β m * foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
        (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0)
    z :
    ReceivedTree.cellCoefficient z.1
      (Comb.bdry2 (receivedSpineCover ρ q u s) (receivedSpineFaceChain ρ q u s β)) =
      ∑ i, β (Sum.inr i) * NamedPresentation.receivedWordCoefficientMap
        (spinePresentation (q s)) (spinePresentationMarkedWord (q s))
        (familySpineHom ρ q u s) (fox z (spinePresentationMarkedWord (q s) i)) := by
  erw [ReceivedTree.cellCoefficient_bdry2]
  simp only [receivedSpineFaceChain_coefficient, ReceivedTree.coefficientMap,
    RingHom.comp_apply]
  change (∑ j, β (Sum.inl j) * MonoidAlgebra.mapDomainRingHom ℤ
    (receivedSpineWordReceiver ρ q u s)
    (quotRingHom ℤ (relSub (spinePresentation (q s)))
      (fox z (spinePresentation (q s) j)))) = _
  simp only [receivedSpineWordReceiver_coeff]
  exact (familySpine_internal_zero_iff ρ q u s β).mp hβ z

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.OrdCocycle

open SpanningTree
variable {P : Type u} [Preorder P] {G : Type v} [Group G] (T : SpanningTree (orderCx P))
  (φ : PresGroup (treeRel T) →* G)

/-! Construct the old-piece cocycle from the actual finite-spine receiver,
then glue it to a base receiver using only the genuine marked readings. -/

def fromTreeReceiver : OrdCocycle P G where
  val a b := if hab : a ≤ b then φ (wordClass T [ordPos hab]) else 1
  comp := by
    intro a b c hab hbc
    simp only [dif_pos hab, dif_pos hbc, dif_pos (hab.trans hbc)]
    rw [← map_mul, ← wordClass_append]
    exact congrArg φ (wordClass_htpy T (htpy_orderCx_tri hab hbc))

theorem fromTreeReceiver_readGerm e :
    (fromTreeReceiver T φ).readGerm e = φ (wordClass T [e]) := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, side⟩ := e
  cases side
  · change (if h : a ≤ b then φ (wordClass T [ordPos h]) else 1)⁻¹ =
      φ (wordClass T [ordNeg hab])
    rw [dif_pos hab]
    have hr : wordClass T [ordNeg hab] = (wordClass T [ordPos hab])⁻¹ := by
      erw [← QuotientGroup.mk_inv, ← pathWord_revPath]
      rfl
    simp_all
  · change (if h : a ≤ b then φ (wordClass T [ordPos h]) else 1) = _
    rw [dif_pos]
    rfl

theorem fromTreeReceiver_readPath p :
    (fromTreeReceiver T φ).readPath p = φ (wordClass T p) := by
  induction p with
  | nil => simp [wordClass, pathWord_nil]
  | cons e p ih =>
    rw [readPath_cons, fromTreeReceiver_readGerm, ih, ← map_mul, ← wordClass_append]
    rfl

/-- Every actual fundamental-group homomorphism is realized by a cocycle.
The spanning tree is constructed from connectedness and has the prescribed root. -/
theorem exists_of_monodromy (hP : IsConnected (orderCx P)) x
    (ψ : Pi1 (orderCx P) x →* G) :
    ∃ c : OrdCocycle P G, ∀ p : Loop (orderCx P) x,
      c.readPath p.1 = ψ (Pi1.mk p) := by
  obtain ⟨T, hT⟩ := SpanningTree.exists_of_isConnected hP x
  subst x
  refine ⟨fromTreeReceiver T (ψ.comp (SpanningTree.presToPi1 T)), ?_⟩
  intro p
  rw [fromTreeReceiver_readPath]
  change ψ (SpanningTree.presToPi1 T (SpanningTree.pi1ToPres T (Pi1.mk p))) = _
  rw [SpanningTree.presToPi1_pi1ToPres]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb BlockFamily
variable (q₀ : ℕ) [NeZero q₀] {G : Type v} [Group G]
  (φ : PresGroup (namedSpinePresentation q₀) →* G)

def oldSpineReceiver :=
  φ.comp (namedSpineToOldEquiv q₀).symm.toMonoidHom

theorem oldSpineReceiver_marked (x : Fin q₀ × Bool) :
    oldSpineReceiver q₀ φ
      (Pi1.mk ⟨mapPath (surfCx (cmpRel (GenusVertex q₀)))
        (gSig q₀ (x.1.val, x.2)),
        isPath_mapPath (surfCx _) (isPath_gSig q₀ (x.1.val, x.2))⟩) =
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) := by
  have hm := namedSpineToOld_marked q₀ x
  rw [spineMarkedLoop_toOld_class] at hm
  change φ ((namedSpineToOldEquiv q₀).symm _) = _
  rw [← hm, MulEquiv.symm_apply_apply]

/-- The receiver is carried by an actual cocycle on the old geometric block;
the standard surface loops read the exact distinguished names. -/
theorem exists_oldSpineCocycle :
    ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q₀))) G,
      (∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath p.1 = oldSpineReceiver q₀ φ (Pi1.mk p)) ∧
      ∀ x : Fin q₀ × Bool,
        c.readPath (mapPath (surfCx (cmpRel (GenusVertex q₀)))
          (gSig q₀ (x.1.val, x.2))) =
          φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) := by
  letI : Nonempty (GenusVertex q₀) := ⟨cV (gc q₀) (cyc (8 * q₀) 0)⟩
  obtain ⟨c, hread⟩ := OrdCocycle.exists_of_monodromy isConnected_orderCx_qOld
    (posQCube (gBase q₀))
    (oldSpineReceiver q₀ φ)
  refine ⟨c, hread, ?_⟩
  intro x
  rw [hread ⟨_, isPath_mapPath (surfCx _) (isPath_gSig q₀ (x.1.val, x.2))⟩]
  exact oldSpineReceiver_marked q₀ φ x

/-- Given the actual readings of the base, the reverse receiver extends over
the whole geometric quotient and has the prescribed homomorphism on old loops. -/
theorem exists_quotientReceiver {X : Type} [Preorder X]
    (att : NeSpx (cmpRel (GenusVertex q₀)) →o X) (base : OrdCocycle X G)
    (hbase : ∀ x : Fin q₀ × Bool,
      base.readPath (mapPath (orderCxMap att att.monotone) (gSig q₀ (x.1.val, x.2))) =
        φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q₀)) X att) G,
      (∀ x y, c.val (qNew x) (qNew y) = base.val x y) ∧
      c.val (qNew (att (gBase q₀))) (qOldIncl (posQCube (gBase q₀))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q₀)))) (posQCube (gBase q₀)),
        c.readPath (mapPath (orderCxMap qOldIncl qOldIncl_monotone) p.1) =
          oldSpineReceiver q₀ φ (Pi1.mk p) := by
  obtain ⟨old, hread, hmark⟩ := exists_oldSpineCocycle q₀ φ
  obtain ⟨c, hcold, hcbase, hccyl⟩ := exists_quotientCocycle_of_marked q₀ att old base
    fun x => (hmark x).trans (hbase x).symm
  refine ⟨c, hcbase, hccyl, ?_⟩
  intro p
  have he : c.comap (qOldIncl (att := att)) qOldIncl_monotone = old :=
    OrdCocycle.eq_of_val_eq hcold
  rw [← OrdCocycle.comap_readPath, he]
  exact hread p

end

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
  {G : Type v} [Group G] (j : PresGroup ρ →* G)

/-- The receiver on the named base presentation is the original receiver
after the proved elimination of the auxiliary names. -/
def namedBaseReceiver :=
  j.comp (SurfaceWordExpansion.elimination ρ u (finitePairs q) hrho)

omit [NeZero q] in
theorem namedBaseReceiver_marked x :
    namedBaseReceiver ρ q u hrho j (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      j (QuotientGroup.mk (u x)) := by
  change j (QuotientGroup.mk
    (SurfaceWordExpansion.foldNames u (FreeGroup.of (Sum.inr x)))) = _
  simp [SurfaceWordExpansion.foldNames, FreeGroup.lift_apply_of, Sum.elim_inr]

def namedBaseCocycle :=
  (presGroupCocycle (namedPres ρ q u)
    (genusW (namedPres ρ q u) (namedA q) (namedB q) q)
    (mk_genusW _ _ _ _ (namedPres_surface ρ q u))).postcompose
      (namedBaseReceiver ρ q u hrho j)

theorem namedBaseCocycle_marked x :
    (namedBaseCocycle ρ q u hrho j).readPath
      (mapPath (orderCxMap
        (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q)
        (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q).monotone)
        (gSig q (x.1.val, x.2))) = j (QuotientGroup.mk (u x)) := by
  let ep := namedPres ρ q u
  let aa := namedA (α := α) q
  let bb := namedB (α := α) q
  let w := genusW ep aa bb q
  have hh := (namedBaseCocycle ρ q u hrho j).readPath_htpy
    (genus_hread ep aa bb q PUnit.unit (x.1.val, x.2))
  simp only [List.nil_append, revPath_nil, List.append_nil] at hh
  rw [hh]
  have hl : genusLw aa bb q PUnit.unit.{1} (x.1.val, x.2) = [(Sum.inr x, true)] :=
    namedLw_eq q PUnit.unit x
  rw [hl]
  erw [namedBaseCocycle, OrdCocycle.postcompose_readPath]
  change namedBaseReceiver ρ q u hrho j
    (reading w (fun a => QuotientGroup.mk (FreeGroup.of a))
      (presGroup_wordVal_eq_one ep w (mk_genusW _ _ _ _ (namedPres_surface ρ q u)))
      (genClass w (Sum.inr x))) = _
  rw [reading_genClass]
  exact namedBaseReceiver_marked ρ q u hrho j x

/-- Concrete gluing over the prescribed word model. All base relators and
the surface comparison are discharged by the original word relation and
the exact distinguished-name agreement, rather than assumed presentations. -/
theorem exists_namedQuotientReceiver
    φ
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q))
        (PresPos (genusW (namedPres ρ q u) (namedA q) (namedB q) q))
        (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q)) G,
      (∀ x y, c.val (qNew x) (qNew y) = (namedBaseCocycle ρ q u hrho j).val x y) ∧
      c.val
        (qNew (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q
          (gBase q))) (qOldIncl (posQCube (gBase q))) = 1 ∧
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q)),
        c.readPath (mapPath
          (orderCxMap qOldIncl qOldIncl_monotone) p.1) =
          oldSpineReceiver q φ (Pi1.mk p) := by
  apply exists_quotientReceiver q φ _ (namedBaseCocycle ρ q u hrho j)
  intro x
  exact (namedBaseCocycle_marked ρ q u hrho j x).trans (hm x).symm

abbrev namedQuotientPos :=
  Qpos (cmpRel (GenusVertex q))
    (PresPos (genusW (namedPres ρ q u) (namedA q) (namedB q) q))
    (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q)

abbrev namedQuotientBase : namedQuotientPos ρ q u :=
  qNew (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q
    (gBase q))

def namedSpineIntoQuotient :
    PresGroup (namedSpinePresentation q) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (quotientOldBasedInclusion (gBase q)).comp (namedSpineToOldEquiv q).toMonoidHom

/-- A reverse homomorphism on the actual geometric fundamental group, with
its full action on the named spine and on the base proved simultaneously.
This is stronger than agreement merely on distinguished marked generators. -/
theorem exists_namedQuotientReading
    φ
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp
        (pi1Map (orderCxMap (qNew (att := genusAtt (namedPres ρ q u)
          (namedA (α := α) q) (namedB (α := α) q) q)) qNew_monotone)
          (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q
            (gBase q))) =
        (namedBaseCocycle ρ q u hrho j).monodromy
          (genusAtt (namedPres ρ q u) (namedA q) (namedB q) q
            (gBase q)) := by
  obtain ⟨c, hb, he, ho⟩ := exists_namedQuotientReceiver ρ q u hrho j φ hm
  refine ⟨c.monodromy (namedQuotientBase ρ q u), ?_, ?_⟩
  · have h := monodromy_quotientOldBasedInclusion (gBase q) c
      (oldSpineReceiver q φ) he ho
    change ((c.monodromy (namedQuotientBase ρ q u)).comp
      (quotientOldBasedInclusion (gBase q))).comp (namedSpineToOldEquiv q).toMonoidHom = φ
    rw [h]
    apply MonoidHom.ext
    intro z
    change φ ((namedSpineToOldEquiv q).symm ((namedSpineToOldEquiv q) z)) = φ z
    rw [MulEquiv.symm_apply_apply]
  · exact monodromy_quotientBaseInclusion _ c (namedBaseCocycle ρ q u hrho j) hb

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The forward comparison with the actual quotient and its reverse reading. -/

theorem pi1Conj_empty_apply {K : Complex2} a z :
    pi1Conj (show IsPath K.src K.tgt [] a a from rfl) z = z := by
  refine Quotient.inductionOn z ?_
  intro p
  apply Quotient.sound
  simp [conjLoop]

end FiniteChains.Comb

namespace FiniteChains.Comb.OrdCocycle

variable {P : Type} [Preorder P] {G : Type v} [Group G] {H : Type w} [Group H]

theorem monodromy_baseEq (c : OrdCocycle P G) {a b : P} h
    z :
    c.monodromy b (pi1BaseEqEquiv h z) = c.monodromy a z := by
  subst b
  rfl

theorem postcompose_monodromy (c : OrdCocycle P G) (φ : G →* H) a :
    (c.postcompose φ).monodromy a = φ.comp (c.monodromy a) := by
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  exact postcompose_readPath c φ p.1

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis

open RACG Mirror Comb in
variable {V : Type} [DecidableEq V] {A : CommRel V} {X : Type} [Preorder X] {att : NeSpx A →o X} in
theorem quotientOldBasedInclusion_surface s
    (p : Loop (orderCx (NeSpx A)) s) :
    quotientOldBasedInclusion s
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
      pi1Map (orderCxMap qNew qNew_monotone) (att s)
        (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1,
          isPath_mapPath _ p.2⟩) := by
  let z := pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) (att s)
    (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1, isPath_mapPath _ p.2⟩)
  have hpos := isPath_ordPos (qNew_att_le_qOldIncl (att := att) s)
  have hneg := isPath_ordNeg (qNew_att_le_qOldIncl (att := att) s)
  have hnat := htpy_loop_mapPath_le
    (qNew_monotone.comp att.monotone)
    (qOldIncl_monotone.comp posQCube_monotone)
    (fun t => qNew_att_le_qOldIncl t) p.2
  have he : pi1Map (orderCxMap qOldIncl qOldIncl_monotone) (posQCube s)
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
        pi1Conj hneg z := by
    apply Quotient.sound
    change Htpy (orderCx (Qpos A X att)) (qOldIncl (att := att) (posQCube s))
      (qOldIncl (att := att) (posQCube s)) ..
    convert hnat using 1 <;>
      simp [conjLoop, mapPath, surfCx, orderCxMap, List.map_map, Function.comp_def]
    rfl
  have he' := congrArg (pi1Conj hpos) he
  erw [he', pi1Conj_pi1Conj]
  calc
    pi1Conj (hpos.append hneg) z = pi1Conj (isPath_nil' (P := Qpos A X att) (qNew (att s))) z :=
      pi1Conj_congr _ _ (htpy_ordPos_ordNeg (qNew_att_le_qOldIncl s)) z
    _ = z := pi1Conj_empty_apply _ z

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedBasePos :=
  PresPos (genusW (namedPres ρ q u) (namedA q) (namedB q) q)

abbrev namedAtt :=
  genusAtt (namedPres ρ q u) (namedA q) (namedB q) q

theorem namedBasePos_isConnected : IsConnected (orderCx (namedBasePos ρ q u)) :=
  genusW_isConnected (namedPres ρ q u) (namedA q) (namedB q) q

def namedBaseAlpha :=
  (pi1BaseEqEquiv (genusAtt_base (namedPres ρ q u)
    (namedA q) (namedB q) q).symm).toMonoidHom.comp
      (alphaHomW (namedPres ρ q u)
        (genusW (namedPres ρ q u) (namedA q) (namedB q) q)
        (mk_genusW _ _ _ _ (namedPres_surface ρ q u)))

def namedBaseIntoQuotient :=
  (pi1Map (orderCxMap (qNew (att := namedAtt ρ q u)) qNew_monotone)
    (namedAtt ρ q u (gBase q))).comp (namedBaseAlpha ρ q u)

def sourceIntoNamedQuotient :=
  (namedBaseIntoQuotient ρ q u).comp
    (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho)

theorem namedBaseAlpha_marked x :
    namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk ⟨mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
        (gSig q (x.1.val, x.2)),
        isPath_mapPath _ (isPath_gSig q (x.1.val, x.2))⟩ := by
  let w := genusW (namedPres ρ q u) (namedA q) (namedB q) q
  let p : Loop (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q)) :=
    ⟨genLoop w (Sum.inr x), by
      erw [show namedAtt ρ q u (gBase q) = ptBase w from genusAtt_base ..]
      exact isPath_genLoop w (Sum.inr x)⟩
  have hp : namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk p := pi1BaseEqEquiv_mk _ ⟨genLoop w (Sum.inr x), isPath_genLoop w (Sum.inr x)⟩ p rfl
  erw [hp]
  apply Quotient.sound
  have hh := genus_hread (namedPres ρ q u) (namedA q)
    (namedB q) q PUnit.unit (x.1.val, x.2)
  simp only [List.nil_append, revPath_nil, List.append_nil] at hh
  have hl : genusLw (namedA (α := α) q) (namedB (α := α) q) q
      PUnit.unit.{1} (x.1.val, x.2) = [(Sum.inr x, true)] := namedLw_eq q PUnit.unit x
  erw [hl] at hh
  change Htpy (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q))
    (namedAtt ρ q u (gBase q)) (genLoop w (Sum.inr x))
    (mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
      (gSig q (x.1.val, x.2)))
  simpa [namedAtt, genusAtt_base, wordLoop, letterLoop] using hh.symm

theorem namedSpineIntoQuotient_marked x :
    namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (u x)) := by
  change quotientOldBasedInclusion (gBase q)
    (namedSpineToOldEquiv q (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) = _
  erw [namedSpineToOld_marked, spineMarkedLoop_toOld_class,
    quotientOldBasedInclusion_surface (att := namedAtt ρ q u) (gBase q)
      ⟨gSig q (x.1.val, x.2), isPath_gSig q (x.1.val, x.2)⟩]
  erw [← namedBaseAlpha_marked]
  exact congrArg (namedBaseIntoQuotient ρ q u) (SurfaceWordExpansion.name_eq_word ρ u (finitePairs q) x)

theorem namedBaseCocycle_alpha {G : Type} [Group G] (j : PresGroup ρ →* G)
    z :
    (namedBaseCocycle ρ q u hrho j).monodromy (namedAtt ρ q u (gBase q))
      (namedBaseAlpha ρ q u z) = namedBaseReceiver ρ q u hrho j z := by
  simp [namedBaseAlpha, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, OrdCocycle.monodromy_baseEq, namedBaseCocycle, OrdCocycle.postcompose_monodromy, presGroupCocycle_monodromy, readingPresW_alphaHomW]

/-- The reverse receiver constructed on Q is a left inverse on the whole
source presentation group, not just on its chosen generators. -/
theorem exists_namedQuotientReading_both {G : Type} [Group G]
    j φ
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp (sourceIntoNamedQuotient ρ q u hrho) = j := by
  obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading ρ q u hrho j φ hm
  refine ⟨ψ, ho, ?_⟩
  apply MonoidHom.ext
  intro z
  have hh := DFunLike.congr_fun hb
    (namedBaseAlpha ρ q u (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z))
  change ψ (sourceIntoNamedQuotient ρ q u hrho z) = j z
  erw [show ψ (sourceIntoNamedQuotient ρ q u hrho z) =
    (namedBaseCocycle ρ q u hrho j).monodromy (namedAtt ρ q u (gBase q))
      (namedBaseAlpha ρ q u (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z))
      from hh]
  erw [namedBaseCocycle_alpha]
  change j (SurfaceWordExpansion.elimination ρ u (finitePairs q) hrho
    (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho z)) = j z
  erw [SurfaceWordExpansion.elimination_inclusion]

section
variable {H : Type} [Group H] (j : PresGroup ρ →* H)
  (φ : PresGroup (namedSpinePresentation q) →* H)
  (hm : ∀ x : Fin q × Bool,
    φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x)))

def finiteSpineComparisonFree :=
  FreeGroup.lift (Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    fun z => φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z))))

theorem finiteSpineComparisonFree_old w :
    finiteSpineComparisonFree ρ q j φ (FreeGroup.map Sum.inl w) =
      j (QuotientGroup.mk w) := by
  have h : (finiteSpineComparisonFree ρ q j φ).comp (FreeGroup.map Sum.inl) =
      j.comp (QuotientGroup.mk' (relSub ρ)) := by
    apply FreeGroup.ext_hom
    simp [finiteSpineComparisonFree]
  exact DFunLike.congr_fun h w

include hm in
theorem finiteSpineComparisonFree_substitution s :
    ((finiteSpineComparisonFree ρ q j φ).comp
      (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s)).comp
      (FreeGroup.map Sum.swap) = φ.comp (QuotientGroup.mk' (relSub (namedSpinePresentation q))) := by
  apply FreeGroup.ext_hom
  rintro (z | x)
  · simp [finiteSpineComparisonFree]
  · simpa [MonoidHom.comp_apply, FreeGroup.map.of, Sum.swap_inr, blockSubst_of_inl, finiteSpineComparisonFree_old] using (hm x).symm

def finiteSpineComparisonMaps :
    BlockMaps ρ (finiteSpineWordBlock q u) j where
  b _ := finiteSpineComparisonFree ρ q j φ
  mark _ a := by simp [finiteSpineComparisonFree]
  rel s m := by
    have h := DFunLike.congr_fun
      (finiteSpineComparisonFree_substitution ρ q u j φ hm s) (namedSpinePresentation q m)
    change finiteSpineComparisonFree ρ q j φ
      (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s
        (FreeGroup.map Sum.swap (namedSpinePresentation q m))) = 1
    simp only [MonoidHom.comp_apply] at h
    erw [h]
    have hz : (QuotientGroup.mk (namedSpinePresentation q m) :
        PresGroup (namedSpinePresentation q)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩)
    simp [hz, map_one]

end

def finiteSpineToQuotient :
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (finiteSpineComparisonMaps ρ q u (sourceIntoNamedQuotient ρ q u hrho)
    (namedSpineIntoQuotient ρ q u) (namedSpineIntoQuotient_marked ρ q u hrho)).psi

def singleSpineNamedReceiver :=
  familySpineHom ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit

theorem singleSpineNamedReceiver_marked x :
    singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
        (QuotientGroup.mk (u x)) := familySpineHom_marked ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit x

theorem singleSpineNamedReceiver_internal z :
    singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) =
      QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩)) := rfl

theorem finiteSpineToQuotient_source :
    (finiteSpineToQuotient ρ q u hrho).comp
      (substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)) =
        sourceIntoNamedQuotient ρ q u hrho :=
  BlockMaps.psi_comp_substHomF _ (finiteSpineWordBlock_filled ρ q u hrho)

theorem finiteSpineToQuotient_internal z :
    finiteSpineToQuotient ρ q u hrho
      (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩))) =
      namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) := by
  simp [finiteSpineToQuotient, BlockMaps.psi_mk, FreeGroup.lift_apply_of, BlockMaps.gen_inr, finiteSpineComparisonMaps, finiteSpineComparisonFree, Sum.elim_inr]

/-- The same forward comparison transports the entire block receiver,
including its internal generators, to the genuine geometric block map. -/
theorem finiteSpineToQuotient_spine :
    (finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u) =
      namedSpineIntoQuotient ρ q u := by
  have h : ((finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u)).comp
      (QuotientGroup.mk' (relSub (namedSpinePresentation q))) =
      (namedSpineIntoQuotient ρ q u).comp
        (QuotientGroup.mk' (relSub (namedSpinePresentation q))) := by
    apply FreeGroup.ext_hom
    rintro (z | x)
    · change finiteSpineToQuotient ρ q u hrho
        (singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))) = _
      erw [singleSpineNamedReceiver_internal, finiteSpineToQuotient_internal]
      rfl
    · change finiteSpineToQuotient ρ q u hrho
        (singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x)))) = _
      erw [singleSpineNamedReceiver_marked ρ q u hrho]
      have hs := DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
        (QuotientGroup.mk (u x))
      exact hs.trans (namedSpineIntoQuotient_marked ρ q u hrho x).symm
  apply MonoidHom.ext
  intro z
  refine QuotientGroup.induction_on z ?_
  intro w
  exact DFunLike.congr_fun h w

/-- The actual single substituted group has a left inverse to its geometric
comparison. In particular no extra injectivity premise is needed for the map
used to transport the full group-ring coefficients into the universal cover. -/
theorem finiteSpineToQuotient_has_leftInverse :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →*
        PresGroup (substPresF ρ (finiteSpineWordBlock q u)),
      ψ.comp (finiteSpineToQuotient ρ q u hrho) = MonoidHom.id _ := by
  let j := substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
  let φ := singleSpineNamedReceiver ρ q u
  obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading_both ρ q u hrho j φ
    (singleSpineNamedReceiver_marked ρ q u hrho)
  refine ⟨ψ, ?_⟩
  have hfree : ((ψ.comp (finiteSpineToQuotient ρ q u hrho)).comp
      (QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))))) =
      QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))) := by
    apply FreeGroup.ext_hom
    rintro (a | ⟨s, z⟩)
    · have hs := DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
        (QuotientGroup.mk (FreeGroup.of a))
      change ψ (finiteSpineToQuotient ρ q u hrho
        (j (QuotientGroup.mk (FreeGroup.of a)))) = j (QuotientGroup.mk (FreeGroup.of a))
      erw [show finiteSpineToQuotient ρ q u hrho
        (j (QuotientGroup.mk (FreeGroup.of a))) =
        sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (FreeGroup.of a)) from hs]
      exact DFunLike.congr_fun hb (QuotientGroup.mk (FreeGroup.of a))
    · cases s
      change ψ (finiteSpineToQuotient ρ q u hrho
        (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩)))) = _
      erw [finiteSpineToQuotient_internal]
      change ψ (namedSpineIntoQuotient ρ q u
        (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))) =
          QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩))
      calc
        _ = φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) :=
          DFunLike.congr_fun ho _
        _ = _ := singleSpineNamedReceiver_internal ρ q u z
  apply MonoidHom.ext
  intro z
  refine QuotientGroup.induction_on z ?_
  intro w
  exact DFunLike.congr_fun hfree w

def finiteSpineCoefficientMap :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineToQuotient ρ q u hrho)

/-- A polygon multiple found in the geometric group ring reflects back to
the original substituted group ring. The proved reverse group homomorphism
supplies the coefficient retraction; no flatness of coinvariants is assumed. -/
theorem finiteSpineCoefficientMap_reflect_multiple {I : Type}
    (β γ : I → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    w
    (hβ : ∀ i, finiteSpineCoefficientMap ρ q u hrho (β i) =
      w * finiteSpineCoefficientMap ρ q u hrho (γ i)) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ i, β i = a * γ i := by
  obtain ⟨ψ, hψ⟩ := finiteSpineToQuotient_has_leftInverse ρ q u hrho
  let r := MonoidAlgebra.mapDomainRingHom ℤ ψ
  have hr : ∀ z, r (finiteSpineCoefficientMap ρ q u hrho z) = z := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g n =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain ψ
        (Finsupp.mapDomain (finiteSpineToQuotient ρ q u hrho) (Finsupp.single g n)) = _
      erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hg := DFunLike.congr_fun hψ g
      change ψ (finiteSpineToQuotient ρ q u hrho g) = g at hg
      erw [hg]
      rfl
  refine ⟨r w, ?_⟩
  intro i
  have h := congrArg r (hβ i)
  erw [hr, map_mul, hr] at h
  exact h

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {K Y Z : Complex2}

/-! The received spine cover mapped to the actual named quotient. -/

theorem pi1Map_comp_apply f (g : Hom Y Z) (a : K.V)
    z :
    pi1Map (g.comp f) a z = pi1Map g (f.onV a) (pi1Map f a z) := by
  refine Quotient.inductionOn z ?_
  intro p
  apply congrArg Pi1.mk <;> simp_all [mapPath, Hom.comp, List.map_map, Function.comp_def]

theorem pi1Map_baseEq_apply (f : Hom K Y) {a b : K.V} h
    z :
    pi1Map f b (pi1BaseEqEquiv h z) =
      pi1BaseEqEquiv (congrArg f.onV h) (pi1Map f a z) := by
  subst b
  rfl

theorem pi1Conj_baseEq_end {a b c : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a c) h
    (hp' : IsPath K.src K.tgt p a b) z :
    pi1Conj hp (pi1BaseEqEquiv h z) = pi1Conj hp' z := by
  subst c
  rfl

theorem pi1Conj_reverse_cancel {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) z :
    pi1Conj (isPath_revPath hp) (pi1Conj hp z) = z := by
  erw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ (show IsPath K.src K.tgt [] b b from rfl)
    (htpy_revPath_append hp) z).trans
    (pi1Conj_empty_apply b z)

theorem pi1Conj_cancel_reverse {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) z :
    pi1Conj hp (pi1Conj (isPath_revPath hp) z) = z := by
  erw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ (show IsPath K.src K.tgt [] a a from rfl)
    (htpy_append_revPath hp) z).trans
    (pi1Conj_empty_apply a z)

theorem chain1_comp_apply f (g : Hom Y Z) (c : K.E →₀ ℤ) :
    chain1 (g.comp f) c = chain1 g (chain1 f c) := by
  change Finsupp.mapDomain (g.onE ∘ f.onE) c =
    Finsupp.mapDomain g.onE (Finsupp.mapDomain f.onE c)
  erw [Finsupp.mapDomain_comp]

theorem chain2_comp_apply f (g : Hom Y Z) (c : K.F →₀ ℤ) :
    chain2 (g.comp f) c = chain2 g (chain2 f c) := by
  change Finsupp.mapDomain (g.onF ∘ f.onF) c =
    Finsupp.mapDomain g.onF (Finsupp.mapDomain f.onF c)
  erw [Finsupp.mapDomain_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable (q : ℕ) [NeZero q]

def markedSpineToOld :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

theorem markedSpineToOld_root :
    (markedSpineToOld q).onV (markedSpineTree q).root = posQCube (gBase q) := by
  erw [markedSpineTree_root]
  rfl

/-- Naming the marked words does not change the geometric map from the
tree presentation of the connected spine. This identity holds on every word. -/
theorem namedSpineToOld_inclusion z :
    namedSpineToOldEquiv q
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
    pi1BaseEqEquiv (markedSpineToOld_root q)
      (pi1Map (markedSpineToOld q) (markedSpineTree q).root
        (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  have hnamed : (namedSpinePi1Equiv q).symm
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
      SpanningTree.presToPi1 (markedSpineTree q) z := by
    change (spinePresentationPi1Equiv q).symm
      ((namedSpineGroupEquiv q).symm ((namedSpineGroupEquiv q) z)) = _
    erw [MulEquiv.symm_apply_apply]
    rfl
  change pi1Map (genusSpineToOld q) (spineBase q)
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (pi1BaseEqEquiv (markedSpineTree_root q)
        ((namedSpinePi1Equiv q).symm
          (NamedPresentation.inclusion (spinePresentation q)
            (spinePresentationMarkedWord q) z)))) = _
  erw [hnamed]
  erw [← pi1Map_comp_apply (componentIncl (genusSpineCx q) (spineBase q))
    (genusSpineToOld q) (markedSpineBase q)]
  exact pi1Map_baseEq_apply (markedSpineToOld q) (markedSpineTree_root q) _

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def markedSpineToNamedQuotient :=
  (orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone).comp
    (markedSpineToOld q)

theorem markedSpineToNamedQuotient_root :
    (markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root =
      qOldIncl (att := namedAtt ρ q u) (posQCube (gBase q)) :=
  congrArg qOldIncl (markedSpineToOld_root q)

def spineQuotientCylinderPath :=
  [ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q))]

theorem spineQuotientCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u)
      ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) := by
  erw [markedSpineToNamedQuotient_root]
  solve_by_elim

/-- The geometric map on all spine words, with the actual cylinder path
accounting for the two different base vertices. -/
theorem namedSpineIntoQuotient_inclusion z :
    namedSpineIntoQuotient ρ q u
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
      pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
        (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root
          (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  change pi1Conj (isPath_ordPos
      (qNew_att_le_qOldIncl (gBase q)))
    (pi1Map (orderCxMap qOldIncl qOldIncl_monotone)
      (posQCube (gBase q))
      (namedSpineToOldEquiv q
        (NamedPresentation.inclusion (spinePresentation q)
          (spinePresentationMarkedWord q) z))) = _
  erw [namedSpineToOld_inclusion, pi1Map_baseEq_apply]
  erw [pi1Conj_baseEq_end]
  erw [← pi1Map_comp_apply]
  rfl

abbrev singleReceivedSpineCover :=
  receivedSpineCover ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit

/-- The proved faithful comparison expressed at the old spine base vertex. -/
def finiteSpineOldRootReceiver :=
  (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))).comp
    (finiteSpineToQuotient ρ q u hrho)

theorem finiteSpineOldRootReceiver_compatible :
    (finiteSpineOldRootReceiver q ρ u hrho).comp
      (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit) =
      (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by
  apply MonoidHom.ext
  intro z
  change pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))
    (finiteSpineToQuotient ρ q u hrho
      (singleSpineNamedReceiver ρ q u
        (NamedPresentation.inclusion (spinePresentation q)
          (spinePresentationMarkedWord q) z))) = _
  have h := DFunLike.congr_fun (finiteSpineToQuotient_spine ρ q u hrho)
    (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)
  erw [show finiteSpineToQuotient ρ q u hrho
      (singleSpineNamedReceiver ρ q u
        (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)) =
      namedSpineIntoQuotient ρ q u
        (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z)
      from h]
  erw [namedSpineIntoQuotient_inclusion, pi1Conj_reverse_cancel]
  rfl

/-- A genuine cellular comparison, with compatibility now proved from the
actual substituted presentation instead of required as an extra hypothesis. -/
def receivedSpineToQuotientOldRoot :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)
    (finiteSpineOldRootReceiver q ρ u hrho)
    (finiteSpineOldRootReceiver_compatible q ρ u hrho)

/-- The comparison now lands at the base vertex used by the old/star
relative filling theorem. The change of base is the actual cylinder path. -/
def receivedSpineToQuotient :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (receivedSpineToQuotientOldRoot q ρ u hrho)

/-- Exact geometric marked boundary, retaining every coefficient of the
actual single-block ring. Only the B2 coordinate equation is assumed. -/
theorem receivedSpineToQuotient_relative_boundary
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (chain2 (receivedSpineToQuotient q ρ u hrho)
      (receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit β)) =
      chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
        (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
          (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
          (treeMarkedSpineLoop q)
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i))) := by
  erw [receivedSpineToQuotient, chain2_comp_apply, bdry2_chain2]
  apply congrArg (chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)))
  apply ReceivedTree.comparison_relative_boundary
    (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (receivedSpineWordReceiver ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit)
    (finiteSpineOldRootReceiver q ρ u hrho)
    (finiteSpineOldRootReceiver_compatible q ρ u hrho)
    (treeMarkedSpineLoop q) (fun i => β (Sum.inr i))
    (receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit β)
  intro z
  let βF := β
  have hz0 := receivedSpineFaceChain_relative_boundary ρ (fun _ : PUnit => q)
    (fun _ => u) PUnit.unit βF
  have hz := hz0 (by
      intro t
      with_reducible
        convert hβ t using 1
        congr
      all_goals first
        | exact Subsingleton.elim ..
        | (funext m
           with_reducible congr 2
           all_goals first | exact Subsingleton.elim .. | rfl)) z
  refine hz.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg fun x => βF (Sum.inr i) * x
  exact (receivedSpineWordReceiver_coeff ρ (fun _ : PUnit => q)
    (fun _ => u) PUnit.unit (fox z (spinePresentationMarkedWord q i))).symm

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {K Y : Complex2}

/-! The actual old-cell correction from spine markings to attaching-surface
markings. -/

theorem univLift_pathChain a (f : Hom K Y) v
    {p : List (K.E × Bool)} {b : K.V}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 (univLift K f a) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) := by
  change Finsupp.mapDomain (univLift K f a).onE (pathChain _) = _
  erw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_univLiftV a f p v b hp).symm

theorem uCoverPathTransport_pathChain {a b : K.V} {c : List (K.E × Bool)}
    (hc : IsPath K.src K.tgt c a b) v
    {p : List (K.E × Bool)} {d : K.V}
    (hp : IsPath K.src K.tgt p (endV v) d) :
    chain1 (uCoverPathTransport hc) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p ((uCoverPathTransport hc).onV v)) := by
  change Finsupp.mapDomain (uCoverPathTransport hc).onE (pathChain _) = _
  erw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_pathTransportV hc p v d hp).symm

theorem univDeck_pathChain a g v
    {p : List (K.E × Bool)} {b : K.V}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 ((univDeck K a).cellHom g) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p (deckV g v)) := by
  change Finsupp.mapDomain ((univDeck K a).cellHom g).onE (pathChain (uLiftPath p v)) = _
  erw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_deckV g p v b hp).symm

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable (q : ℕ) [NeZero q]

abbrev spineOldBase := posQCube (gBase q)

abbrev spineOldCx := orderCx (QOld (cmpRel (GenusVertex q)))

def spineOldMarking i :=
  mapPath (genusSpineToOld q) (spineMarkedLoop q i).1

def surfaceOldMarking (i : Fin q × Bool) :=
  mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (i.1.val, i.2))

theorem spineOldMarking_isPath i :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath (genusSpineToOld q) (spineMarkedLoop q i).2

theorem surfaceOldMarking_isPath i :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath (surfCx _) (isPath_gSig q (i.1.val, i.2))

theorem exists_spineOldMarkingCorrection i :
    ∃ d : (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ,
      Comb.bdry2 _ d =
        pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
          pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) := (htpy_uLiftPath
    (spineOldMarking_isPath q i) (spineMarkedLoop_toOld_htpy q i)).exists_boundary

def spineOldMarkingCorrection i :=
  Classical.choose (exists_spineOldMarkingCorrection q i)

theorem spineOldMarkingCorrection_boundary i :
    Comb.bdry2 _ (spineOldMarkingCorrection q i) =
      pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
        pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) :=
  Classical.choose_spec (exists_spineOldMarkingCorrection q i)

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def oldIntoNamedQuotient :=
  orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone

theorem oldCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u) ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) :=
  isPath_ordPos (qNew_att_le_qOldIncl (gBase q))

def quotientCylinderVertex :
    UV (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  UV.mk ⟨spineQuotientCylinderPath q ρ u, by
    solve_by_elim⟩

theorem quotientCylinderVertex_end :
    endV (quotientCylinderVertex q ρ u) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) :=
  endpt_eq_of_isPath (oldCylinderPath_isPath q ρ u)

/-- Every face of this lift is an actual old face of the quotient. -/
def oldCoverToNamedQuotient :=
  (uCoverPathTransport (oldCylinderPath_isPath q ρ u)).comp
    (univLift (spineOldCx q) (oldIntoNamedQuotient q ρ u) (spineOldBase q))

theorem oldCoverToNamedQuotient_pathChain
    {p : List ((spineOldCx q).E × Bool)} b
    (hp : IsPath (spineOldCx q).src (spineOldCx q).tgt p (spineOldBase q) b) :
    chain1 (oldCoverToNamedQuotient q ρ u)
      (pathChain (uLiftPath p (UV.base (spineOldCx q) (spineOldBase q)))) =
      pathChain (uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) p)
        (quotientCylinderVertex q ρ u)) := by
  erw [oldCoverToNamedQuotient, chain1_comp_apply, univLift_pathChain _ _ _ hp]
  erw [uCoverPathTransport_pathChain _ _ (isPath_mapPath (oldIntoNamedQuotient q ρ u) hp)]
  congr 2

theorem receivedSpineToQuotient_root
    g :
    (receivedSpineToQuotient q ρ u hrho).onV (g, (markedSpineTree q).root) =
      deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u) := by
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (deckV (finiteSpineOldRootReceiver q ρ u hrho g)
      (SpanningTree.mappedTreeReference (markedSpineTree q)
        (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root)) = _
  simp only [SpanningTree.mappedTreeReference, SpanningTree.treePath_root,
    mapPath, List.map_nil, extendList_nil]
  erw [uCoverPathTransport_deckV, uCoverPathTransport_base]
  change deckV (pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
    (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))
      (finiteSpineToQuotient ρ q u hrho g))) (quotientCylinderVertex q ρ u) = _
  erw [pi1Conj_cancel_reverse]

def quotientMarkingCorrection
    g i :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
    (finiteSpineToQuotient ρ q u hrho g)
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

/-- The correction is lifted in the old subcomplex before translation;
its boundary changes exactly the two chosen marking paths. -/
theorem quotientMarkingCorrection_boundary
    g i :
    Comb.bdry2 _ (quotientMarkingCorrection q ρ u hrho g i) =
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) -
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) := by
  erw [quotientMarkingCorrection, DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  erw [oldCoverToNamedQuotient_pathChain q ρ u _ (spineOldMarking_isPath q i),
    oldCoverToNamedQuotient_pathChain q ρ u _ (surfaceOldMarking_isPath q i)]
  have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt
      (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i))
      (endV (quotientCylinderVertex q ρ u))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
    erw [quotientCylinderVertex_end]
    exact isPath_mapPath _ (spineOldMarking_isPath q i)
  have hs : IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt
      (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
      (endV (quotientCylinderVertex q ρ u))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
    erw [quotientCylinderVertex_end]
    exact isPath_mapPath _ (surfaceOldMarking_isPath q i)
  erw [univDeck_pathChain _ _ _ hp, univDeck_pathChain _ _ _ hs]

def quotientMarkingCorrections :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => quotientMarkingCorrection q ρ u hrho x.1 x.2

def quotientSpineMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u)))

def quotientSurfaceMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u)))

theorem quotientMarkingCorrections_boundary
    c :
    Comb.bdry2 _ (quotientMarkingCorrections q ρ u hrho c) =
      quotientSpineMarkingChains q ρ u hrho c - quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, hc, hd, map_add, map_add]
      abel
  | single x n =>
      simp [quotientMarkingCorrections, quotientSpineMarkingChains, quotientSurfaceMarkingChains, Finsupp.linearCombination_single, map_smul, quotientMarkingCorrection_boundary, smul_sub]

theorem markedSpineToNamedQuotient_marking_path i :
    mapPath (markedSpineToNamedQuotient q ρ u) (treeMarkedSpineLoop q i).1 =
      mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i) := by
  change mapPath ((oldIntoNamedQuotient q ρ u).comp
      ((genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))))
    (markedSpineLoop q i).1 = _
  erw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  rfl

/-- The abstractly indexed marked chain map agrees exactly with the actual
translated lifted marking paths at the cylinder endpoint. -/
theorem quotientSpineMarkingChains_eq
    c :
    chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
      (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
        (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
        (treeMarkedSpineLoop q) c) = quotientSpineMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => erw [map_add, map_add, hc, hd, map_add]
  | single x n =>
      obtain ⟨g, i⟩ := x
      erw [ReceivedTree.geometricMarkedChainMap, Finsupp.linearCombination_single,
        map_smul, quotientSpineMarkingChains, Finsupp.linearCombination_single]
      apply congrArg (fun z => n • z)
      have hp : IsPath (orderCx (namedQuotientPos ρ q u)).src
          (orderCx (namedQuotientPos ρ q u)).tgt
          (mapPath (markedSpineToNamedQuotient q ρ u) (treeMarkedSpineLoop q i).1)
          (endV (ReceivedTree.receiverVertex (markedSpineTree q)
            (markedSpineToNamedQuotient q ρ u)
            (finiteSpineOldRootReceiver q ρ u hrho) g (markedSpineTree q).root))
          ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) := by
        erw [ReceivedTree.receiverVertex_end]
        exact isPath_mapPath _ (treeMarkedSpineLoop q i).2
      erw [uCoverPathTransport_pathChain _ _ hp, markedSpineToNamedQuotient_marking_path]
      change pathChain (uLiftPath _
        ((receivedSpineToQuotient q ρ u hrho).onV (g, (markedSpineTree q).root))) = _
      erw [receivedSpineToQuotient_root]

def quotientCorrectedRelativeChain
    β :=
  chain2 (receivedSpineToQuotient q ρ u hrho)
    (receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit β) -
      quotientMarkingCorrections q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i))

/-- Starting with the actual B2 coordinate equation now gives an actual
old two-chain whose boundary lies on the attaching surface with exactly the
original marked coefficients. No absolute-cycle assumption is added. -/
theorem quotientCorrectedRelativeChain_boundary
    β
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 _ (quotientCorrectedRelativeChain q ρ u hrho β) =
      quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) := by
  simp_all [quotientCorrectedRelativeChain, receivedSpineToQuotient_relative_boundary, quotientSpineMarkingChains_eq, quotientMarkingCorrections_boundary]

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The genuine surface cover under the lifted attaching locus of the named
quotient. -/

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] in
/-- The normalized one-chain map of a monotone map between different posets. -/
def normalizedChain1To (f : P → Q) hf :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

end FiniteChains.Comb

namespace FiniteChains.Davis

open RACG Mirror Comb
variable {P X : Type u} [PartialOrder P] [DecidableEq P] [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-- The cover of the original cell poset retains actual universal-cover sheets. -/
abbrev AttachingSurfaceCover := PosetCoverPullback
  (uOrderEnd (a := a))
  fun p : P => qNew (g p)

abbrev attachingSurfaceProjection : AttachingSurfaceCover g a → P :=
  posetPullbackProjection _ _

include hc in
theorem attachingSurfaceProjection_isPosetCover :
    IsPosetCover (attachingSurfaceProjection g a) :=
  (uOrderEnd_isPosetCover hc).pullback _ (qNew_monotone.comp g.monotone)

theorem qAttachingCoverEnd_monotone :
    Monotone (qAttachingCoverEnd a) := fun p r hpr => qPositiveOldOrderIso.monotone (show (⟨uOrderEnd p.1, p.2⟩ : QPositiveOld) ≤ ⟨uOrderEnd r.1, r.2⟩ from uOrderEnd_monotone hpr)

theorem qAttachingCoverEnd_oldPoint p :
    qOldIncl (posQCube (qAttachingCoverEnd a p)) = uOrderEnd p.1 := congrArg Subtype.val
    (qPositiveOldOrderIso.symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

theorem attachingSurface_lower_comparison p :
    qNew (nerveAtt g (qAttachingCoverEnd a p)) ≤ uOrderEnd p.1 := by
  erw [← qAttachingCoverEnd_oldPoint]
  exact qNew_att_le_qOldIncl (qAttachingCoverEnd a p)

/-- Move to the actual lower base lift in the same universal-cover sheet. -/
def attachingSurfaceLowerLift p :=
  (uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p => qNew (nerveAtt g (qAttachingCoverEnd a p)))
    (attachingSurface_lower_comparison g a) p

theorem attachingSurfaceLowerLift_spec p :
    attachingSurfaceLowerLift g a hc p ≤ p.1 ∧
      uOrderEnd (attachingSurfaceLowerLift g a hc p) =
        qNew (nerveAtt g (qAttachingCoverEnd a p)) :=
  (uOrderEnd_isPosetCover hc).lowerMapLift_spec _ _ _ p

theorem attachingSurfaceLowerLift_monotone :
    Monotone (attachingSurfaceLowerLift g a hc) :=
  (uOrderEnd_isPosetCover hc).lowerMapLift_monotone
    Subtype.val
    (fun p => qNew (nerveAtt g (qAttachingCoverEnd a p)))
    (fun _ _ h => h)
    (qNew_monotone.comp ((nerveAtt g).monotone.comp (qAttachingCoverEnd_monotone g a)))
    (attachingSurface_lower_comparison g a)

/-- The actual lifted last-vertex map from the subdivided attaching locus. -/
def attachingToSurfaceCover (p : QLiftedAttaching a) : AttachingSurfaceCover g a :=
  ⟨(attachingSurfaceLowerLift g a hc p, chainMax (qAttachingCoverEnd a p)),
    (attachingSurfaceLowerLift_spec g a hc p).2⟩

theorem attachingToSurfaceCover_monotone :
    Monotone (attachingToSurfaceCover g a hc) := fun p r hpr => ⟨attachingSurfaceLowerLift_monotone g a hc hpr,
    chainMax_monotone (qAttachingCoverEnd_monotone g a hpr)⟩

def attachingSurfaceChain1 :=
  normalizedChain1To (attachingToSurfaceCover g a hc)
    (attachingToSurfaceCover_monotone g a hc)

/-- The barycentric pullback cover, before applying its last-vertex map. -/
abbrev AttachingSurfaceSubdivision := PosetCoverPullback
  (uOrderEnd (a := a))
  fun σ : NeSpx (cmpRel P) => qNew (nerveAtt g σ)

theorem surfaceSubdivision_upper_comparison (p : AttachingSurfaceSubdivision g a) :
    uOrderEnd p.1.1 ≤ qOldIncl (posQCube p.1.2) := by
  erw [p.2]
  exact qNew_att_le_qOldIncl p.1.2

/-- The inverse cover comparison is an actual upper interval lift in the
same sheet, rather than a selected homotopy equivalence of presentations. -/
def surfaceSubdivisionUpperLift (p : AttachingSurfaceSubdivision g a) :=
  (uOrderEnd_isPosetCover hc).upperMapLift (fun p => p.1.1)
    (fun p => qOldIncl (posQCube p.1.2))
    (surfaceSubdivision_upper_comparison g a) p

theorem surfaceSubdivisionUpperLift_spec p :
    p.1.1 ≤ surfaceSubdivisionUpperLift g a hc p ∧
      uOrderEnd (surfaceSubdivisionUpperLift g a hc p) =
        qOldIncl (posQCube p.1.2) :=
  (uOrderEnd_isPosetCover hc).upperMapLift_spec
    (fun p : AttachingSurfaceSubdivision g a => p.1.1)
    (fun p => qOldIncl (posQCube p.1.2))
    (surfaceSubdivision_upper_comparison g a) p

theorem surfaceSubdivisionUpperLift_monotone :
    Monotone (surfaceSubdivisionUpperLift g a hc) := by
  apply (uOrderEnd_isPosetCover hc).upperMapLift_monotone
    (fun p : AttachingSurfaceSubdivision g a => p.1.1)
    (fun p => qOldIncl (posQCube p.1.2))
    ?_ ?_ (surfaceSubdivision_upper_comparison g a)
  · exact fun _ _ h => h.1
  · intro p r hpr
    exact qOldIncl_monotone (show posQCube p.1.2 ≤ posQCube r.1.2 from
      ⟨hpr.2, fun _ _ => rfl⟩)

def surfaceSubdivisionToAttaching (p : AttachingSurfaceSubdivision g a) :
    QLiftedAttaching a :=
  ⟨surfaceSubdivisionUpperLift g a hc p, by
    erw [(surfaceSubdivisionUpperLift_spec g a hc p).2]
    exact ⟨trivial, rfl⟩⟩

theorem surfaceSubdivisionToAttaching_monotone :
    Monotone (surfaceSubdivisionToAttaching g a hc) :=
  surfaceSubdivisionUpperLift_monotone g a hc

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

def namedSurfaceLabel :=
  gHom (w := genusW (namedPres ρ q u)
      (namedA (α := α) q) (namedB (α := α) q) q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM (namedA q) (namedB q) q)
    (genus_hvlab (namedA q) (namedB q) q)
    (genus_helb (namedA q) (namedB q) q) (gc q)

theorem namedQuotientPos_isConnected : IsConnected (orderCx (namedQuotientPos ρ q u)) := by
  letI : Nonempty (namedBasePos ρ q u) := ⟨namedAtt ρ q u (gBase q)⟩
  exact qpos_isConnected_of_zpos (zpos_isConnected (namedBasePos_isConnected ρ q u))

abbrev NamedSurfaceCover :=
  AttachingSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

abbrev namedSurfaceProjection :=
  attachingSurfaceProjection (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

theorem namedSurfaceProjection_isPosetCover : IsPosetCover (namedSurfaceProjection ρ q u) :=
  attachingSurfaceProjection_isPosetCover (namedSurfaceLabel ρ q u)
    (namedQuotientBase ρ q u) (namedQuotientPos_isConnected ρ q u)

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis

open RACG Mirror Comb
variable {P X : Type u} [PartialOrder P] [DecidableEq P] [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-! Reverse comparison for the actual lifted attaching surface. -/

/-- Lift an actual simplex in the surface cover to its barycentric pullback.
The top vertex fixes the sheet and all other vertices remain in that sheet. -/
def surfaceBarycentricToSubdivision
    (σ : NeSpx (cmpRel (AttachingSurfaceCover g a))) : AttachingSurfaceSubdivision g a :=
  ⟨((chainMax σ).1.1,
      barycentricMap (attachingSurfaceProjection g a) (posetPullbackProjection_monotone ..) σ), by
    change uOrderEnd (chainMax σ).1.1 =
      qNew (g (chainMax
        (barycentricMap (attachingSurfaceProjection g a)
          (posetPullbackProjection_monotone ..) σ)))
    erw [chainMax_barycentricMap]
    exact (chainMax σ).2⟩

theorem surfaceBarycentricToSubdivision_monotone :
    Monotone (surfaceBarycentricToSubdivision g a) := fun σ τ h => ⟨(chainMax_monotone h).1,
    barycentricMap_monotone _ (posetPullbackProjection_monotone _ _) h⟩

def surfaceBarycentricReverse :=
  (surfaceSubdivisionToAttaching g a hc) ∘ (surfaceBarycentricToSubdivision g a)

theorem surfaceBarycentricReverse_monotone : Monotone (surfaceBarycentricReverse g a hc) :=
  (surfaceSubdivisionToAttaching_monotone g a hc).comp
    (surfaceBarycentricToSubdivision_monotone g a)

/-- The reverse subdivision of the last-vertex image is carried by the
original top simplex, inside the OLD attaching cover itself. -/
theorem surfaceBarycentricReverse_le_lastVertex
    σ :
    surfaceBarycentricReverse g a hc
      (barycentricMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc) σ) ≤ chainMax σ := by
  let F := attachingToSurfaceCover g a hc
  let hF := attachingToSurfaceCover_monotone g a hc
  let s := surfaceBarycentricToSubdivision g a (barycentricMap F hF σ)
  have hb : s.1.1 = attachingSurfaceLowerLift g a hc (chainMax σ) := by
    change (chainMax (barycentricMap F hF σ)).1.1 = _
    erw [chainMax_barycentricMap]
    rfl
  have hs : s.1.2 ≤ qAttachingCoverEnd a (chainMax σ) := by
    intro p hp
    obtain ⟨d, hd, he⟩ := (@Finset.mem_image _ P (Classical.decEq P) ..).mp hp
    obtain ⟨e, heσ, hed⟩ := Finset.mem_image.mp hd
    subst d
    erw [← he]
    change chainMax (qAttachingCoverEnd a e) ∈ (qAttachingCoverEnd a (chainMax σ)).1
    exact (qAttachingCoverEnd_monotone g a (le_chainMax σ heσ))
      (chainMax_mem (qAttachingCoverEnd a e))
  have hsold : qOldIncl (posQCube s.1.2) ≤
      uOrderEnd (chainMax σ).1 := by
    erw [← qAttachingCoverEnd_oldPoint]
    exact qOldIncl_monotone ⟨hs, fun _ _ => rfl⟩
  have hlo : s.1.1 ≤ (chainMax σ).1 := by
    erw [hb]
    exact (attachingSurfaceLowerLift_spec g a hc (chainMax σ)).1
  obtain ⟨v, hvlo, hvhi, hvend⟩ := (uOrderEnd_isPosetCover hc).exists_interval_lift hlo
    (qOldIncl (posQCube s.1.2))
    (surfaceSubdivision_upper_comparison g a s) hsold
  have hu := surfaceSubdivisionUpperLift_spec g a hc s
  have heq :=
    (uOrderEnd_isPosetCover hc).up_inj hvlo hu.1 (hvend.trans hu.2.symm)
  change surfaceSubdivisionUpperLift g a hc s ≤ (chainMax σ).1
  exact heq ▸ hvhi

/-- The only kernel of the normalized forward map on actual two-cycles is
made of actual old three-boundaries. All witnesses are finite cellular chains. -/
theorem attachingSurface_normalized_cycle_reflection
    c
    (hcycle : Comb.bdry2 (orderCx (QLiftedAttaching a)) c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) c) = 0) :
    ∃ b : OrdTet (QLiftedAttaching a) →₀ ℤ, ordBoundary3 b = c := by
  let F := attachingToSurfaceCover g a hc
  let hF := attachingToSurfaceCover_monotone g a hc
  let R := surfaceBarycentricReverse g a hc
  let hR := surfaceBarycentricReverse_monotone g a hc
  let H := R ∘ barycentricMap F hF
  have hH := hR.comp (barycentricMap_monotone F hF)
  have hle := surfaceBarycentricReverse_le_lastVertex g a hc
  let s := barycentricChain2 c
  have hsc : Comb.bdry2 (orderCx (NeSpx (cmpRel (QLiftedAttaching a)))) s = 0 := by
    erw [barycentricChain2_boundary, hcycle, map_zero]
  have hnatural : chain2 (orderCxMap H hH) s =
      chain2 (orderCxMap R hR) (barycentricChain2 (chain2 (orderCxMap F hF) c)) := by
    change Finsupp.mapDomain
      ((orderCxMap R hR).onF ∘
        (orderCxMap (barycentricMap F hF) (barycentricMap_monotone F hF)).onF) s = _
    erw [Finsupp.mapDomain_comp]
    erw [show Finsupp.mapDomain
        (orderCxMap (barycentricMap F hF) (barycentricMap_monotone F hF)).onF s =
      barycentricChain2 (chain2 (orderCxMap F hF) c) from
        barycentricChain2_natural F hF c]
    rfl
  have hz : barycentricChain2 (chain2 (orderCxMap F hF) c) = 0 := by
    erw [barycentricChain2_normalization, hzero, map_zero]
  have hHz : chain2 (orderCxMap H hH) s = 0 := by erw [hnatural, hz, map_zero]
  let l := chain2 (orderCxMap (chainMax) chainMax_monotone) s
  let p := ordMapPrism2 H chainMax hH chainMax_monotone hle s
  have hp : ordBoundary3 p = l := by
    have h := ordMapPrism_cycle H chainMax hH chainMax_monotone hle s hsc
    simpa only [hHz, sub_zero] using h
  have hlc : Comb.bdry2 (orderCx (QLiftedAttaching a)) l = 0 := by
    erw [bdry2_chain2, hsc, map_zero]
  have hln := barycentricChain2_lastVertex c
  refine ⟨ordNormalizationHomotopy2 c - ordNormalizationHomotopy2 l + p, ?_⟩
  erw [map_add, map_sub, ← ordNormalization_cycle_boundary c hcycle,
    ← ordNormalization_cycle_boundary l hlc, hp, hln]
  erw [sub_sub_sub_cancel_right, sub_add_cancel]

/-- The reflection in exactly the homogeneous full-nerve interface used by
the old/star gluing theorem. -/
theorem attachingSurface_nerve_cycle_reflection
    c (hinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdegree : Nerve.lengthProjection 3 c = c) (hcycle : Nerve.bdry c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) = 0) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a), Nerve.bdry b = c := by
  have he :=
    (ordNerveChain2_decode hinc).trans hdegree
  have hcell := (ordNerveChain2_cycle_iff (decodeOrdNerve2 c)).mp (by simp_all)
  obtain ⟨b, hb⟩ := attachingSurface_normalized_cycle_reflection g a hc
    (decodeOrdNerve2 c) hcell hzero
  refine ⟨ordNerveChain3 b, ordNerveChain3_mem_inc b, ?_⟩
  erw [← ordNerveChain2_ordBoundary3, hb, he]

theorem attachingSurface_nerve_cycle_reflection_homogeneous
    c (hinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdegree : Nerve.lengthProjection 3 c = c) (hcycle : Nerve.bdry c = 0)
    (hzero : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) = 0) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a),
      Nerve.lengthProjection 4 b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, hdb⟩ := attachingSurface_nerve_cycle_reflection g a hc
    c hinc hdegree hcycle hzero
  refine ⟨Nerve.lengthProjection 4 b, Nerve.lengthProjection_mem_inc _ hb,
    Nerve.lengthProjection_idempotent .., ?_⟩
  erw [← Nerve.lengthProjection_bdry, hdb, hdegree]

/-- Exact homogeneous relative-chain comparison; the boundary itself is
retained, not merely its augmentation or its homology class. -/
theorem attachingSurface_nerve_relative_comparison
    c d
    (hcinc : c ∈ Nerve.Inc (QLiftedAttaching a))
    (hdinc : d ∈ Nerve.Inc (QLiftedAttaching a))
    (hcdegree : Nerve.lengthProjection 3 c = c)
    (hddegree : Nerve.lengthProjection 3 d = d)
    (hboundary : Nerve.bdry c = Nerve.bdry d)
    (himage : normalizeOrdChain2 (chain2
      (orderCxMap (attachingToSurfaceCover g a hc)
        (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 c)) =
      normalizeOrdChain2 (chain2
        (orderCxMap (attachingToSurfaceCover g a hc)
          (attachingToSurfaceCover_monotone g a hc)) (decodeOrdNerve2 d))) :
    ∃ b ∈ Nerve.Inc (QLiftedAttaching a),
      Nerve.lengthProjection 4 b = b ∧ c - d = Nerve.bdry b := by
  obtain ⟨b, hb, hdeg, he⟩ := attachingSurface_nerve_cycle_reflection_homogeneous g a hc
    (c - d) (AddSubgroup.sub_mem _ hcinc hdinc)
    (by simp_all)
    (by simp_all)
    (by simp_all)
  exact ⟨b, hb, hdeg, he.symm⟩

end FiniteChains.Davis

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-! Exact first-edge coefficients after a monotone map and order-chain
normalization. -/

def normalizedWeakChain1To (f : P → Q) hf :=
  normalizeOrdChain1.comp (chain1 (orderCxMap f hf))

theorem normalizeOrdEdge_apply_zero_of_endpoints_ne
    d (e : StrictOrdEdge Q) (h : d.1 ≠ e.1) :
    normalizeOrdEdge d e = 0 := by
  grind [normalizeOrdEdge]

theorem normalizedWeakChain1To_single (f : P → Q) hf
    d n :
    normalizedWeakChain1To f hf (Finsupp.single d n) =
      n • normalizeOrdEdge ((orderCxMap f hf).onE d) := by
  change normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
    (Finsupp.single d n)) = _
  simp

theorem normalizedWeakChain1To_path_apply_zero
    (f : P → Q) hf p
    e
    (hp : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain p) e = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have ha := hp a (List.mem_cons_self ..)
      have ht := ih fun b hb => hp b (List.mem_cons_of_mem a hb)
      have hs : normalizedWeakChain1To f hf (Finsupp.single a.1 1) e = 0 := by
        erw [normalizedWeakChain1To_single, one_smul]
        exact normalizeOrdEdge_apply_zero_of_endpoints_ne _ e ha
      erw [pathChain_cons]
      cases a.2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, map_add,
          map_neg, Finsupp.add_apply, Finsupp.neg_apply, hs, ht, neg_zero, add_zero]

theorem normalizedWeakChain1To_positive_first_coefficient
    f hf (d : OrdEdge P)
    p (e₀ e : StrictOrdEdge Q)
    (hfirst : e₀.1 = (f d.1.1, f d.1.2))
    (htail : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain ((d, true) :: p)) e =
      if e₀ = e then 1 else 0 := by
  have hne : f d.1.1 ≠ f d.1.2 := by
    have h := e₀.2.ne
    simpa only [hfirst] using h
  have hs : normalizeOrdEdge ((orderCxMap f hf).onE d) = Finsupp.single e₀ 1 := by
    unfold normalizeOrdEdge
    dsimp only [orderCxMap]
    erw [dif_neg hne]
    congr 1
    exact Subtype.ext hfirst.symm
  erw [pathChain_cons]
  simp only [↓reduceIte, map_add, Finsupp.add_apply,
    normalizedWeakChain1To_single, one_smul, hs,
    normalizedWeakChain1To_path_apply_zero f hf p e htail, add_zero,
    Finsupp.single_apply]

theorem normalizedWeakChain1To_normalize (f : P → Q) hf
    c :
    normalizedWeakChain1To f hf c =
      normalizedChain1To f hf (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single e n =>
      rw [normalizedWeakChain1To_single, normalizeOrdChain1_single, map_smul]
      congr 1
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · subst b
        simp [normalizeOrdEdge, orderCxMap]
      · have hlt := lt_of_le_of_ne hab he
        have hn : normalizeOrdEdge ⟨(a, b), hab⟩ =
            Finsupp.single ⟨(a, b), hlt⟩ 1 := by
          simp [normalizeOrdEdge, he]
        erw [hn]
        change normalizeOrdEdge ((orderCxMap f hf).onE ⟨(a, b), hab⟩) =
          normalizeOrdChain1 (Finsupp.mapDomain (orderCxMap f hf).onE
            (Finsupp.mapDomain (strictOrderIncl P).onE
              (Finsupp.single ⟨(a, b), hlt⟩ 1)))
        erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          normalizeOrdChain1_single, one_smul]
        rfl

theorem normalizeOrdChain1_strict_map (f : P → Q) hf
    c :
    normalizeOrdChain1 (chain1 (orderCxMap f hf.monotone) c) =
      chain1 (strictOrderCxMap f hf) (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single e n =>
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · subst b
        simp [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap]
      · have hlt := lt_of_le_of_ne hab he
        simp [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap,
          strictOrderCxMap, he, (hf hlt).ne]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Exact lifted path translations for the genuine capped presentation group. -/

def rootedCappedFullVertex g
    a :=
  deckV (cappedPresentationToFullCube q g)
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q) a)

theorem rootedCappedFullVertex_end g
    a :
    endV (rootedCappedFullVertex q g a) = (markedSpineToFullCube q).onV a := by
  rw [rootedCappedFullVertex, endV_deckV, SpanningTree.mappedTreeReference_end]

/-- Traversing any genuine spine path updates the comparison vertex by its capped-group word. -/
theorem rootedCappedFullVertex_path g
    {a b : (markedSpineCx q).V} {p : List ((markedSpineCx q).E × Bool)}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    extendList (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) =
      rootedCappedFullVertex q
        (g * QuotientGroup.mk (SpanningTree.pathWord (markedSpineTree q) p)) b := by
  unfold rootedCappedFullVertex
  rw [extendList_deckV, SpanningTree.mappedTreeReference_path _ _ hp,
    map_mul, cappedPresentationToFullCube_mk, deckV_mul]
  rfl

/-- Comparison edges are actual edges in the full path-class universal cover. -/
def rootedCappedFullEdge (g : PresGroup (cappedSpinePresentation q))
    (e : (markedSpineCx q).E) :
    UE (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).src e),
    (markedSpineToFullCube q).onE e), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).src_onE]; rfl⟩

/-! Exact lifted-path comparison between the capped tree cover and the full cube cover. -/

def rootedCappedEdgeGerm
    (z : (PresGroup (cappedSpinePresentation q) × (markedSpineCx q).E) × Bool) :=
  (rootedCappedFullEdge q z.1.1 z.1.2, z.2)

/-- Comparison of an oriented lifted edge, including reverse traversal. -/
theorem rootedCapped_liftGerm g
    eb :
    rootedCappedEdgeGerm q
      (SpanningTree.liftGerm (cappedSpineTree q) (relSub (cappedSpinePresentation q)) g eb) =
      Comb.liftGerm (rootedCappedFullVertex q g
        (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb))
        ((markedSpineToFullCube q).onE eb.1, eb.2)
        (by rw [rootedCappedFullVertex_end, germSrc_onE]; rfl) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      have h := rootedCappedFullVertex_path q g
        (isPath_single (X := markedSpineCx q) (e, false))
      have he : extend ((markedSpineToFullCube q).onE e, false)
          (rootedCappedFullVertex q g ((markedSpineCx q).tgt e)) =
          rootedCappedFullVertex q
            (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) (e, false)))
            ((markedSpineCx q).src e) := by
        simp_all [mapPath, extendList_cons, extendList_nil, SpanningTree.pathWord_cons, SpanningTree.pathWord_nil, germSrc, germTgt, ite_false, Bool.false_eq_true]
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · exact he.symm
        · rfl
      · rfl

/-- The comparison sends the entire genuine tree-cover lift to the actual path-class lift. -/
theorem rootedCapped_liftPath g
    {a b : (markedSpineCx q).V} {p : List ((markedSpineCx q).E × Bool)}
    (hp : IsPath (markedSpineCx q).src (markedSpineCx q).tgt p a b) :
    (SpanningTree.liftK (cappedSpineTree q) (relSub (cappedSpinePresentation q)) p g).map
      (rootedCappedEdgeGerm q) =
      uLiftPath (mapPath (markedSpineToFullCube q) p) (rootedCappedFullVertex q g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      have hs : endV (rootedCappedFullVertex q g
          (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb)) =
          germSrc (orderCx (QCube (cmpRel (GenusVertex q)))).src
            (orderCx (QCube (cmpRel (GenusVertex q)))).tgt
            ((markedSpineToFullCube q).onE eb.1, eb.2) := by
        rw [rootedCappedFullVertex_end, germSrc_onE]; rfl
      have he : extend ((markedSpineToFullCube q).onE eb.1, eb.2)
          (rootedCappedFullVertex q g
            (germSrc (markedSpineCx q).src (markedSpineCx q).tgt eb)) =
          rootedCappedFullVertex q
            (g * QuotientGroup.mk (SpanningTree.germWord (markedSpineTree q) eb))
            (germTgt (markedSpineCx q).src (markedSpineCx q).tgt eb) := by
        have h := rootedCappedFullVertex_path q g (isPath_single eb)
        simp_all [mapPath, extendList_cons, extendList_nil, SpanningTree.pathWord_cons, SpanningTree.pathWord_nil, germSrc, germTgt, ite_false, Bool.false_eq_true]
      rw [SpanningTree.liftK_cons, List.map_cons]
      erw [uLiftPath_cons, he]
      apply congrArg₂ List.cons
      · exact rootedCapped_liftGerm q g eb
      · exact ih _ hp

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! Genuine cap fillings in the path-class universal cover of the full cube quotient. -/

variable {X : Complex2} {a : X.V} in
/-- A null-homotopic loop has a finite chain filling after lifting at any cover vertex. -/
theorem exists_lifted_boundary_of_null {v : UV X a}
    {p : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p (endV v) (endV v))
    (hn : Htpy X (endV v) (endV v) p []) :
    ∃ c : (uCover X a).F →₀ ℤ,
      bdry2 (uCover X a) c = pathChain (uLiftPath p v) := by
  have he := extendList_htpy hp hn
  have hl : IsPath (uCover X a).src (uCover X a).tgt (uLiftPath p v) v v := by
    have h := isPath_uLiftPath p v (endV v) hp
    rwa [he] at h
  simpa using (simplyConnected_univCover v _ hl).exists_boundary

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-- Every exact marked cap loop has a filling at every vertex over its base point. -/
theorem fullCubeCover_cap_filling {a : QCube (cmpRel (GenusVertex q))}
    x v
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    ∃ c : (uCover (orderCx (QCube (cmpRel (GenusVertex q)))) a).F →₀ ℤ,
      Comb.bdry2 _ c = pathChain
        (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) := by
  apply exists_lifted_boundary_of_null
  · rw [hv]
    exact isPath_mapPath (markedSpineToFullCube q) (markedSpineLoop q x).2
  · rw [hv]
    exact markedSpineToFullCube_mark_null q x

/-- A chosen filling uses actual universal-cover faces and their actual cellular boundary. -/
def fullCubeCoverCapChain {a : QCube (cmpRel (GenusVertex q))}
    x (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    hv :=
  Classical.choose (fullCubeCover_cap_filling q x v hv)

theorem fullCubeCoverCapChain_boundary {a : QCube (cmpRel (GenusVertex q))}
    x (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    hv :
    Comb.bdry2 _ (fullCubeCoverCapChain q x v hv) = pathChain
      (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) :=
  Classical.choose_spec (fullCubeCover_cap_filling q x v hv)

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

/-! The constructed two-chain comparison from the genuine capped tree cover. -/

variable {X Y : Complex2.{u}} in
theorem pathChain_map_edges (f : X.E → Y.E) p :
    pathChain (p.map fun eb => (f eb.1, eb.2)) = Finsupp.mapDomain f (pathChain p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
      rw [List.map_cons, pathChain_cons, pathChain_cons, ih, Finsupp.mapDomain_add]
      congr 1
      by_cases hb : e.2
      · simp [hb]
      · have hn := (Finsupp.lmapDomain ℤ ℤ f).map_neg (Finsupp.single e.1 1)
        simp_all

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

abbrev rootedFullCover := uCover (orderCx (QCube (cmpRel (GenusVertex q))))
  ((markedSpineToFullCube q).onV (markedSpineTree q).root)

abbrev cappedTreeCover := SpanningTree.treeCover (cappedSpineTree q)
  (relSub (cappedSpinePresentation q)) (by
    intro f
    rw [cappedSpineTree_rel]
    exact rel_mem_relSub (cappedSpinePresentation q) f)

def rootedOldFace (g : PresGroup (cappedSpinePresentation q))
    (f : (markedSpineCx q).F) : (rootedFullCover q).F :=
  ⟨(rootedCappedFullVertex q g ((markedSpineCx q).base f),
    (markedSpineToFullCube q).onF f), by
      rw [rootedCappedFullVertex_end, (markedSpineToFullCube q).base_onF]; rfl⟩

def rootedCoverChain1 :
    ((cappedTreeCover q).E →₀ ℤ) →ₗ[ℤ] ((rootedFullCover q).E →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun ge => rootedCappedFullEdge q ge.1 ge.2

theorem rootedOldFace_boundary g
    f :
    Comb.bdry2 _ (Finsupp.single (rootedOldFace q g f) 1) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inl f) 1)) := by
  rw [bdry2_single, one_smul, bdry2_single, one_smul]
  change pathChain (uLiftPath ((orderCx (QCube (cmpRel (GenusVertex q)))).att
    ((markedSpineToFullCube q).onF f))
    (rootedCappedFullVertex q g ((markedSpineCx q).base f))) =
      Finsupp.mapDomain (fun ge => rootedCappedFullEdge q ge.1 ge.2)
        (pathChain (SpanningTree.liftK (cappedSpineTree q)
          (relSub (cappedSpinePresentation q)) ((markedSpineCx q).att f) g))
  rw [(markedSpineToFullCube q).att_onF]
  have hp := rootedCapped_liftPath q g ((markedSpineCx q).att_isLoop f)
  change _ = uLiftPath (mapPath (markedSpineToFullCube q) ((markedSpineCx q).att f)) _ at hp
  simp only [mapPath] at hp
  erw [← hp]
  exact pathChain_map_edges (X := cappedTreeCover q) (Y := rootedFullCover q)
    (fun ge => rootedCappedFullEdge q ge.1 ge.2) _

def rootedBaseCapFilling x :=
  fullCubeCoverCapChain q x
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q))
    (SpanningTree.mappedTreeReference_end ..)

def rootedCapFilling g
    x :=
  (univDeck _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)).faceChains
    (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x)

theorem rootedCapFilling_boundary g
    x :
    Comb.bdry2 _ (rootedCapFilling q g x) =
      rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single (g, Sum.inr x) 1)) := by
  have hb := fullCubeCoverCapChain_boundary q x
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q)) (SpanningTree.mappedTreeReference_end ..)
  have ht := (univDeck _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)).transport_filling
    (cappedPresentationToFullCube q g) (rootedBaseCapFilling q x) _ hb
  have he := uLiftPath_deckV (cappedPresentationToFullCube q g)
    (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
    (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
      (markedSpineBase q)) ((markedSpineToFullCube q).onV (markedSpineBase q))
    (by rw [SpanningTree.mappedTreeReference_end]
        exact isPath_mapPath _ (markedSpineLoop q x).2)
  change Comb.bdry2 _ (rootedCapFilling q g x) = pathChain
    ((uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
      (SpanningTree.mappedTreeReference (markedSpineTree q) (markedSpineToFullCube q)
        (markedSpineBase q))).map
      fun Eb => (deckE (cappedPresentationToFullCube q g) Eb.1, Eb.2)) at ht
  rw [← he] at ht
  rw [ht, bdry2_single, one_smul]
  erw [← rootedCapped_liftPath q g (markedSpineLoop q x).2]
  exact pathChain_map_edges (X := cappedTreeCover q) (Y := rootedFullCover q)
    (fun ge => rootedCappedFullEdge q ge.1 ge.2) _

def rootedFaceComparison (gf : (cappedTreeCover q).F) :=
  match gf.2 with
  | .inl f => Finsupp.single (rootedOldFace q gf.1 f) 1
  | .inr x => rootedCapFilling q gf.1 x

def rootedCoverChain2 :=
  Finsupp.linearCombination ℤ (rootedFaceComparison q)

/-- The constructed comparison commutes with the boundary on every actual cover two-chain. -/
theorem rootedCoverChain2_boundary c :
    Comb.bdry2 _ (rootedCoverChain2 q c) = rootedCoverChain1 q (Comb.bdry2 _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, map_add]
  | single gf n =>
      have hb : Comb.bdry2 _ (rootedFaceComparison q gf) =
          rootedCoverChain1 q (Comb.bdry2 _ (Finsupp.single gf 1)) := by
        obtain ⟨g, f | x⟩ := gf
        · exact rootedOldFace_boundary q g f
        · exact rootedCapFilling_boundary q g x
      rw [rootedCoverChain2, Finsupp.linearCombination_single, map_smul, hb]
      rw [bdry2_single, map_smul, bdry2_single, one_smul, map_smul]

/-- Every genuine capped-cover cycle has a degree-three filling after this comparison. -/
theorem rootedCoverCycle_fullCube_filling c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y : UOrdTet (QCube (cmpRel (GenusVertex q)))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) →₀ ℤ,
      uOrdBoundary3 y = rootedCoverChain2 q c := by
  apply exists_universal_bdry3_of_cycle_qCube
  simp_all [rootedCoverChain2_boundary]

/-! The exact deck-forgetting formula for the constructed capped-cover comparison. -/

def rootedAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x)

def rootedAugmentedChain2 :=
  Finsupp.linearCombination ℤ (rootedAugmentedFace q)

/-- The constructed full comparison commutes with forgetting the actual deck coordinate. -/
theorem rootedCoverChain2_hurewicz c :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedCoverChain2 q c) = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single gf n =>
      erw [rootedCoverChain2, Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, rootedAugmentedChain2, Finsupp.linearCombination_single]
      congr 1
      obtain ⟨g, f | x⟩ := gf
      · change Finsupp.mapDomain (univProj ..).onF
          (Finsupp.single (rootedOldFace q g f) 1) =
          Finsupp.single ((markedSpineToFullCube q).onF f) 1
        erw [Finsupp.mapDomain_single]
        rfl
      · exact hurewicz_deck_faceChains ..

/-- The augmented comparison of a genuine capped-cover cycle is an actual three-boundary. -/
theorem rootedAugmentedCycle_boundary3 c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨z, hz⟩ := rootedCoverCycle_fullCube_filling q c hc
  refine ⟨Finsupp.mapDomain (fun t => t.1.2) z, ?_⟩
  erw [← hurewicz_uOrdBoundary3, hz, rootedCoverChain2_hurewicz]

end FiniteChains.Davis.Genus
