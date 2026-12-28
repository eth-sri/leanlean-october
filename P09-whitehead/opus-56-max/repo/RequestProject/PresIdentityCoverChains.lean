module

public import RequestProject.ConnectedCellularZeroFillings
public import RequestProject.PresCanonicalWords
public import RequestProject.GenusQuotientAttachingFilling

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
namespace FiniteChains.PresModel.PresWordEmbedding
open Comb
section
variable {α β J K : Type}
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v)

/-- The actual functorial lift to the two path-class universal covers. -/
def universalMap : UOrder (PresPos w) (ptBase w) →o UOrder (PresPos v) (ptBase v) :=
  uOrderMap h.posMap h.posMap.monotone (ptBase w)

theorem universalMap_end (p : UOrder (PresPos w) (ptBase w)) :
    uOrderEnd (h.universalMap p) = h.posMap (uOrderEnd p) :=
  uOrderMap_end h.posMap h.posMap.monotone _ p

/-- Comparable distinct vertices remain distinct, even when the lift identifies
different vertices over the same source base vertex. -/
theorem universalMap_strictMono : StrictMono h.universalMap := by
  intro p q hpq
  apply lt_of_le_of_ne (h.universalMap.monotone hpq.le)
  intro he
  exact (ne_of_lt (uOrderEnd_strictMono hpq)) (h.posMap.injective ((h.universalMap_end p).symm.trans ((congrArg uOrderEnd he).trans (h.universalMap_end q))))

def universalRelatorMap :
    PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →
      PresCoverRelator v (uOrderEnd (P := PresPos v) (a := ptBase v)) :=
  h.coverRelatorMap uOrderEnd uOrderEnd h.universalMap h.universalMap_end

theorem universalRelatorChain_map (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length)
    (c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ) :
    presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hv) hv
      (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c) =
        Finsupp.mapDomain h.universalRelatorMap
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c) :=
  h.coverRelatorChain_map hw hv uOrderEnd _
    uOrderEnd _ h.universalMap
    h.universalMap_strictMono h.universalMap_end c

variable (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hv : ∀ j, FreeGroup.mk (v j) = σ j)

include hw hv in
theorem relator_compat (j : J) : σ (h.cell j) = FreeGroup.map h.gen (ρ j) := by
  rw [← hv _, h.word]
  change FreeGroup.map h.gen (FreeGroup.mk _) = _
  grind

/-- The actual induced homomorphism of presented groups. -/
def groupHom : PresGroup ρ →* PresGroup σ :=
  presInclGroupHom h.gen ρ σ h.cell (h.relator_compat ρ σ hw hv)

@[simp] theorem groupHom_mk (x : FreeGroup α) :
    h.groupHom ρ σ hw hv (QuotientGroup.mk x) = QuotientGroup.mk (FreeGroup.map h.gen x) := rfl

/-- The lifted path class has the actual induced group coordinate. -/
theorem universal_reading_map (p : UOrder (PresPos w) (ptBase w)) :
    (presGroupCocycle σ v hv).readVertex (ptBase v) (h.universalMap p) =
      h.groupHom ρ σ hw hv ((presGroupCocycle ρ w hw).readVertex (ptBase w) p) :=
  h.readVertex_map _
    _ (h.groupHom ρ σ hw hv)
    (fun _ => rfl) (presGroup_wordVal_eq_one ρ w hw) (presGroup_wordVal_eq_one σ v hv)
    (ptBase w) p

theorem universalRelatorGroupEquiv_map (hwp : ∀ j, 0 < (w j).length)
    (hvp : ∀ j, 0 < (v j).length)
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w))) :
    presUniversalRelatorGroupEquiv σ v hv hvp (h.universalRelatorMap p) =
      Prod.map (h.groupHom ρ σ hw hv) h.cell (presUniversalRelatorGroupEquiv ρ w hw hwp p) := by
  apply Prod.ext
  · exact h.universal_reading_map ρ σ hw hv p.val.1
  · rfl

/-- The full finite relator-coordinate chains commute with the actual lift,
including summation over group elements identified by the induced homomorphism. -/
theorem universalRelatorGroupChainEquiv_map (hwp : ∀ j, 0 < (w j).length)
    (hvp : ∀ j, 0 < (v j).length)
    (c : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) :
    presUniversalRelatorGroupChainEquiv σ v hv hvp (Finsupp.mapDomain h.universalRelatorMap c) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, hc, hd]
  | single p n =>
    simp  [presUniversalRelatorGroupChainEquiv, h.universalRelatorGroupEquiv_map ρ σ hw hv hwp hvp]

theorem universalRelatorChain_group_map (hwp : ∀ j, 0 < (w j).length)
    (hvp : ∀ j, 0 < (v j).length)
    (c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ) :
    presUniversalRelatorGroupChainEquiv σ v hv hvp
      (presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hvp) hvp
        (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c)) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hwp) hwp c)) := by
  rw [h.universalRelatorChain_map, h.universalRelatorGroupChainEquiv_map]

end
end FiniteChains.PresModel.PresWordEmbedding
namespace FiniteChains.PresModel.PresCocycleCover
open Comb
section
variable {α J : Type u} [DecidableEq α] (w : J → List (α × Bool))
  (N : Subgroup (FreeGroup α)) [N.Normal]

omit [DecidableEq α] in
theorem quotient_wordVal (l : List (α × Bool)) :
    wordVal (qof N) l = (QuotientGroup.mk (FreeGroup.mk l) : FreeGroup α ⧸ N) := DFunLike.congr_fun (by
    aesop : _ = QuotientGroup.mk' N) _

variable (hword : ∀ j, FreeGroup.mk (w j) ∈ N)

include hword in
omit [DecidableEq α] in
theorem quotient_relators_close (j : J) : wordVal (qof N) (w j) = 1 := by
  rw [quotient_wordVal]
  simp_all

abbrev QuotientCover := Space w (qof N) (quotient_relators_close w N hword)
abbrev quotientProjection := projection w (qof N) (quotient_relators_close w N hword)
abbrev quotientCovering := covering w (qof N) (quotient_relators_close w N hword)

/-- The actual geometric attaching boundary is exactly the finitely supported Fox boundary. -/
theorem quotient_relator_boundary_coordinates
    (c : PresCoverRelator w (quotientProjection w N hword) →₀ ℤ) :
    fsCoords N α
      (generatorCoordinates w (qof N) (quotient_relators_close w N hword)
        (presCoverRelatorGeneratorBoundary w (quotientProjection w N hword)
          (quotientCovering w N hword) c)) =
      coverSecondBoundary N (fun j => FreeGroup.mk (w j))
        (fsCoords N J (relatorCoordinates w (qof N)
          (quotient_relators_close w N hword) c)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single p n =>
    have hs : Finsupp.single p n = n • Finsupp.single p 1 := by simp
    rw [hs]
    simpa only [map_zsmul] using congrArg _ (by
      rw [presCoverRelatorGeneratorBoundary_single]
      simp only [map_sum, map_smul, generatorCoordinates_single, relatorCoordinates_single,
        relatorLetterMidpoint_sheet, fsCoords_single]
      rw [coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply,
        coe_coverFoxGradient, foxVec, smul_eq_mul]
      rw [coverFox_mk_prefix_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hp : prefixVal w _ p.val.2 k.val =
          QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val)) :=
        quotient_wordVal N _
      rw [hp]
      by_cases hi : i = ((w p.val.2)[k.val]).1
      · cases hb : ((w p.val.2)[k.val]).2 <;>
          simp [hi, qof, ← mul_assoc]
      simp_all)

/-- Injectivity of the actual Fox boundary annihilates actual strict cover two-cycles. -/
theorem quotient_two_cycle_zero (hpos : ∀ j, 0 < (w j).length)
    (hinj : Function.Injective (coverSecondBoundary N (fun j => FreeGroup.mk (w j))))
    (c : StrictOrdTri (QuotientCover w N hword) →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx (QuotientCover w N hword)) c = 0) : c = 0 := by
  let r := presCoverRelatorChain w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c
  have hz : fsCoords N J (relatorCoordinates w _
      _ r) = 0 := by
    apply hinj
    rw [← quotient_relator_boundary_coordinates, ((presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w
      (quotientProjection w N hword) _ r).mp
      (presCover_cycle_collapsed_relator_boundary_zero w _
        _ hpos c hc)), map_zero, map_zero, map_zero]
  have hr0 : r = 0 := by
    apply (relatorCoordinates w _ _).injective
    apply (fsCoords N J).injective
    rwa [map_zero, map_zero]
  exact presCoverRelatorChain_cycle_injective w (quotientProjection w N hword)
    (quotientCovering w N hword) hpos c 0 hc (map_zero _) (by
      rwa [map_zero])

end
section
variable {α J : Type u} (w : J → List (α × Bool))
  (N : Subgroup (FreeGroup α)) [N.Normal] (hword : ∀ j, FreeGroup.mk (w j) ∈ N)

theorem quotient_monodromy_alphaFree :
    ((Coc w (qof N) (quotient_relators_close w N hword)).monodromy (ptBase w)).comp
      (alphaFree w) = QuotientGroup.mk' N := by
  aesop

theorem quotient_isConnected (hpos : ∀ j, 0 < (w j).length) :
    IsConnected (orderCx (QuotientCover w N hword)) :=
  (Coc w _ _).cover_isConnected _
    (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j)))
    (by
      intro g
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N g
      exact ⟨alphaFree w x, (DFunLike.congr_fun
        (quotient_monodromy_alphaFree w N hword) x).trans hx⟩)

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
  (hpos : ∀ j, 0 < (w j).length) (H : Subgroup (PresGroup ρ)) [H.Normal]

abbrev subgroupPreimage : Subgroup (FreeGroup α) := H.comap (QuotientGroup.mk' (relSub ρ))

include hw in
omit [H.Normal] in
theorem subgroupPreimage_contains_relators (j : J) :
    FreeGroup.mk (w j) ∈ subgroupPreimage ρ H := by
  change QuotientGroup.mk _ ∈ H
  erw [hw j, (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self j))]
  exact H.one_mem

abbrev SubgroupCover := QuotientCover w (subgroupPreimage ρ H)
  (subgroupPreimage_contains_relators w ρ hw H)
abbrev subgroupCoc := Coc w (qof (subgroupPreimage ρ H))
  (quotient_relators_close w (subgroupPreimage ρ H)
    (subgroupPreimage_contains_relators w ρ hw H))

include hpos in
/-- Reading identifies the actual monodromy kernel with the specified original subgroup. -/
theorem subgroup_monodromy_kernel_iff (z : Pi1 (orderCx (PresPos w)) (ptBase w)) :
    (subgroupCoc w ρ hw H).monodromy (ptBase w) z = 1 ↔ readingPresW ρ w hw z ∈ H := by
  obtain ⟨g, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
  induction g using QuotientGroup.induction_on with
  | _ x =>
    rw [readingPresW_alphaHomW]
    change (subgroupCoc w ρ hw H).monodromy _ (alphaFree w x) = 1 ↔ _
    rw [show (subgroupCoc w ρ hw H).monodromy _ _ =
        QuotientGroup.mk x from DFunLike.congr_fun (quotient_monodromy_alphaFree w
          _ (subgroupPreimage_contains_relators w ρ hw H)) x]
    simp

def subgroupKernelHom : ((subgroupCoc w ρ hw H).monodromy (ptBase w)).ker →* H :=
  ((readingPresW ρ w hw).comp
    ((subgroupCoc w ρ hw H).monodromy (ptBase w)).ker.subtype).codRestrict H (by
      intro z
      exact (subgroup_monodromy_kernel_iff w ρ hw hpos H z.val).mp z.property)

/-- Fundamental group of the genuine covering, with its original subgroup marking. -/
def subgroupCoverPi1Equiv :
    Pi1 (orderCx (SubgroupCover w ρ hw H)) ((subgroupCoc w ρ hw H).coverBase (ptBase w)) ≃* H :=
  ((subgroupCoc w ρ hw H).coverPi1KernelEquiv (ptBase w)).trans
    (MulEquiv.ofBijective (subgroupKernelHom w ρ hw hpos H)
      (by
        constructor
        · intro z t he
          apply Subtype.ext
          exact readingPresW_injective w ρ hw hpos (congrArg Subtype.val he)
        · intro g
          let z := alphaHomW ρ w hw g.val
          refine ⟨⟨z, ((subgroup_monodromy_kernel_iff w ρ hw hpos H z).mpr (by
              rw [readingPresW_alphaHomW ρ w hw g.val]
              exact g.property))⟩, ?_⟩
          apply Subtype.ext
          exact readingPresW_alphaHomW ρ w hw g.val))

variable [DecidableEq α]

include hpos in
/-- The specified perfect subgroup and finite-support Fox tests give a genuinely acyclic poset cover. -/
theorem subgroupCover_isAcyclic
    (hsat : ∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ (PresGroup ρ),
      FoxSatMod p (foxMatrixPres ρ) v H)
    (hperf : ⁅H, H⁆ = H) : IsAcyclic (strictOrderCx (SubgroupCover w ρ hw H)) := by
  let N := subgroupPreimage ρ H
  have hNeq : presSub ρ N = H :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H
  have hinj : Function.Injective (coverSecondBoundary N ρ) := by
    apply fs_injective_boundary_of_foxSatMod ρ N (by
    intro r hr
    change QuotientGroup.mk r ∈ H
    erw [(QuotientGroup.eq_one_iff r).mpr hr]
    exact H.one_mem)
    grind
  have hwfun  := funext hw
  refine ⟨?_, fun c hc => by
    let C := SubgroupCover w ρ hw H
    have hweak : Comb.bdry1 (orderCx C) (chain1 (strictOrderIncl C) c) = 0 := by
      erw [bdry1_chain1, hc, map_zero]
    obtain ⟨d, hd⟩ := oneCycle_filling_of_perfect_pi1 (orderCx C)
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))
      (quotient_isConnected w (subgroupPreimage ρ H)
        (subgroupPreimage_contains_relators w ρ hw H) hpos)
      (by
        let e := (subgroupCoverPi1Equiv w ρ hw hpos H).symm
        have he := map_commutator_eq H e.toMonoidHom
        erw [(by
          apply top_unique
          intro g _
          have hg : g.val ∈ (commutator H).map H.subtype := by
            erw [H.map_subtype_commutator, hperf]
            exact g.property
          simp_all : commutator H = ⊤), Subgroup.map_top_of_surjective _ e.surjective, (MonoidHom.range_eq_top.mpr e.surjective)] at he
        exact he.symm) _ hweak
    exact ⟨normalizeOrdChain2 d, by
      erw [bdry2_normalizeOrdChain2, hd]
      exact normalizeOrdChain1_inclusion c⟩, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    exact quotient_two_cycle_zero w N _ hpos (by
    grind)
  · exact strict_order_zeroCycle_filling_of_connected (P := SubgroupCover w ρ hw H)
      ((subgroupCoc w ρ hw H).coverBase (ptBase w))
      (quotient_isConnected w N _ hpos)

end
end FiniteChains.PresModel.PresCocycleCover
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
section
/-!
# The actual spine factors embed in the simultaneous substituted group

This specializes the wide-amalgam comparison to the constructed finite spines.
The single-factor fillings and injectivity are supplied by the established
geometric spine construction, rather than required as new hypotheses.

-/

variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The structural inclusion is injective for the actual finite spine and arbitrary words: its
composite with the comparison to the quotient complex is an inclusion of fundamental groups. -/
theorem finiteSpineWordBlock_injective (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
    (u : Fin q × Bool → FreeGroup α)
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q)) : Function.Injective
    (substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)) :=
  .of_comp (f := finiteSpineToQuotient ρ q u hrho) (by
    rw [← MonoidHom.coe_comp, finiteSpineToQuotient_source]
    exact ((pi1Map_qNew_injective _).comp ((pi1BaseEqEquiv _).injective.comp
      (alphaHomW_injective _ _ _))).comp (SurfaceWordExpansion.groupEquiv ρ u _ hrho).injective)

include hrho in
/-- The actual finite-spine structural inclusion is injective for every family,
including infinite families and independently varying genera. -/
theorem familyFiniteSpineWordBlock_injective : Function.Injective
    (substHomF ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)) := by
  apply injective_substHomF_of_individual ρ _
    _
    _
  intro s
  exact finiteSpineWordBlock_injective _ _ _ (hrho s)

/-- The concrete map of an individual spine substitution into the simultaneous one. -/
def finiteSpineFactorToFamily (s : Sx) :
    IndividualGroup ρ (familyFiniteSpineWordBlock q u) s →*
      PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  factorToFamily ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho) s

@[simp] theorem finiteSpineFactorToFamily_mk (s : Sx)
    (w : FreeGroup (α ⊕ (Σ _ : PUnit.{1}, SpinePresentationGen (q s)))) :
    finiteSpineFactorToFamily ρ q u hrho s (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map
        (individualGenEmb (Zt := fun t => SpinePresentationGen (q t)) s) w) := rfl

/-- Every actual individual spine factor embeds, for an arbitrary family of genera. -/
theorem finiteSpineFactorToFamily_injective (s : Sx) :
    Function.Injective (finiteSpineFactorToFamily ρ q u hrho s) :=
  factorToFamily_injective ρ _
    _
    (show ∀ s, FilledF (oneRel ρ s)
      (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s) from fun s => finiteSpineWordBlock_filled _ _ _ (hrho s))
    (fun t => finiteSpineWordBlock_injective (oneRel ρ t) (q t) (u t) (hrho t)) s

/-- The coefficient inclusion of an actual individual spine factor. -/
def finiteSpineFactorRingHom (s : Sx) :
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s) →+*
      MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))) :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)

end
end FiniteChains.Davis.Genus
namespace FiniteChains.PresModel.IdentityChains
open Comb Comb.StrictNormalized
variable {α J : Type u} (w : J → List (α × Bool))

def cover : IsPosetCover (id : PresPos w → PresPos w) :=
  ⟨monotone_id, Function.surjective_id,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩,
    fun _ b h => ⟨b, ⟨h, rfl⟩, fun _ hz => hz.2⟩⟩

/-- In the identity cover the actual lifted-apex labels are exactly the original labels. -/
def relatorEquiv : J ≃ PresCoverRelator w id where
  toFun j := ⟨(apexOf w j, j), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.2.symm rfl)

abbrev Base := {p : PresPos w // p ∈ coneAdjBaseSet (S := circSet w)}

def baseIso : Base w ≃o CylBase w := coneAdjBaseOrderIso

def baseProjection :
    (StrictOrdEdge (Base w) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (CylBase w) →₀ ℤ) :=
  chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)

theorem baseProjection_collapse (c : StrictOrdEdge (Base w) →₀ ℤ) :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      normalizedStrictChain1 (cylCollapse (aHom w)) (cylCollapse_monotone (aHom w))
        (baseProjection w c) :=
  mapOne_semiconj _ _ _ _ _ _ (fun p => cylinderCoverCollapse_projection w _ p) c

def circleIntoCylinder (j : J) : RelatorCircle w j → CylBase w :=
  fun x => cylOuter (aHom w) x.val

def cylinderBoundary (j : J) : StrictOrdEdge (CylBase w) →₀ ℤ :=
  mapOne (circleIntoCylinder w j) (by
    intro a b h
    aesop : StrictMono (circleIntoCylinder w j)).monotone
    (relatorCircleFundamentalChain w j)

theorem baseProjection_relatorBoundary (p : PresCoverRelator w id) :
    baseProjection w (presCoverCylinderRelatorBoundary w id (cover w) p) =
      cylinderBoundary w p.1.2 := by
  change chain1 (strictOrderCxMap (baseIso w) (baseIso w).strictMono)
    (chain1 (strictOrderCxMap _
      (presCoverCircleCylinderInclusion_strictMono w id _ p)) _) = _
  erw [← mapOne_strict _ _,
    ← mapOne_strict _ _]
  erw [mapOne_comp _
    _
    _ _ _]
  have he : baseIso w ∘ _ =
      circleIntoCylinder w p.1.2 := funext fun x => by
        apply Sum.inl_injective
        exact (coneAdjCoverBaseEnd_spec id
          (presCoverCircleCylinderInclusion w id (cover w) p x)).trans
            (presCoverConeCircleOrderIso_symm_projection w id (cover w) p.1.1 p.1.2 p.2 x)
  aesop

/-- The actual cylinder retraction, in literal rose-edge coordinates. -/
def roseProjection :
    (StrictOrdEdge (Base w) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Rose α) →₀ ℤ) :=
  (mapOne (cylRetr (aHom w)) (cylRetr_monotone (aHom w))).comp (baseProjection w)

theorem baseProjection_collapse_eq (c : StrictOrdEdge (Base w) →₀ ℤ) :
    baseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) =
      mapOne (cylIn (aHom w)) (cylIn_monotone (aHom w)) (roseProjection w c) := by
  erw [baseProjection_collapse]
  change _ =
    mapOne _ _ (mapOne _ _ (baseProjection w c))
  rw [mapOne_comp]
  rfl

theorem collapsed_eq_zero_of_roseProjection_eq_zero
    (c : StrictOrdEdge (Base w) →₀ ℤ) (hc : roseProjection w c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c = 0 := by
  apply (show Function.Injective (baseProjection w) from Finsupp.mapDomain_injective
      (strictOrderCxMap_onE_injective _ _ (baseIso w).injective))
  erw [baseProjection_collapse_eq, hc, map_zero]

theorem roseProjection_collapse (c : StrictOrdEdge (Base w) →₀ ℤ) :
    roseProjection w (normalizedStrictChain1 (presCoverCylinderCollapse w id (cover w))
      (presCoverCylinderCollapse_monotone w id (cover w)) c) = roseProjection w c := by
  change mapOne _ _ (baseProjection w _) = _
  erw [baseProjection_collapse_eq, mapOne_comp]
  exact mapOne_id _

def roseIntoBase (x : Rose α) : Base w :=
  ⟨ConeAdj.inc (cylIn (aHom w) x), ⟨cylIn (aHom w) x, rfl⟩⟩

theorem roseIntoBase_strictMono : StrictMono (roseIntoBase w) := by
  intro a b h
  aesop

def roseInclusion :
    (StrictOrdEdge (Rose α) →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Base w) →₀ ℤ) :=
  chain1 (strictOrderCxMap (roseIntoBase w) (roseIntoBase_strictMono w))

theorem roseProjection_inclusion (c : StrictOrdEdge (Rose α) →₀ ℤ) :
    roseProjection w (roseInclusion w c) = c := by
  change mapOne _ _
    (chain1 (strictOrderCxMap _ (baseIso w).strictMono)
      _) = c
  erw [← mapOne_strict _ _,
    ← mapOne_strict _ _, mapOne_comp, mapOne_comp]
  simpa  [(by
    funext x
    exact congrArg _ ((baseIso w).apply_symm_apply _) : (cylRetr _ ∘ baseIso w) ∘ roseIntoBase w = id)] using (mapOne_id c)

end FiniteChains.PresModel.IdentityChains
