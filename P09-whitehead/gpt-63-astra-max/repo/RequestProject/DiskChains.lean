module

public import RequestProject.AlgebraicChains
public import RequestProject.ChainComparison
public import RequestProject.HomologyComparison
public import RequestProject.Hurewicz

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.PresModel.PresWordEmbedding

open Comb
variable {α β J K : Type} {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v)

/-- The actual functorial lift to the two path-class universal covers. -/
def universalMap :=
  uOrderMap h.posMap h.posMap.monotone (ptBase w)

theorem universalMap_end p :
    uOrderEnd (h.universalMap p) = h.posMap (uOrderEnd p) :=
  uOrderMap_end h.posMap h.posMap.monotone (ptBase w) p

/-- Comparable distinct vertices remain distinct, even when the lift identifies
different vertices over the same source base vertex. -/
theorem universalMap_strictMono : StrictMono h.universalMap := by
  intro p q hpq
  apply lt_of_le_of_ne (h.universalMap.monotone hpq.le)
  intro he
  have hh :=
    (h.universalMap_end p).symm.trans ((congrArg uOrderEnd he).trans (h.universalMap_end q))
  exact (ne_of_lt (uOrderEnd_strictMono hpq)) (h.posMap.injective hh)

def universalRelatorMap :=
  h.coverRelatorMap uOrderEnd uOrderEnd h.universalMap h.universalMap_end

theorem universalRelatorChain_map hw hv
    c :
    presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hv) hv
      (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c) =
        Finsupp.mapDomain h.universalRelatorMap
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c) :=
  h.coverRelatorChain_map hw hv uOrderEnd (presUniversalEnd_isPosetCover w hw)
    uOrderEnd (presUniversalEnd_isPosetCover v hv) h.universalMap
    h.universalMap_strictMono h.universalMap_end c

section
variable (ρ : J → FreeGroup α) (σ : K → FreeGroup β) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
  (hv : ∀ j, FreeGroup.mk (v j) = σ j)

include hw hv in
theorem relator_compat j : σ (h.cell j) = FreeGroup.map h.gen (ρ j) := by
  rw [← hv, h.word]
  change FreeGroup.map h.gen (FreeGroup.mk (w j)) = FreeGroup.map h.gen (ρ j)
  rw [hw]

/-- The actual induced homomorphism of presented groups. -/
def groupHom :=
  presInclGroupHom h.gen ρ σ h.cell (h.relator_compat ρ σ hw hv)

/-- The lifted path class has the actual induced group coordinate. -/
theorem universal_reading_map p :
    (presGroupCocycle σ v hv).readVertex (ptBase v) (h.universalMap p) =
      h.groupHom ρ σ hw hv ((presGroupCocycle ρ w hw).readVertex (ptBase w) p) :=
  h.readVertex_map (fun i => QuotientGroup.mk (FreeGroup.of i))
    (fun i => QuotientGroup.mk (FreeGroup.of i)) (h.groupHom ρ σ hw hv)
    (fun _ => rfl) (presGroup_wordVal_eq_one ρ w hw) (presGroup_wordVal_eq_one σ v hv)
    (ptBase w) p

theorem universalRelatorGroupEquiv_map hwp
    hvp
    p :
    presUniversalRelatorGroupEquiv σ v hv hvp (h.universalRelatorMap p) =
      Prod.map (h.groupHom ρ σ hw hv) h.cell (presUniversalRelatorGroupEquiv ρ w hw hwp p) := by
  apply Prod.ext
  · exact h.universal_reading_map ρ σ hw hv p.val.1
  · rfl

/-- The full finite relator-coordinate chains commute with the actual lift,
including summation over group elements identified by the induced homomorphism. -/
theorem universalRelatorGroupChainEquiv_map hwp
    hvp
    c :
    presUniversalRelatorGroupChainEquiv σ v hv hvp (Finsupp.mapDomain h.universalRelatorMap c) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp c) := by
  induction c using Finsupp.induction_linear <;> simp_all [Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_single, presUniversalRelatorGroupChainEquiv, Finsupp.domLCongr_single, h.universalRelatorGroupEquiv_map]

theorem universalRelatorChain_group_map hwp
    hvp
    c :
    presUniversalRelatorGroupChainEquiv σ v hv hvp
      (presCoverRelatorChain v uOrderEnd (presUniversalEnd_isPosetCover v hvp) hvp
        (chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c)) =
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hw hv) h.cell)
        (presUniversalRelatorGroupChainEquiv ρ w hw hwp
          (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hwp) hwp c)) := by
  rw [h.universalRelatorChain_map, h.universalRelatorGroupChainEquiv_map]

end

def realizationMap :
    C(orderNerveRealization (PresPos w), orderNerveRealization (PresPos v)) :=
  ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
    (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.PresModel

open Comb
variable {α J : ℕ → Type}

/-- Carry the chosen padding generator along the given generator inclusions. -/
def presentationMarkedGenerator (f : ∀ i, α i ↪ α (i + 1)) (a : α 0) : ∀ i, α i
  | 0 => a
  | i + 1 => f i (presentationMarkedGenerator f a i)

variable [∀ i, DecidableEq (α i)] (ρ : ∀ i, J i → FreeGroup (α i)) (f : ∀ i, α i ↪ α (i + 1))
  (g : ∀ i, J i ↪ J (i + 1)) (hr : ∀ i j, ρ (i + 1) (g i j) = FreeGroup.map (f i) (ρ i j))
  (a : α 0) in
/-- All nonempty word representatives and their literal compatibility are
derived from the labelled group presentations, simultaneously at every stage. -/
def canonicalPresentationStep i :=
  canonicalPresWordEmbedding (ρ i) (ρ (i + 1)) (f i) (g i) (hr i)
    (presentationMarkedGenerator f a i)

end FiniteChains.PresModel

namespace FiniteChains.Comb

open CategoryTheory in
/-- Combinatorial connectivity and simple connectivity imply genuine topological
simple connectivity of the poset-nerve realization. No finiteness is required. -/
theorem orderNerveRealization_simplyConnected P [PartialOrder P] [Nonempty P]
    (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    SimplyConnectedSpace (orderNerveRealization P) := by
  let a : P := Classical.choice inferInstance
  letI := orderNerveRealization_pathConnectedSpace P hconn
  obtain ⟨k, hk⟩ := orderNerveRealization_exists_vertex_coherence P a hconn hsc
  choose v r hr using (fun x : orderNerveRealization P => orderNerveRealization_exists_radial x)
  let R :=
    fun x => k (v x) ≫ Path.Homotopic.Quotient.mk (r x)
  have hstar x b
      (hx : x ∈ orderNerveRealizationOpenStar P b) :
      ∃ p : Path (orderNerveRealizationVertex b) x,
        Set.range p ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b)) ∧
        k b ≫ Path.Homotopic.Quotient.mk p = R x := by
    obtain ⟨hcomp, hrad⟩ := hr x b hx
    have he : ∃ e : Path (orderNerveRealizationVertex b) (orderNerveRealizationVertex (v x)),
        Set.range e ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b)) ∧
        k b ≫ Path.Homotopic.Quotient.mk e = k (v x) := by
      rcases hcomp with h | h
      · refine ⟨(orderNerveRealizationEdgePath h).symm, ?_, ?_⟩
        · erw [Path.symm_range]
          exact orderNerveRealizationEdgePath_supported h b (Or.inl h) (Or.inl le_rfl)
        · change k b ≫ Groupoid.inv (Path.Homotopic.Quotient.mk
            (orderNerveRealizationEdgePath h)) = k (v x)
          erw [← hk h, Category.assoc, Groupoid.comp_inv, Category.comp_id]
      · exact ⟨orderNerveRealizationEdgePath h,
          orderNerveRealizationEdgePath_supported h b (Or.inl le_rfl) (Or.inr h), hk h⟩
    obtain ⟨e, he, hke⟩ := he
    refine ⟨e.trans (r x), ?_, ?_⟩
    · erw [Path.trans_range]
      exact Set.union_subset he hrad
    · change k b ≫ (Path.Homotopic.Quotient.mk e ≫ Path.Homotopic.Quotient.mk (r x)) = _
      erw [← Category.assoc, hke]
  have hlocal {x y : orderNerveRealization P} (p : Path x y)
      (hp : ∃ b, Set.range p ⊆ orderNerveRealizationOpenStar P b) :
      R x ≫ Path.Homotopic.Quotient.mk p = R y := by
    obtain ⟨b, hp⟩ := hp
    obtain ⟨e, he, hke⟩ := hstar x b (hp p.source_mem_range)
    obtain ⟨f, hf, hkf⟩ := hstar y b (hp p.target_mem_range)
    letI := orderNerveRealization_closedStar_contractible b
    have hC : IsSimplyConnected (orderNerveRealizationSubcomplex P
        (orderNerveVertexStar P b) : Set (orderNerveRealization P)) := by
      change SimplyConnectedSpace _
      infer_instance
    have hh := paths_homotopic_of_range_subset hC _ _ (by
      erw [Path.trans_range]
      exact Set.union_subset he (hp.trans (orderNerveRealizationOpenStar_subset_subcomplex b))) hf
    erw [← hke, ← hkf, Category.assoc]
    apply congrArg fun q => k b ≫ q
    exact Quotient.sound hh
  have hall {x y : orderNerveRealization P} p :
      R x ≫ Path.Homotopic.Quotient.mk p = R y := by
    refine FiniteChains.OpenCoverPaths.path_induction
      (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
      (orderNerveRealizationOpenStar_cover P)
      (fun {x y} q => R x ≫ Path.Homotopic.Quotient.mk q = R y) ?_ ?_ ?_ ?_ p
    · intro x
      exact Category.comp_id (R x)
    · intro x y z p q hp hq
      change R x ≫ (Path.Homotopic.Quotient.mk p ≫ Path.Homotopic.Quotient.mk q) = R z
      erw [← Category.assoc, hp, hq]
    · intro x y p q hpq hp
      have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := Quotient.sound hpq
      rwa [← he]
    · exact hlocal
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  have he : (Path.Homotopic.Quotient.mk p) =
      𝟙 (FundamentalGroupoid.mk x) := by
    apply (cancel_epi (R x)).mp
    simpa only [Category.comp_id] using hall p
  exact Quotient.exact he

/-- The actual realization of the path-class universal order is topologically
simply connected, without any connectedness assumption on the base poset. -/
theorem uOrderRealization_simplyConnected {P : Type} [PartialOrder P] a :
    SimplyConnectedSpace (orderNerveRealization (UOrder P a)) := by
  letI : Nonempty (UOrder P a) := ⟨UV.base (orderCx P) a⟩
  exact orderNerveRealization_simplyConnected (UOrder P a)
    uOrder_complex_isConnected uOrder_complex_simplyConnected

open TopologicalSingular
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The zero-map test on order H2 is exactly finite three-fillability of every
pushed-forward two-cycle. -/
theorem orderNerveH2Map_eq_zero_iff f hf :
    orderNerveH2Map f hf = 0 ↔
      ∀ c, bdry2 (orderCx P) c = 0 →
        ∃ b : OrdTet Q →₀ ℤ, ordBoundary3 b = chain2 (orderCxMap f hf) c := by
  constructor
  · intro hz c hc
    have h := congrArg (fun g : OrderNerveH2 P →ₗ[ℤ] OrderNerveH2 Q =>
      g (orderNerveH2Class P c hc)) hz
    erw [orderNerveH2Map_class] at h
    exact (orderNerveH2Class_eq_zero_iff Q ..).mp h
  · intro hb
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      change orderNerveH2Map f hf (orderNerveH2Class P c.val c.property) = 0
      erw [orderNerveH2Map_class]
      exact (orderNerveH2Class_eq_zero_iff Q ..).mpr (hb c.val c.property)

/-- Exact bridge between actual topological pi2 and actual order homology on
the constructed universal covers. The lifting and Hurewicz comparisons are proved. -/
theorem killsPi2_orderRealization_iff_universalH2_zero
    (f : P → Q) hf a
    (hP : IsConnected (orderCx P)) (hQ : IsConnected (orderCx Q)) :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      orderNerveH2Map (uOrderMap f hf a) (uOrderMap f hf a).monotone = 0 := by
  letI := uOrderRealization_simplyConnected a
  letI := uOrderRealization_simplyConnected (f a)
  let F : C(orderNerveRealization P, orderNerveRealization Q) :=
    ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩
  let G : C(orderNerveRealization (UOrder P a), orderNerveRealization (UOrder Q (f a))) :=
    ⟨orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone,
      (orderNerveRealizationMap (uOrderMap f hf a) (uOrderMap f hf a).monotone).hom.continuous⟩
  have he : (uOrderRealizationProjection (f a)).comp G =
      F.comp (uOrderRealizationProjection a) := by
    apply ContinuousMap.ext
    exact uOrderMap_realization_projection f hf a
  have hk : Whitehead.KillsPi2 F ↔ Whitehead.KillsPi2 G := by
    simpa [Whitehead.killsPi2_covering_precomp_iff (uOrderRealizationProjection a) (uOrderRealizationProjection_isCoveringMap a hP) (uOrderRealizationProjection_surjective a hP) F, he] using Whitehead.killsPi2_covering_postcomp_iff G (uOrderRealizationProjection (f a)) (uOrderRealizationProjection_isCoveringMap (f a) hQ)
  change Whitehead.KillsPi2 F ↔ _
  erw [hk, killsPi2_iff_singularH2_map_eq_zero
    (orderNerveRealizationVertex (P := UOrder P a) (UV.base (orderCx P) a)) G]
  exact ⟨orderH2Map_zero_of_orderNerveSingularH2Map_zero _ _,
    orderNerveSingularH2Map_zero_of_orderH2Map_zero _ _⟩

/-- A cycle-level criterion for the genuine pi2-killing condition in Challenge. -/
theorem killsPi2_orderRealization_iff_universal_cycles_bound
    f hf a
    (hP : IsConnected (orderCx P)) (hQ : IsConnected (orderCx Q)) :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap f hf, (orderNerveRealizationMap f hf).hom.continuous⟩ ↔
      ∀ (c : OrdTri (UOrder P a) →₀ ℤ), bdry2 (orderCx (UOrder P a)) c = 0 →
        ∃ b : OrdTet (UOrder Q (f a)) →₀ ℤ, ordBoundary3 b =
          chain2 (orderCxMap (uOrderMap f hf a) (uOrderMap f hf a).monotone) c := by
  erw [killsPi2_orderRealization_iff_universalH2_zero f hf a hP hQ,
    orderNerveH2Map_eq_zero_iff]
  exact Iff.rfl

end FiniteChains.Comb

namespace FiniteChains.PresModel.PresWordEmbedding

open Comb
variable {α β J K : Type} {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length)

include hw hv in
/-- Dimension two removes all genuine three-boundaries in the universal
presentation model. Thus its actual pi2 map is zero exactly when the strict
universal two-cycle map is zero. -/
theorem killsPi2_iff_strict_cycles_zero :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
      ∀ c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ,
        Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))) c = 0 →
          chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c = 0 := by
  erw [killsPi2_orderRealization_iff_universal_cycles_bound h.posMap h.posMap.monotone (ptBase w)
    (presPos_isConnected w fun j => List.length_pos_iff.mp (hw j))
    (presPos_isConnected v fun j => List.length_pos_iff.mp (hv j))]
  constructor
  · intro hz c hc
    have hi : Comb.bdry2 (orderCx (UOrder (PresPos w) (ptBase w)))
        (chain2 (strictOrderIncl _) c) = 0 := by
      erw [bdry2_chain2, hc, map_zero]
    obtain ⟨b, hb⟩ := hz (chain2 (strictOrderIncl _) c) hi
    have he := congrArg normalizeOrdChain2 hb
    change normalizeOrdChain2 (ordBoundary3 b) =
      normalizeOrdChain2 (chain2 (orderCxMap h.universalMap h.universalMap_strictMono.monotone)
        (chain2 (strictOrderIncl _) c)) at he
    have hn :=
      normalizeOrdChain2_inclusion c
    erw [presPos_cover_normalized_three_boundary_zero,
      normalizeOrdChain2_strict_map, hn] at he
    exact he.symm
  · intro hz c hc
    let d := chain2 (orderCxMap h.universalMap h.universalMap.monotone) c
    have hd : Comb.bdry2 (orderCx (UOrder (PresPos v) (ptBase v))) d = 0 := by
      erw [bdry2_chain2, hc, map_zero]
    have hn : normalizeOrdChain2 d = 0 := by
      erw [normalizeOrdChain2_strict_map]
      exact hz _ (normalizeOrdChain2_cycle c hc)
    have he := ordNormalization_cycle_boundary d hd
    erw [hn, map_zero, sub_zero] at he
    exact ⟨ordNormalizationHomotopy2 d, he.symm⟩

variable [DecidableEq α] (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
  (hwm : ∀ j, FreeGroup.mk (w j) = ρ j) (hvm : ∀ k, FreeGroup.mk (v k) = σ k)

/-- The actual Fox-kernel equivalence has exactly the lifted-relator group
coordinates used by the naturality theorem. -/
theorem foxCycle_coordinates
    c :
    groupCellChainEquiv.symm (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw c).val =
      presUniversalRelatorGroupChainEquiv ρ w hwm hw
        (presCoverRelatorChain w uOrderEnd (presUniversalEnd_isPosetCover w hw) hw c.val) := by
  change groupCellChainEquiv.symm (groupCellChainEquiv _) = _
  erw [LinearEquiv.symm_apply_apply]
  rfl

include hw hv

/-- Exact naturality with the Fox boundary kernel. -/
theorem strict_cycles_zero_iff_fox :
    (∀ c : StrictOrdTri (UOrder (PresPos w) (ptBase w)) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w))) c = 0 →
        chain2 (strictOrderCxMap h.universalMap h.universalMap_strictMono) c = 0) ↔
    ∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell)
        (groupCellChainEquiv.symm z.val) = 0 := by
  constructor
  · intro hz z
    obtain ⟨c, rfl⟩ := (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw).surjective z
    erw [foxCycle_coordinates,
      ← h.universalRelatorChain_group_map ρ σ hwm hvm hw hv,
      hz c.val c.property, map_zero, map_zero]
  · intro hz c hc
    apply presCoverRelatorChain_cycle_injective v uOrderEnd (presUniversalEnd_isPosetCover v hv)
      hv _ 0 (by erw [bdry2_chain2, hc, map_zero]) (map_zero _) _
    apply (presUniversalRelatorGroupChainEquiv σ v hvm hv).injective
    erw [map_zero, map_zero, h.universalRelatorChain_group_map]
    have he := hz (presUniversalTwoCycleFoxKernelEquiv ρ w hwm hw ⟨c, hc⟩)
    rwa [foxCycle_coordinates] at he

/-- The genuine topological pi2-killing condition is precisely the algebraic
Fox-cycle condition for this labelled presentation inclusion. All comparison
maps and naturality statements in this equivalence have been proved. -/
theorem killsPi2_iff_fox :
    Whitehead.KillsPi2
      ⟨orderNerveRealizationMap h.posMap h.posMap.monotone,
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom.continuous⟩ ↔
    ∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell)
        (groupCellChainEquiv.symm z.val) = 0 :=
  (h.killsPi2_iff_strict_cycles_zero hw hv).trans (h.strict_cycles_zero_iff_fox hw hv ρ σ hwm hvm)

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains

open Comb
variable {α β J K Q : Type} [DecidableEq α] [Group Q]

/-- The Fox-kernel condition is exactly the existing algebraic-cover cycle
condition, including for infinite sets of generators and relators. -/
theorem fox_kernel_vanish_iff_univCover (ρ : J → FreeGroup α)
    (φ : PresGroup ρ →* Q) (g : J → K) :
    (∀ z : LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ),
      Finsupp.mapDomain (Prod.map φ g) (groupCellChainEquiv.symm z.val) = 0) ↔
    ∀ c : PresGroup ρ × J →₀ ℤ, Comb.bdry2 (univCover ρ) c = 0 →
      Finsupp.mapDomain (Prod.map φ g) c = 0 := by
  have hb c :
      Comb.bdry2 (univCover ρ) c = 0 ↔
        coverSecondBoundary (relSub ρ) ρ (groupCellChainEquiv c) = 0 := by
    erw [fs_coverComplex_bdry2]
    exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
  constructor
  · intro hz c hc
    have he := hz ⟨groupCellChainEquiv c, (hb c).mp hc⟩
    simpa only [LinearEquiv.symm_apply_apply] using he
  · intro hz z
    apply hz
    apply (hb _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact z.property

namespace PresModel.PresWordEmbedding

variable {w : J → List (α × Bool)} {v : K → List (β × Bool)} (h : PresWordEmbedding w v)
  (hw : ∀ j, 0 < (w j).length) (hv : ∀ k, 0 < (v k).length) (ρ : J → FreeGroup α)
  (σ : K → FreeGroup β) (hwm : ∀ j, FreeGroup.mk (w j) = ρ j) (hvm : ∀ k, FreeGroup.mk (v k) = σ k)

include hw hv in
/-- Actual topological pi2 vanishing agrees with the algebraic universal-cover
condition used in the presentation-chain arguments. -/
theorem killsPi2_iff_univCover :
    Whitehead.KillsPi2 h.realizationMap ↔
      ∀ c : PresGroup ρ × J →₀ ℤ, Comb.bdry2 (univCover ρ) c = 0 →
        Finsupp.mapDomain (Prod.map (h.groupHom ρ σ hwm hvm) h.cell) c = 0 :=
  (h.killsPi2_iff_fox hw hv ρ σ hwm hvm).trans
    (fox_kernel_vanish_iff_univCover ρ (h.groupHom ρ σ hwm hvm) h.cell)

variable [DecidableEq β] in
include hw hv in
/-- The previously combinatorial pi2 hypothesis now has a proved comparison
with the actual topological pi2 of these presentation realizations. -/
theorem killsPi2_iff_combPi2 :
    Whitehead.KillsPi2 h.realizationMap ↔
      Comb.ZeroPi2 (presInclHom h.gen h.gen.injective ρ σ h.cell
        (h.relator_compat ρ σ hwm hvm)) :=
  (h.killsPi2_iff_univCover hw hv ρ σ hwm hvm).trans
    (zeroPi2_presInclHom_iff ρ h.gen h.gen.injective h.cell
      (h.relator_compat ρ σ hwm hvm)).symm

end PresModel.PresWordEmbedding

end FiniteChains

namespace FiniteChains.PresModel

open Comb RelativeAttachment
variable {α J : ℕ → Type}

/-! The actual relative disk models turn an algebraic presentation chain
into a chain retaining the original CW cells. The only initial comparison
input is a homotopy equivalence of spaces; no homeomorphism of the original
CW structure with a canonical presentation model is required. -/

def successiveEmbedding (f : ∀ i, α i ↪ α (i + 1)) (i j : ℕ) (hij : i ≤ j) :=
  Nat.leRecOn (C := fun k => α i ↪ α k) hij
    (fun {k} e => e.trans (f k)) (Function.Embedding.refl _)

variable [∀ i, DecidableEq (α i)] (w : ∀ i, J i → List (α i × Bool))
  (e : ∀ i, PresWordEmbedding (w i) (w (i + 1))) (ρ : ∀ i, J i → FreeGroup (α i))
  (hw : ∀ i j, FreeGroup.mk (w i j) = ρ i j) (hpos : ∀ i j, 0 < (w i j).length) in
/-- This produces the challenge's original-cell-preserving HasChain on
the supplied K, including a genuinely finite ambient complex when asked. -/
theorem original_hasChain_of_word_embeddings (K : Whitehead.TwoComplex)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (w 0) fun j => List.length_pos_iff.mp (hpos 0 j)) K)
    n
    (hp : ∀ i, i < n → (∃ a : α (i + 1), a ∉ Set.range (e i).gen) ∨
      ∃ j : J (i + 1), j ∉ Set.range (e i).cell)
    (hz : ∀ i, i < n → ∀ c : PresGroup (ρ i) × J i →₀ ℤ,
      Comb.bdry2 (univCover (ρ i)) c = 0 →
      Finsupp.mapDomain (Prod.map ((e i).groupHom (ρ i) (ρ (i + 1)) (hw i) (hw (i + 1)))
        (e i).cell) c = 0)
    finite
    (hfin : finite = true → Whitehead.FiniteCells K ∧ Finite (α n) ∧ Finite (J n)) :
    Whitehead.HasChain K n finite := by
  let hne i j := List.length_pos_iff.mp (hpos i j)
  let M i := (e i).classicalDiskExtension (hne i) (hne (i + 1))
  apply Whitehead.hasChain_of_diskExtensionModels M K e₀ n ?_ ?_ finite ?_
  · intro i hi
    rcases hp i hi with ⟨a, ha⟩ | ⟨j, hj⟩
    · exact Or.inl ((e i).classicalDiskExtension_nonempty_of_generator
        (hne i) (hne (i + 1)) a ha)
    · exact Or.inr ((e i).classicalDiskExtension_nonempty_of_relator
        (hne i) (hne (i + 1)) j hj)
  · intro i hi
    erw [(e i).classicalDiskExtension_map]
    apply ((e i).classicalWordDiskMap_killsPi2_iff (hne i) (hne (i + 1))).mpr
    exact ((e i).killsPi2_iff_univCover (hpos i) (hpos (i + 1))
      (ρ i) (ρ (i + 1)) (hw i) (hw (i + 1))).mpr (hz i hi)
  · intro hf
    obtain ⟨hK, hA, hJ⟩ := hfin hf
    refine ⟨hK, ?_⟩
    intro i hi
    letI := hA
    letI := hJ
    letI := Finite.of_injective
      (successiveEmbedding (fun i => (e i).gen) (i + 1) n hi)
      (successiveEmbedding (fun i => (e i).gen) (i + 1) n hi).injective
    letI := Finite.of_injective
      (successiveEmbedding (fun i => (e i).cell) (i + 1) n hi)
      (successiveEmbedding (fun i => (e i).cell) (i + 1) n hi).injective
    exact (e i).classicalDiskExtension_finite (hne i) (hne (i + 1))

end FiniteChains.PresModel

namespace FiniteChains.PresChainFS

open PresModel
variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : PresChainFS core n)

def stageWordDisks i a :=
  letI := c.decGen i
  ClassicalPresWordDisks (presCanonicalWords (c.rel i) a) (presCanonicalWords_ne_nil (c.rel i) a)

instance stageWordDisks_topology i a : TopologicalSpace (c.stageWordDisks i a) := by
  unfold stageWordDisks
  infer_instance

theorem hasOriginalTopologicalChain (K : Whitehead.TwoComplex) a
    (e₀ : ContinuousMap.HomotopyEquiv (c.stageWordDisks 0 a) K)
    (hp : ∀ i, i < n → (∃ b : c.gen (i + 1), b ∉ Set.range (c.genIncl i)) ∨
      ∃ j : c.cell (i + 1), j ∉ Set.range (c.cellIncl i))
    finite
    (hfin : finite = true → Whitehead.FiniteCells K ∧ Finite (c.gen n) ∧ Finite (c.cell n)) :
    Whitehead.HasChain K n finite := by
  letI := c.decGen
  let f i : c.gen i ↪ c.gen (i + 1) := ⟨c.genIncl i, c.genIncl_injective i⟩
  let g i : c.cell i ↪ c.cell (i + 1) := ⟨c.cellIncl i, c.cellIncl_injective i⟩
  exact original_hasChain_of_word_embeddings
    (fun i => presCanonicalWords (c.rel i) (presentationMarkedGenerator f a i))
    (canonicalPresentationStep c.rel f g c.rel_incl a) c.rel
    (fun i => mk_presCanonicalWords (c.rel i) (presentationMarkedGenerator f a i))
    (fun i => presCanonicalWords_positive (c.rel i) (presentationMarkedGenerator f a i))
    K e₀ n hp c.zero_pi2 finite hfin

end FiniteChains.PresChainFS

namespace FiniteChains.Comb.TopChainFS

open SpanningTree
variable {K : Complex2} {n : ℕ} (c : TopChainFS K n) (T₀ : SpanningTree (c.X 0))

/-! Collapse a chain along compatible spanning trees, preserving the
initial tree literally and retaining strictness from fresh loops/faces. -/

def stageTree i : SpanningTree (c.X i) :=
  Nat.rec T₀ (fun i U =>
    (exists_extension (c.inc i) (c.conn (i + 1)) U.root U
      (c.incV i) (c.incE i)).choose) i

theorem stageTree_compatible i e :
    (c.stageTree T₀ (i + 1)).isTree ((c.inc i).onE e) ↔
      (c.stageTree T₀ i).isTree e :=
  (exists_extension (c.inc i) (c.conn (i + 1)) (c.stageTree T₀ i).root
    (c.stageTree T₀ i) (c.incV i) (c.incE i)).choose_spec.2 e

def treePresentationTopChain : PresChainTopFS (treeRel T₀) n where
  gen i := NonTree (c.stageTree T₀ i)
  cell i := (c.X i).F
  decGen _ := inferInstance
  rel i := treeRel (c.stageTree T₀ i)
  genIncl i := nonTreeIncl (c.stageTree_compatible T₀ i)
  genIncl_injective i := nonTreeIncl_injective (c.stageTree_compatible T₀ i) (c.incE i)
  cellIncl i := (c.inc i).onF
  cellIncl_injective := c.incF
  rel_incl i := treeRel_onF (c.stageTree_compatible T₀ i)
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := by
    change treeRel T₀ j = FreeGroup.map id (treeRel T₀ j)
    rw [FreeGroup.map.id]
  zero_pi2 i hi := zeroPi2_presInclHom_of_zeroPi2
    (c.stageTree_compatible T₀ i) (c.incE i) (c.zero_pi2 i hi)

def treePresentationChain :=
  (c.treePresentationTopChain T₀).toPresChainFS

theorem treePresentationChain_proper
    (hp : ∀ i, i < n → FreshLoopOrFace (c.inc i)) i (hi : i < n) :
    (∃ a : (c.treePresentationChain T₀).gen (i + 1),
      a ∉ Set.range ((c.treePresentationChain T₀).genIncl i)) ∨
    ∃ f : (c.treePresentationChain T₀).cell (i + 1),
      f ∉ Set.range ((c.treePresentationChain T₀).cellIncl i) :=
  nonTree_or_face_fresh (c.stageTree_compatible T₀ i) (hp i hi)

/-- All stages and their vanishing maps are now actual relative word-disk
extensions. Only the initial topological comparison remains to instantiate. -/
theorem hasOriginalChain_of_initial_tree_comparison (X : Whitehead.TwoComplex)
    a
    (e₀ : ContinuousMap.HomotopyEquiv
      (PresModel.ClassicalPresWordDisks (PresModel.presCanonicalWords (treeRel T₀) a)
        (PresModel.presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (hp : ∀ i, i < n → FreshLoopOrFace (c.inc i)) :
    Whitehead.HasChain X n false :=
  (c.treePresentationChain T₀).hasOriginalTopologicalChain X a e₀
    (c.treePresentationChain_proper T₀ hp) false (by simp)

end FiniteChains.Comb.TopChainFS

namespace FiniteChains.ClassicalCW.ChainWords

section

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K)) [Choices C] [TreeChoice K C]

/-! The actual topological pi2 hypotheses of an original CW filtration
give a finite-support presentation chain. -/

theorem canonicalInclusion_zeroPi2_iff {i k : Fin (n + 1)} hik :
    Comb.ZeroPi2 (Comb.presInclHom (canonicalGenInclusion K C hC hconn hik)
      (canonicalGenInclusion K C hC hconn hik).injective
      (canonicalRelators K C hC hconn i) (canonicalRelators K C hC hconn k)
      (canonicalCellInclusion K C hC hik) (canonicalRelators_natural K C hC hconn hik)) ↔
      Whitehead.KillsPi2 ⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ := by
  let e := canonicalWordEmbedding K C hC hconn hik
  have h₁ := e.killsPi2_iff_combPi2
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn i j))
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn k j))
    (canonicalRelators K C hC hconn i) (canonicalRelators K C hC hconn k)
    (canonicalWords_mk K C hC hconn i) (canonicalWords_mk K C hC hconn k)
  have h₂ := e.classicalWordDiskMap_killsPi2_iff
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k)
  exact h₁.symm.trans (h₂.symm.trans (canonicalDiskInclusion_killsPi2_iff K C hC hconn hik))

def canonicalPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      ⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩) :
    PresChainTopFS (canonicalRelators K C hC hconn 0) n where
  gen r := CanonicalGen K C hC hconn (boundedStage n r)
  cell r := CanonicalRel K C (boundedStage n r)
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn (boundedStage n r)
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    (boundedStage_monotone n (Nat.le_succ r))).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    (boundedStage_monotone n (Nat.le_succ r))).injective
  rel_incl r := canonicalRelators_natural K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := (FreeGroup.map.id _).symm
  zero_pi2 := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    have H := (canonicalInclusion_zeroPi2_iff K C hC hconn
      (show i.castSucc ≤ i.succ from Nat.le_succ r)).mpr (hkill i)
    have hleft : boundedStage n r = i.castSucc := Fin.ext (Nat.min_eq_left (Nat.le_of_lt hr))
    have hright : boundedStage n (r + 1) = i.succ := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hr))
    change Comb.ZeroPi2 (Comb.presInclHom
      (canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))) _
      (canonicalRelators K C hC hconn (boundedStage n r))
      (canonicalRelators K C hC hconn (boundedStage n (r + 1)))
      (canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))) _)
    have hh a b hab
        (ha : a = i.castSucc) (hb : b = i.succ) :
        Comb.ZeroPi2 (Comb.presInclHom (canonicalGenInclusion K C hC hconn hab)
          (canonicalGenInclusion K C hC hconn hab).injective
          (canonicalRelators K C hC hconn a) (canonicalRelators K C hC hconn b)
          (canonicalCellInclusion K C hC hab) (canonicalRelators_natural K C hC hconn hab)) := by
      subst a
      subst b
      exact H
    simp_all

end

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Comb
open Set Topology
variable (D K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  (hconn : ∀ i, ConnectedSpace (C i : Set K))

section
variable [Choices C] [TreeChoice K C] (T : SpanningTree (originalGraph D))
  (g : Hom (originalGraph D) (subcomplexGraph (C 0))) (hg : Function.Injective g.onE)
  (c : RelCWComplex.cell (Set.univ : Set D) 2 ↪ RelCWComplex.cell (C 0 : Set K) 2)
  (hw : ∀ j, Choices.cellWord 0 (c j) = (fixedGraphWord D j).map g)
  (ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a)

/-! Rebasing the constructed chain on prescribed original words and a
prescribed original tree. -/

def fixedBaseGen : FixedGen D T ↪ CanonicalGen K C hC hconn 0 :=
  StabilizedDiskPresentation.withDummy
    ⟨SpanningTree.nonTreeIncl ht, SpanningTree.nonTreeIncl_injective ht hg⟩

def fixedBaseCell : FixedRel D ↪ CanonicalRel K C 0 :=
  StabilizedDiskPresentation.withDummy c

include hw in
theorem fixedBase_relators j :
    canonicalRelators K C hC hconn 0 (fixedBaseCell D K C c j) =
      FreeGroup.map (fixedBaseGen D K C hC hconn T g hg ht) (fixedRelators D T j) := by
  cases j with
  | inl j =>
      letI := subcomplexZeroSkeleton_discrete (C 0)
      change FreeGroup.map Sum.inl (FreeGroup.mk
        ((word C hC 0 (c j)).eraseTree (skeletonAttachingMap (C 0 : Set K) 1)
          (chainTree K C hC hconn 0)).loopWord) = _
      erw [BoundaryWords.eraseTree_mk, word_zero, hw, BoundaryWords.loopWord_map,
        SpanningTree.pathWord_mapPath]
      change FreeGroup.map Sum.inl (FreeGroup.map (SpanningTree.nonTreeIncl ht) _) =
        FreeGroup.map (fixedBaseGen D K C hC hconn T g hg ht) (FreeGroup.map Sum.inl _)
      erw [FreeGroup.map.comp, FreeGroup.map.comp]
      rfl
  | inr u =>
      cases u
      rfl

def fixedPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      ⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩) :
    PresChainTopFS (fixedRelators D T) n where
  gen r := CanonicalGen K C hC hconn (boundedStage n r)
  cell r := CanonicalRel K C (boundedStage n r)
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn (boundedStage n r)
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    (boundedStage_monotone n (Nat.le_succ r))).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    (boundedStage_monotone n (Nat.le_succ r))).injective
  rel_incl r := canonicalRelators_natural K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  baseGen := fixedBaseGen D K C hC hconn T g hg ht
  baseGen_injective := (fixedBaseGen D K C hC hconn T g hg ht).injective
  baseCell := fixedBaseCell D K C c
  baseCell_injective := (fixedBaseCell D K C c).injective
  rel_base := fixedBase_relators D K C hC hconn T g hg c hw ht
  zero_pi2 := (canonicalPresChainTopFS K C hC hconn hkill).zero_pi2

def fixedPresChainFS
    hkill :=
  (fixedPresChainTopFS D K C hC hconn T g hg c hw ht hkill).toPresChainFS

end

variable (T : SpanningTree (originalGraph D)) (e : Whitehead.CWCellEmbedding D K)
  (hchart : ∀ m (j : RelCWComplex.cell (Set.univ : Set D) m) (x : Fin m → ℝ),
    RelCWComplex.map (C := (Set.univ : Set K)) m (e.cellIndex m j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set D)) m j x)) (h₀ : C 0 = e.imageSubcomplex)

/-! A fixed initial presentation for every ambient CW chain of the given
original complex. -/

def chartedGraphAt S
    (hS : S = e.imageSubcomplex) :=
  hS.symm ▸ e.graphHom hchart

def chartedCellsAt S
    (hS : S = e.imageSubcomplex) m :
    RelCWComplex.cell (Set.univ : Set D) m ≃ RelCWComplex.cell (S : Set K) m :=
  hS.symm ▸ e.imageCellEquiv m

theorem chartedGraphAt_injective_V S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onV := by
  subst S
  exact e.graphHom_injective_V hchart

theorem chartedGraphAt_injective_E S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onE := by
  subst S
  exact e.graphHom_injective_E hchart

theorem chartedWordAt_spec S
    hS j :
    (subcomplexCellBoundary S (chartedCellsAt D K e S hS 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedGraphAt D K e hchart S hS)).boundaryMap := by
  subst S
  exact e.fixedGraphWord_transport hchart j

def chartedInitialGraph :=
  chartedGraphAt D K e hchart (C 0) h₀

def chartedInitialCells m :=
  chartedCellsAt D K e (C 0) h₀ m

theorem chartedInitialGraph_injective_V : Function.Injective (chartedInitialGraph D K C e hchart h₀).onV :=
  chartedGraphAt_injective_V D K e hchart (C 0) h₀

theorem chartedInitialGraph_injective_E : Function.Injective (chartedInitialGraph D K C e hchart h₀).onE :=
  chartedGraphAt_injective_E D K e hchart (C 0) h₀

theorem chartedInitialWord_spec j :
    (subcomplexCellBoundary (C 0) (chartedInitialCells D K C e h₀ 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀)).boundaryMap :=
  chartedWordAt_spec D K e hchart (C 0) h₀ j

def chartedInitialChoices :=
  seededChoices K C
    (fun j => (fixedGraphWord D ((chartedInitialCells D K C e h₀ 2).symm j)).map
      (chartedInitialGraph D K C e hchart h₀))
    fun j => by simpa only [Equiv.apply_symm_apply] using
      chartedInitialWord_spec D K C e hchart h₀ ((chartedInitialCells D K C e h₀ 2).symm j)

theorem chartedInitialChoices_old j :
    (chartedInitialChoices D K C e hchart h₀).cellWord 0 (chartedInitialCells D K C e h₀ 2 j) =
      (fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀) := by
  simp [chartedInitialChoices, seededChoices_zero]

def chartedFixedPresChainFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      ⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩) :
    PresChainFS (fixedRelators D T) n := by
  letI := chartedInitialChoices D K C e hchart h₀
  let g := chartedInitialGraph D K C e hchart h₀
  let htree := SpanningTree.exists_extension g
    (graph_connected K C hC hconn 0) T.root T
    (chartedInitialGraph_injective_V D K C e hchart h₀)
    (chartedInitialGraph_injective_E D K C e hchart h₀)
  let U := Classical.choose htree
  have hU := (Classical.choose_spec htree).2
  letI := seededTreeChoice K C U
  have ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a := by
    rw [chainTree_zero K C hC hconn U rfl]
    exact hU
  exact fixedPresChainFS D K C hC hconn T g
    (chartedInitialGraph_injective_E D K C e hchart h₀)
    (chartedInitialCells D K C e h₀ 2).toEmbedding
    (chartedInitialChoices_old D K C e hchart h₀) ht hkill

end FiniteChains.ClassicalCW.ChainWords

namespace Whitehead

open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalCW.ChainWords
open Set Topology
variable (K : TwoComplex) (T : Comb.SpanningTree (originalGraph K))

theorem fixedPresChainFS_of_hasChain {n : ℕ} {finite : Bool} (h : HasChain K n finite) :
    Nonempty (PresChainFS (fixedRelators K T) n) := by
  obtain ⟨L, C, e, he, _hfin, hconn, hstep⟩ := h
  have hC : Monotone C := Fin.monotone_iff_le_succ.mpr fun i => (hstep i).choose
  let f := initialCellEmbedding (C 0) e he
  let L' := f.recharacterizedComplex
  let C' i := f.recharacterizedSubcomplex (C i)
  have hC' := hC
  have hconn' := hconn
  let f' := f.recharacterizedEmbedding
  have h₀ : C' 0 = f'.imageSubcomplex := by
    apply SetLike.coe_injective
    exact (initialCellEmbedding_range (C 0) e he).symm
  have hchart :=
    f.recharacterizedEmbedding_characteristic
  have hz : ∀ i : Fin n, KillsPi2
      ⟨Set.inclusion (hC' (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ := fun i => (hstep i).choose_spec.2
  exact ⟨chartedFixedPresChainFS K L' C' hC' hconn' T f' hchart h₀ hz⟩

/-- The base is fixed before any ambient chain is chosen. -/
theorem fixedPresChainsFS_of_original_chains
    (h : ∀ n : ℕ, 1 ≤ n → HasChain K n false) :
    ∀ n : ℕ, Nonempty (PresChainFS (fixedRelators K T) n) := by
  intro n
  cases n with
  | zero =>
      obtain ⟨L, C, e, he, hf, hc, _hs⟩ := h 1 le_rfl
      apply fixedPresChainFS_of_hasChain K T
      refine ⟨L, (fun _ : Fin 1 => C 0), e, he, hf, (fun _ => hc 0), ?_⟩
      intro i
      exact Fin.elim0 i
  | succ n => exact fixedPresChainFS_of_hasChain K T (h (n + 1) (Nat.succ_pos n))

end Whitehead
