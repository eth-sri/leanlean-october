module

public import RequestProject.Bundle12
public import RequestProject.Bundle05
public import RequestProject.Bundle06
public import RequestProject.Bundle11
public import RequestProject.Bundle01
public import RequestProject.Bundle07
public import Mathlib.Data.Fintype.Option
public import RequestProject.Bundle04
public import Mathlib.Topology.Homotopy.Equiv
public import RequestProject.Bundle09
public import RequestProject.Bundle00
public import RequestProject.Bundle08
public import RequestProject.Bundle03
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains.Comb
section
open CategoryTheory
theorem orderNerveRealization_exists_vertex_coherence (P : Type) [PartialOrder P]
    a (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    ∃ k : ∀ p, FundamentalGroupoid.mk (orderNerveRealizationVertex a) ⟶
        FundamentalGroupoid.mk (orderNerveRealizationVertex p),
      ∀ {p q : P} (h : p ≤ q),
        k p ≫ Path.Homotopic.Quotient.mk (orderNerveRealizationEdgePath h) = k q := by
  letI : Nonempty P := ⟨a⟩
  letI := orderNerveRealization_pathConnectedSpace P hconn
  let F := orderNerveRealizationFundamentalFunctor P
  let d := fun p =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath
      (orderNerveRealizationVertex a) (orderNerveRealizationVertex p))
  obtain ⟨k, hk⟩ := orderFunctor_exists_coherent_arrows F a d hconn hsc
  exact ⟨k, fun {p q} h => hk (homOfLE h)⟩

/-- Each point has a radial path from a supporting vertex. The radial path
stays inside every closed star whose corresponding open star contains the point. -/
theorem orderNerveRealization_exists_radial {P : Type} [PartialOrder P]
    x :
    ∃ (p : P) (r : Path (orderNerveRealizationVertex p) x),
      ∀ v, x ∈ orderNerveRealizationOpenStar P v →
        (p ≤ v ∨ v ≤ p) ∧
        Set.range r ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P v) :
          Set (orderNerveRealization P)) := by
  obtain ⟨n, s, z, hz, hx⟩ := orderNerveRealization_interior_cover P x
  obtain ⟨w, hw⟩ := orderNerveRealizationVertex_mem_simplex s.val 0
  let r₀ := (PathConnectedSpace.joined w z).somePath.map
    (orderNerveRealizationSimplex P s.val).hom.continuous
  let r := r₀.cast hw.symm hx.symm
  refine ⟨s.val.obj 0, r, ?_⟩
  intro v hv
  rw [← hx] at hv
  obtain ⟨j, hj⟩ := (orderNerveRealizationSimplex_mem_openStar_iff s.val z hz v).mp hv
  have hall : ∀ i, s.val.obj i ≤ v ∨ v ≤ s.val.obj i := by
    intro i
    rcases le_total i j with h | h
    · exact Or.inl (hj ▸ leOfHom (s.val.map (homOfLE h)))
    · exact Or.inr (hj ▸ leOfHom (s.val.map (homOfLE h)))
  refine ⟨hall 0, ?_⟩
  have hr : Set.range r ⊆ Set.range (orderNerveRealizationSimplex P s.val) := by
    rintro y ⟨t, rfl⟩
    exact ⟨(PathConnectedSpace.joined w z).somePath t, rfl⟩
  exact hr.trans (orderNerveRealizationSimplex_supported (orderNerveVertexStar P v) s.val hall)

open CategoryTheory
theorem orderNerveRealization_simplyConnected (P : Type) [PartialOrder P] [Nonempty P]
    (hconn : IsConnected (orderCx P)) (hsc : SimplyConnected (orderCx P)) :
    SimplyConnectedSpace (orderNerveRealization P) := by
  let a : P := Classical.choice inferInstance
  letI := orderNerveRealization_pathConnectedSpace P hconn
  obtain ⟨k, hk⟩ := orderNerveRealization_exists_vertex_coherence P a hconn hsc
  choose v r hr using (fun x : orderNerveRealization P => orderNerveRealization_exists_radial x)
  let R :=
    fun x => k (v x) ≫ Path.Homotopic.Quotient.mk (r x)
  have hstar (x : orderNerveRealization P) (b : P)
      (hx : x ∈ orderNerveRealizationOpenStar P b) :
      ∃ p : Path (orderNerveRealizationVertex b) x,
        Set.range p ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
          Set (orderNerveRealization P)) ∧
        k b ≫ Path.Homotopic.Quotient.mk p = R x := by
    obtain ⟨hcomp, hrad⟩ := hr x b hx
    have he : ∃ e : Path (orderNerveRealizationVertex b) (orderNerveRealizationVertex (v x)),
        Set.range e ⊆ (orderNerveRealizationSubcomplex P (orderNerveVertexStar P b) :
          Set (orderNerveRealization P)) ∧
        k b ≫ Path.Homotopic.Quotient.mk e = k (v x) := by
      rcases hcomp with h | h
      · refine ⟨(orderNerveRealizationEdgePath h).symm, ?_, ?_⟩
        · simp_all [Path.symm_range, orderNerveRealizationEdgePath_supported]
        · change k b ≫ Groupoid.inv (Path.Homotopic.Quotient.mk
            (orderNerveRealizationEdgePath h)) = k (v x)
          rw [← hk h, Category.assoc, Groupoid.comp_inv, Category.comp_id]
      · exact ⟨orderNerveRealizationEdgePath h,
          orderNerveRealizationEdgePath_supported h b (Or.inl le_rfl) (Or.inr h), hk h⟩
    obtain ⟨e, he, hke⟩ := he
    refine ⟨e.trans (r x), ?_, ?_⟩
    · grind
    · change k b ≫ (Path.Homotopic.Quotient.mk e ≫ Path.Homotopic.Quotient.mk (r x)) = _
      rw [← Category.assoc, hke]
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
      rw [Path.trans_range]
      exact Set.union_subset he (hp.trans (orderNerveRealizationOpenStar_subset_subcomplex b))) hf
    rw [← hke, ← hkf, Category.assoc]
    apply congrArg (fun q => k b ≫ q)
    exact Quotient.sound hh
  have hall {x y : orderNerveRealization P} (p : Path x y) :
      R x ≫ Path.Homotopic.Quotient.mk p = R y := by
    refine FiniteChains.OpenCoverPaths.path_induction
      (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
      (orderNerveRealizationOpenStar_cover P)
      (fun {x y} q => R x ≫ Path.Homotopic.Quotient.mk q = R y) ?_ ?_ ?_ ?_ p
    · intro x
      exact Category.comp_id (R x)
    · intro x y z p q hp hq
      change R x ≫ (Path.Homotopic.Quotient.mk p ≫ Path.Homotopic.Quotient.mk q) = R z
      rw [← Category.assoc, hp, hq]
    · intro x y p q hpq hp
      have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := Quotient.sound hpq
      rwa [← he]
    · exact hlocal
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  have he : (Path.Homotopic.Quotient.mk p : End (FundamentalGroupoid.mk x)) =
      𝟙 (FundamentalGroupoid.mk x) := by
    apply (cancel_epi (R x)).mp
    simpa [Category.comp_id] using hall p
  exact Quotient.exact he

theorem orderNerveRealization_activeVertices_finite_chain {P : Type} [PartialOrder P]
    x :
    {v | x ∈ orderNerveRealizationOpenStar P v}.Finite ∧
      IsChain (· ≤ ·) {v | x ∈ orderNerveRealizationOpenStar P v} := by
  obtain ⟨n, s, z, hz, he⟩ := orderNerveRealization_interior_cover P x
  have hs : {v | x ∈ orderNerveRealizationOpenStar P v} = Set.range s.val.obj := by grind [orderNerveRealizationSimplex_mem_openStar_iff]
  rw [hs]
  refine ⟨Set.finite_range s.val.obj, ?_⟩
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
  rcases le_total i j with hij | hij
  · exact Or.inl (leOfHom (s.val.map (homOfLE hij)))
  · exact Or.inr (leOfHom (s.val.map (homOfLE hij)))

/-- All open vertex stars that contain the entire singular simplex. -/
def orderNerveSingularStarIndices {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) : Set P :=
  {v | ∀ z, σ z ∈ orderNerveRealizationOpenStar P v}

theorem orderNerveSingularStarIndices_chain {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :
    IsChain (· ≤ ·) (orderNerveSingularStarIndices σ) :=
  (orderNerveRealization_activeVertices_finite_chain (σ (stdSimplex.vertex 0))).2.mono
    (fun _ h => h (stdSimplex.vertex 0))

/-- Every star containing a simplex also contains each of its faces. -/
theorem orderNerveSingularStarIndices_face {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    i :
    orderNerveSingularStarIndices σ ⊆
      orderNerveSingularStarIndices (TopologicalSingular.face i σ) := by tauto

/-- The common closed-star subposet of every star containing a singular simplex.
Taking all such stars makes this carrier monotone under passage to faces. -/
def orderNerveSingularCarrier {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) : Set P :=
  {p | ∀ v ∈ orderNerveSingularStarIndices σ, p ≤ v ∨ v ≤ p}

theorem orderNerveSingularCarrier_face {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) (n + 1))
    i :
    orderNerveSingularCarrier (TopologicalSingular.face i σ) ⊆ orderNerveSingularCarrier σ := by
  intro p hp v hv
  exact hp v (orderNerveSingularStarIndices_face σ i hv)

theorem orderNerveSingularStarIndices_subset_carrier {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveSingularCarrier σ := by
  intro p hp v hv
  exact (orderNerveSingularStarIndices_chain σ).total hp hv

/-- The whole singular simplex lies in its genuine supported CW carrier. -/
theorem orderNerveSingularSimplex_mem_carrier {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    z :
    σ z ∈ (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
      Set (orderNerveRealization P)) := by
  intro p hp
  by_contra he
  apply hp
  intro v hv
  by_contra hcomp
  exact he (orderNerveRealizationOpenStar_subset_subcomplex v (hv z) p hcomp)

/-- The carrier of a star-small simplex has a universally comparable vertex,
so its order realization is contractible. -/
theorem orderNerveSingularCarrier_realization_contractible {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    ContractibleSpace (orderNerveRealization (orderNerveSingularCarrier σ)) := by
  obtain ⟨v, hv⟩ := hσ
  let a : orderNerveSingularCarrier σ :=
    ⟨v, orderNerveSingularStarIndices_subset_carrier σ hv⟩
  exact orderNerveRealization_contractible_of_comparable a (fun p => p.property v hv)

theorem orderNerveSingularCarrier_subcomplex_contractible {P : Type} [PartialOrder P] {n}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    ContractibleSpace (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
      Set (orderNerveRealization P)) := by
  letI := orderNerveSingularCarrier_realization_contractible σ hσ
  exact (orderNerveRealizationSubtypeHomeomorph (orderNerveSingularCarrier σ)).symm.contractibleSpace

open TopologicalSingular
def orderSingularCarrierChains {P : Type} [PartialOrder P] {n}
    (σ : Simplex (orderNerveRealization P) n) k :
    Submodule ℤ (Chain (orderNerveRealization P) k) :=
  subChains (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
    Set (orderNerveRealization P)) k

theorem orderSingularCarrierChains_face {P : Type} [PartialOrder P] {n}
    (σ : Simplex (orderNerveRealization P) (n + 1)) i k :
    orderSingularCarrierChains (face i σ) k ≤ orderSingularCarrierChains σ k :=
  subChains_mono (orderNerveRealizationSubcomplex_mono (orderNerveSingularCarrier_face σ i)) k

theorem orderSingularCarrierChains_single {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n) (r : ℤ) :
    Finsupp.single σ r ∈ orderSingularCarrierChains σ n :=
  single_mem_subChains _ n σ r (orderNerveSingularSimplex_mem_carrier σ)

theorem orderSingularCarrierChains_cycle_bounds {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) (k : ℕ)
    (c : Chain (orderNerveRealization P) (k + 1))
    (hc : c ∈ orderSingularCarrierChains σ (k + 1)) (hz : boundary k c = 0) :
    ∃ b,
      b ∈ orderSingularCarrierChains σ (k + 2) ∧ boundary (k + 1) b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact contractible_supported_cycle_bounds _ k c hc hz

theorem orderSingularCarrierChains_zero_bounds {P : Type} [PartialOrder P] {n}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty)
    c
    (hc : c ∈ orderSingularCarrierChains σ 0) (hz : augmentation c = 0) :
    ∃ b,
      b ∈ orderSingularCarrierChains σ 1 ∧ boundary 0 b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact connected_supported_zero_bounds _ c hc hz

open TopologicalSingular
theorem orderCellSingularDecode1List_supported {P : Type} [PartialOrder P]
    A l (hl : l.IsChain (· ≤ ·)) (hv : ∀ p ∈ l, p ∈ A) :
    orderCellSingularChain1 (decodeOrdEdgeList l) ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) 1 := by
  cases l with
  | nil => simp [decodeOrdEdgeList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdEdgeList]
    | cons b l =>
      cases l with
      | cons c l => simp [decodeOrdEdgeList]
      | nil =>
        have hab : a ≤ b := by simpa [List.isChain_cons] using hl
        rw [decodeOrdEdgeList, dif_pos hab, orderCellSingularChain1_single]
        apply single_mem_subChains
        intro z
        apply orderNerveSingularSimplex_supported
        intro i
        fin_cases i
        · tauto
        · tauto

/-- Realizing an increasing one-chain preserves every vertex carrier. -/
theorem orderCellSingularDecode1_supported {P : Type} [PartialOrder P]
    A {c} (hc : c ∈ Nerve.IncOn A) :
    orderCellSingularChain1 (decodeOrdNerve1 c) ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) 1 := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve1_of]
    exact orderCellSingularDecode1List_supported A l hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

theorem orderCellSingularDecode2List_supported {P : Type} [PartialOrder P]
    A l (hl : l.IsChain (· ≤ ·)) (hv : ∀ p ∈ l, p ∈ A) :
    orderCellSingularChain2 (decodeOrdTriList l) ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) 2 := by
  cases l with
  | nil => simp [decodeOrdTriList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTriList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTriList]
      | cons c l =>
        cases l with
        | cons d l => simp [decodeOrdTriList]
        | nil =>
          have habc : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
          rw [decodeOrdTriList, dif_pos habc, orderCellSingularChain2_single]
          apply single_mem_subChains
          intro z
          apply orderNerveSingularSimplex_supported
          intro i
          fin_cases i
          · tauto
          · tauto
          · tauto

/-- Realizing an increasing two-chain preserves every vertex carrier. -/
theorem orderCellSingularDecode2_supported {P : Type} [PartialOrder P]
    A {c} (hc : c ∈ Nerve.IncOn A) :
    orderCellSingularChain2 (decodeOrdNerve2 c) ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) 2 := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve2_of]
    exact orderCellSingularDecode2List_supported A l hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

def orderComparableLower {P : Type*} [PartialOrder P] (v p : P) : P :=
  if p ≤ v then p else v

theorem orderComparableLower_monotone {P : Type*} [PartialOrder P] (v : P) :
    Monotone (orderComparableLower v) := by
  intro a b hab
  by_cases ha : a ≤ v
  · by_cases hb : b ≤ v
    · simp_all [orderComparableLower]
    · simp_all [orderComparableLower]
  · grind [orderComparableLower, hab.trans]

theorem orderComparableLower_le_center {P : Type*} [PartialOrder P] (v p : P) :
    orderComparableLower v p ≤ v := by grind [orderComparableLower]

theorem orderComparableLower_le_self {P : Type*} [PartialOrder P] (v : P)
    (hv : ∀ p, p ≤ v ∨ v ≤ p) (p : P) : orderComparableLower v p ≤ p := by
  by_cases h : p ≤ v
  · simp [orderComparableLower, h]
  · grind [orderComparableLower]

/-- A universally comparable vertex gives explicit augmented nerve fillings
in every degree via the already proved prism contraction. -/
theorem orderNerve_cycle_bounds_of_comparable {P : Type*} [PartialOrder P]
    (v : P) (hv : ∀ p, p ≤ v ∨ v ≤ p)
    {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) (hcycle : Nerve.bdry c = 0) :
    ∃ b ∈ Nerve.Inc P, Nerve.bdry b = c :=
  Nerve.exists_bdry_eq_of_cycle (orderComparableLower v) v
    (orderComparableLower_monotone v) (orderComparableLower_le_self v hv)
    (orderComparableLower_le_center v) hc hcycle

/-- The carrier used for a small singular simplex is also acyclic on the
combinatorial side. Both exactness statements are proved independently. -/
theorem orderNerveSingularCarrier_nerve_acyclic {P : Type} [PartialOrder P] {n : ℕ}
    (σ : TopologicalSingular.Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) :
    Nerve.AcyclicIn (orderNerveSingularCarrier σ) := by
  obtain ⟨v, hv⟩ := hσ
  have hv' := orderNerveSingularStarIndices_subset_carrier σ hv
  apply Nerve.acyclicIn_of_subtype (orderNerveSingularCarrier σ) ⟨v, hv'⟩
  intro c hc hcycle
  exact orderNerve_cycle_bounds_of_comparable
    (⟨v, hv'⟩ : orderNerveSingularCarrier σ) (fun p => p.property v hv) hc hcycle

open SingularSubdivision
abbrev OrderSmallSimplex (P : Type) [PartialOrder P] (n : ℕ) :=
  {σ : TopologicalSingular.Simplex (orderNerveRealization P) n //
    (orderNerveSingularStarIndices σ).Nonempty}

/-- The small-chain submodule is genuinely free on the small singular simplices. -/
def orderSmallChainEquiv (P : Type) [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n ≃ₗ[ℤ] (OrderSmallSimplex P n →₀ ℤ) :=
  Finsupp.supportedEquivFinsupp _

def orderSmallSimplexFace {P : Type} [PartialOrder P] {n}
    (i : Fin (n + 2)) (σ : OrderSmallSimplex P (n + 1)) : OrderSmallSimplex P n :=
  ⟨TopologicalSingular.face i σ.val, by
    obtain ⟨v, hv⟩ := σ.property
    exact ⟨v, orderNerveSingularStarIndices_face σ.val i hv⟩⟩

def orderSmallSingle {P : Type} [PartialOrder P] {n}
    (σ : OrderSmallSimplex P n) (r : ℤ) : smallChains (orderNerveRealizationOpenStar P) n :=
  ⟨Finsupp.single σ.val r, Finsupp.single_mem_supported ℤ r σ.property⟩

theorem orderSmallChainEquiv_symm_single {P : Type} [PartialOrder P] {n}
    (σ : OrderSmallSimplex P n) r :
    (orderSmallChainEquiv P n).symm (Finsupp.single σ r) = orderSmallSingle σ r := by
  apply Subtype.ext
  exact Finsupp.supportedEquivFinsupp_symm_single _ σ r

/-- The free small-chain basis has the actual alternating singular differential. -/
theorem orderSmallSingle_boundary {P : Type} [PartialOrder P] {n}
    (σ : OrderSmallSimplex P (n + 1)) r :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • orderSmallSingle (orderSmallSimplexFace i σ) r := by
  apply Subtype.ext
  change TopologicalSingular.boundary n (Finsupp.single σ.val r) = _
  simp only [TopologicalSingular.boundary_single, Submodule.coe_sum, Submodule.coe_smul]
  rfl

theorem orderSmallSingle_spans {P : Type} [PartialOrder P] {n}
    {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (f g : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] M)
    (h : ∀ σ : OrderSmallSimplex P n, f (orderSmallSingle σ 1) = g (orderSmallSingle σ 1)) :
    f = g := by
  apply LinearMap.ext
  intro c
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have he : f.comp (orderSmallChainEquiv P n).symm.toLinearMap =
      g.comp (orderSmallChainEquiv P n).symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro σ r
    have hs : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hs, map_smul, map_smul]
    congr 1
    simpa [LinearMap.comp_apply, LinearEquiv.coe_coe, orderSmallChainEquiv_symm_single] using h σ
  simp_all

/-- The basis carriers decrease along every face. -/
theorem orderSmallSimplexFace_carrier {P : Type} [PartialOrder P] {n}
    i (σ : OrderSmallSimplex P (n + 1)) :
    orderNerveSingularCarrier (orderSmallSimplexFace i σ).val ⊆ orderNerveSingularCarrier σ.val :=
  orderNerveSingularCarrier_face σ.val i
def orderSmallChosenVertex {P : Type} [PartialOrder P] {n}
    (σ : OrderSmallSimplex P n) : P := σ.property.choose

theorem orderSmallChosenVertex_mem {P : Type} [PartialOrder P] {n}
    (σ : OrderSmallSimplex P n) :
    orderSmallChosenVertex σ ∈ orderNerveSingularCarrier σ.val :=
  orderNerveSingularStarIndices_subset_carrier σ.val σ.property.choose_spec

/-- The comparison begins by choosing a vertex of a star containing each point. -/
def orderSmallToNerve0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ (fun σ : OrderSmallSimplex P 0 =>
    FreeAbelianGroup.of [orderSmallChosenVertex σ])).comp (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallToNerve0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) (r : ℤ) :
    orderSmallToNerve0 (orderSmallSingle σ r) = r • FreeAbelianGroup.of [orderSmallChosenVertex σ] := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single]

theorem orderSmallToNerve0_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallToNerve0 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve0_single, one_smul]
  apply Nerve.of_mem_incOn (by simp)
  intro p hp
  have hp' : p = orderSmallChosenVertex σ := by simpa using hp
  rw [hp']
  exact orderSmallChosenVertex_mem σ

theorem orderSmallToNerve0_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    Nerve.lengthProjection 1 (orderSmallToNerve0 c) = orderSmallToNerve0 c := by
  have he : (Nerve.lengthProjection 1).toIntLinearMap.comp orderSmallToNerve0 =
      (orderSmallToNerve0 : smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    intro σ
    simp [orderSmallToNerve0_single]
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve0_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    Nerve.bdry (orderSmallToNerve0 c) = augmentation c.val • FreeAbelianGroup.of ([] : List P) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve0 =
      (augmentation.comp (smallChains (orderNerveRealizationOpenStar P) 0).subtype).smulRight
        (FreeAbelianGroup.of ([] : List P)) := by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry (orderSmallToNerve0 (orderSmallSingle σ 1)) =
      augmentation (Finsupp.single σ.val 1) • FreeAbelianGroup.of ([] : List P)
    rw [orderSmallToNerve0_single, one_smul, augmentation_single, one_smul, Nerve.bdry_of]
    simp [Nerve.bdryOn]
  exact DFunLike.congr_fun he c

/-- Each small one-simplex has an actual nerve filling of its already assigned
endpoint boundary, supported in its own carrier. -/
theorem orderSmallOneFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    ∃ b, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection 2 b = b ∧ Nerve.bdry b =
        orderSmallToNerve0 (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1)) := by
  let c := orderSmallToNerve0
    (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1))
  have hc : c ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
    dsimp only [c]
    rw [orderSmallSingle_boundary, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
      (orderSmallToNerve0_single_carrier (orderSmallSimplexFace i σ))
  have hcycle : Nerve.bdry c = 0 := by
    rw [orderSmallToNerve0_boundary]
    erw [augmentation_boundary, zero_smul]
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property c hc hcycle
  refine ⟨Nerve.lengthProjection 2 b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact orderSmallToNerve0_length _

def orderSmallOneFill {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) : Nerve.Ch P := (orderSmallOneFill_exists σ).choose

def orderSmallToNerve1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ orderSmallOneFill).comp (orderSmallChainEquiv P 1).toLinearMap

theorem orderSmallToNerve1_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) r :
    orderSmallToNerve1 (orderSmallSingle σ r) = r • orderSmallOneFill σ := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single]

/-- The constructed low-degree map commutes with the actual singular differential. -/
theorem orderSmallToNerve1_boundary {P : Type} [PartialOrder P]
    c :
    Nerve.bdry (orderSmallToNerve1 c) =
      orderSmallToNerve0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve1 =
      orderSmallToNerve0.comp (smallBoundary (orderNerveRealizationOpenStar P) 0) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve1_single, one_smul]
    exact (orderSmallOneFill_exists σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

end

section
open TopologicalSingular SingularSubdivision
variable {P : Type} [PartialOrder P]
structure OrderSmallNerveStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 1) (map c) = map c
  closed_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    Nerve.bdry (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) = 0

def orderSmallNerveStageZero : OrderSmallNerveStage P 0 where
  map := orderSmallToNerve0
  carrier := orderSmallToNerve0_single_carrier
  homogeneous := orderSmallToNerve0_length
  closed_boundary c := by
    rw [orderSmallToNerve0_boundary]
    change augmentation (boundary 0 c.val) • _ = 0
    rw [augmentation_boundary, zero_smul]

theorem orderSmallNerveBoundary_carrier {n}
    (f : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ τ : OrderSmallSimplex P n,
      f (orderSmallSingle τ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier τ.val))
    (σ : OrderSmallSimplex P (n + 1)) :
    f (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallSingle_boundary, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
    (hf (orderSmallSimplexFace i σ))

/-- Every new simplex can be filled in its own acyclic order carrier. -/
theorem orderSmallNerveStage_fill {n} (s : OrderSmallNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b =
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property _
    (orderSmallNerveBoundary_carrier s.map s.carrier σ) (s.closed_boundary _)
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact s.homogeneous _

def orderSmallNerveStageNextMap {n} (s : OrderSmallNerveStage P n) :
    smallChains (orderNerveRealizationOpenStar P) (n + 1) →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallNerveStage_fill s σ).choose)).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderSmallNerveStageNextMap_single {n} s
    (σ : OrderSmallSimplex P (n + 1)) :
    orderSmallNerveStageNextMap s (orderSmallSingle σ 1) =
      (orderSmallNerveStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P (n + 1) =>
    (orderSmallNerveStage_fill s τ).choose))
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallNerveStageNextMap_boundary {n} s
    c :
    Nerve.bdry (orderSmallNerveStageNextMap s c) =
      s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : Nerve.bdry.toIntLinearMap.comp (orderSmallNerveStageNextMap s) =
      s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry (orderSmallNerveStageNextMap s (orderSmallSingle σ 1)) = _
    rw [orderSmallNerveStageNextMap_single]
    exact (orderSmallNerveStage_fill s σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderSmallNerveStageNext {n} (s : OrderSmallNerveStage P n) :
    OrderSmallNerveStage P (n + 1) where
  map := orderSmallNerveStageNextMap s
  carrier σ := by
    rw [orderSmallNerveStageNextMap_single]
    exact (orderSmallNerveStage_fill s σ).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 2)).toIntLinearMap.comp
        (orderSmallNerveStageNextMap s) = orderSmallNerveStageNextMap s := by
      apply orderSmallSingle_spans
      intro σ
      change Nerve.lengthProjection (n + 2)
        (orderSmallNerveStageNextMap s (orderSmallSingle σ 1)) = _
      rw [orderSmallNerveStageNextMap_single]
      exact (orderSmallNerveStage_fill s σ).choose_spec.2.1
    exact DFunLike.congr_fun he c
  closed_boundary c := by
    rw [orderSmallNerveStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    change smallBoundary (orderNerveRealizationOpenStar P) n
      (smallBoundary (orderNerveRealizationOpenStar P) (n + 1) c) = 0 at hd
    rw [hd, map_zero]

/-- A carried approximation exists simultaneously in all dimensions. -/
def orderSmallNerveStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderSmallNerveStage P n
  | 0 => orderSmallNerveStageZero
  | n + 1 => orderSmallNerveStageNext (orderSmallNerveStage P n)

def orderSmallToNerve (P : Type) [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderSmallNerveStage P n).map

theorem orderSmallToNerve_carrier n (σ : OrderSmallSimplex P n) :
    orderSmallToNerve P n (orderSmallSingle σ 1) ∈
      Nerve.IncOn (orderNerveSingularCarrier σ.val) :=
  (orderSmallNerveStage P n).carrier σ

theorem orderSmallToNerve_length n
    c :
    Nerve.lengthProjection (n + 1) (orderSmallToNerve P n c) = orderSmallToNerve P n c :=
  (orderSmallNerveStage P n).homogeneous c

theorem orderSmallToNerve_boundary n
    c :
    Nerve.bdry (orderSmallToNerve P (n + 1) c) =
      orderSmallToNerve P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderSmallNerveStageNextMap_boundary (orderSmallNerveStage P n) c

theorem orderSmallToNerve_mem_inc n
    c :
    orderSmallToNerve P n c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  induction d using Finsupp.induction_linear with
  | single σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hr, map_smul, map_smul, orderSmallChainEquiv_symm_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallToNerve_carrier n σ)) r
  | _ => aesop
end

section
open TopologicalSingular SingularSubdivision
theorem orderSmallToNerve1_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallToNerve1 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve1_single, one_smul]
  exact (orderSmallOneFill_exists σ).choose_spec.1

theorem orderSmallToNerve1_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 1) :
    Nerve.lengthProjection 2 (orderSmallToNerve1 c) = orderSmallToNerve1 c := by
  have he : (Nerve.lengthProjection 2).toIntLinearMap.comp orderSmallToNerve1 =
      (orderSmallToNerve1 : smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve1_single, one_smul]
    exact (orderSmallOneFill_exists σ).choose_spec.2.1
  exact DFunLike.congr_fun he c

/-- The boundary assigned to a small two-simplex has an actual triangle
filling in its own carrier. -/
theorem orderSmallTwoFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    ∃ b, b ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) ∧
      Nerve.lengthProjection 3 b = b ∧ Nerve.bdry b =
        orderSmallToNerve1 (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) := by
  let c := orderSmallToNerve1
    (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1))
  have hc : c ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
    dsimp only [c]
    rw [orderSmallSingle_boundary, map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact Nerve.incOn_mono (fun _ hp => orderSmallSimplexFace_carrier i σ hp)
      (orderSmallToNerve1_single_carrier (orderSmallSimplexFace i σ))
  have hcycle : Nerve.bdry c = 0 := by
    rw [orderSmallToNerve1_boundary]
    have he : smallBoundary (orderNerveRealizationOpenStar P) 0
        (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) = 0 :=
      DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) 0)
        (orderSmallSingle σ 1)
    rw [he, map_zero]
  obtain ⟨b, hb, he⟩ := orderNerveSingularCarrier_nerve_acyclic σ.val σ.property c hc hcycle
  refine ⟨Nerve.lengthProjection 3 b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact orderSmallToNerve1_length _

def orderSmallTwoFill {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) : Nerve.Ch P := (orderSmallTwoFill_exists σ).choose

def orderSmallToNerve2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ orderSmallTwoFill).comp (orderSmallChainEquiv P 2).toLinearMap

theorem orderSmallToNerve2_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) r :
    orderSmallToNerve2 (orderSmallSingle σ r) = r • orderSmallTwoFill σ := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallToNerve2, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single]

theorem orderSmallToNerve2_boundary {P : Type} [PartialOrder P]
    c :
    Nerve.bdry (orderSmallToNerve2 c) =
      orderSmallToNerve1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  have he : Nerve.bdry.toIntLinearMap.comp orderSmallToNerve2 =
      orderSmallToNerve1.comp (smallBoundary (orderNerveRealizationOpenStar P) 1) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve2_single, one_smul]
    exact (orderSmallTwoFill_exists σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve2_length {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 2) :
    Nerve.lengthProjection 3 (orderSmallToNerve2 c) = orderSmallToNerve2 c := by
  have he : (Nerve.lengthProjection 3).toIntLinearMap.comp orderSmallToNerve2 =
      (orderSmallToNerve2 : smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Nerve.Ch P) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
      orderSmallToNerve2_single, one_smul]
    exact (orderSmallTwoFill_exists σ).choose_spec.2.1
  exact DFunLike.congr_fun he c

theorem orderSmallToNerve2_mem_inc {P : Type} [PartialOrder P]
    c : orderSmallToNerve2 c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P 2).symm.surjective c
  induction d using Finsupp.induction_linear with
  | single σ r =>
    rw [orderSmallChainEquiv_symm_single, orderSmallToNerve2_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallTwoFill_exists σ).choose_spec.1) r

  | _ => aesop
/-- A concrete order-cell two-chain assigned to each star-small singular chain. -/
def orderSmallCellularApproximation2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] (OrdTri P →₀ ℤ) :=
  decodeOrdNerve2.toIntLinearMap.comp orderSmallToNerve2

/-- The assigned order-cell chain is a cycle whenever the original small
singular chain is a cycle. Homological comparison still requires a homotopy. -/
theorem orderSmallCellularApproximation2_cycle {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 2)
    (hc : smallBoundary (orderNerveRealizationOpenStar P) 1 c = 0) :
    bdry2 (orderCx P) (orderSmallCellularApproximation2 c) = 0 := by
  apply (ordNerveChain2_cycle_iff _).mp
  erw [ordNerveChain2_decode (orderSmallToNerve2_mem_inc c), orderSmallToNerve2_length,
    orderSmallToNerve2_boundary, hc, map_zero]

theorem orderSmallToNerve2_single_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallToNerve2 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveSingularCarrier σ.val) := by
  rw [orderSmallToNerve2_single, one_smul]
  exact (orderSmallTwoFill_exists σ).choose_spec.1
def orderSmallCellularApproximation0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] (P →₀ ℤ) :=
  decodeOrdNerve0.toIntLinearMap.comp orderSmallToNerve0

def orderSmallCellularApproximation1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] (OrdEdge P →₀ ℤ) :=
  decodeOrdNerve1.toIntLinearMap.comp orderSmallToNerve1

theorem orderSmallCellularApproximation0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) r :
    orderSmallCellularApproximation0 (orderSmallSingle σ r) =
      Finsupp.single (orderSmallChosenVertex σ) r := by
  change decodeOrdNerve0 (orderSmallToNerve0 (orderSmallSingle σ r)) = _
  rw [orderSmallToNerve0_single, map_zsmul, decodeOrdNerve0_of]
  simp [decodeOrdVertexList]

theorem orderSmallToNerve1_mem_inc {P : Type} [PartialOrder P]
    c : orderSmallToNerve1 c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P 1).symm.surjective c
  induction d using Finsupp.induction_linear with
  | single σ r =>
    rw [orderSmallChainEquiv_symm_single, orderSmallToNerve1_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderSmallOneFill_exists σ).choose_spec.1) r

  | _ => aesop
theorem orderSmallCellularApproximation1_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 1) :
    bdry1 (orderCx P) (orderSmallCellularApproximation1 c) =
      orderSmallCellularApproximation0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  apply ordNerveChain0_injective
  rw [ordNerveChain0_bdry1]
  change Nerve.bdry (ordNerveChain1 (decodeOrdNerve1 (orderSmallToNerve1 c))) =
    ordNerveChain0 (decodeOrdNerve0 (orderSmallToNerve0 _))
  rw [ordNerveChain1_decode (orderSmallToNerve1_mem_inc c), orderSmallToNerve1_length,
    orderSmallToNerve1_boundary, ordNerveChain0_decode, orderSmallToNerve0_length]

theorem orderSmallCellularApproximation2_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 2) :
    bdry2 (orderCx P) (orderSmallCellularApproximation2 c) =
      orderSmallCellularApproximation1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  apply ordNerveChain1_injective
  rw [ordNerveChain1_bdry2]
  erw [ordNerveChain2_decode (orderSmallToNerve2_mem_inc c), orderSmallToNerve2_length,
    orderSmallToNerve2_boundary, ordNerveChain1_decode (orderSmallToNerve1_mem_inc _),
    orderSmallToNerve1_length]


open CategoryTheory TopologicalSingular
def orderSmallVertexSimplex {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) : Simplex (orderNerveRealization P) 0 :=
  orderNerveSingularSimplex (ComposableArrows.mk₀ (orderSmallChosenVertex σ))

theorem orderSmallVertexSimplex_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) r :
    Finsupp.single (orderSmallVertexSimplex σ) r ∈ orderSingularCarrierChains σ.val 0 := by
  apply single_mem_subChains
  intro z
  apply orderNerveSingularSimplex_supported
  intro i
  fin_cases i
  exact orderSmallChosenVertex_mem σ

def orderSmallSingularApproximation0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Chain (orderNerveRealization P) 0 :=
  (Finsupp.linearCombination ℤ (fun σ => Finsupp.single (orderSmallVertexSimplex σ) 1)).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallSingularApproximation0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallSingularApproximation0 (orderSmallSingle σ 1) =
      Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallSingularApproximation0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul]

/-- The first comparison homotopy stays inside the simplex's actual CW carrier. -/
theorem orderSmallHomotopyZeroFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    ∃ b, b ∈ orderSingularCarrierChains σ.val 1 ∧
      boundary 0 b = Finsupp.single σ.val 1 - Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  apply orderSingularCarrierChains_zero_bounds σ.val σ.property
  · simp [Submodule.sub_mem, orderSingularCarrierChains_single, orderSmallVertexSimplex_carrier]
  · simp

def orderSmallHomotopy0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Chain (orderNerveRealization P) 1 :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyZeroFill_exists σ).choose)).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallHomotopy0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallHomotopy0 (orderSmallSingle σ 1) = (orderSmallHomotopyZeroFill_exists σ).choose := by
  rw [← orderSmallChainEquiv_symm_single]
  simp [orderSmallHomotopy0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Finsupp.linearCombination_single, one_smul]

theorem orderSmallHomotopy0_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallHomotopy0 (orderSmallSingle σ 1) ∈ orderSingularCarrierChains σ.val 1 := by
  rw [orderSmallHomotopy0_single]
  grind

theorem orderSmallHomotopy0_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    boundary 0 (orderSmallHomotopy0 c) = c.val - orderSmallSingularApproximation0 c := by
  have he : (boundary 0).comp orderSmallHomotopy0 =
      (smallChains (orderNerveRealizationOpenStar P) 0).subtype - orderSmallSingularApproximation0 := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy0_single,
      orderSmallSingularApproximation0_single]
    exact (orderSmallHomotopyZeroFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c
def orderCellSingularChain0 {P : Type} [PartialOrder P] :
    (P →₀ ℤ) →ₗ[ℤ] Chain (orderNerveRealization P) 0 :=
  Finsupp.lmapDomain ℤ ℤ (fun p => orderNerveSingularSimplex (ComposableArrows.mk₀ p))

theorem orderCellSingularChain0_single {P : Type} [PartialOrder P] (p : P) (r : ℤ) :
    orderCellSingularChain0 (Finsupp.single p r) =
      Finsupp.single (orderNerveSingularSimplex (ComposableArrows.mk₀ p)) r :=
  Finsupp.mapDomain_single

/-- The realized oriented edge has its target minus its source as boundary. -/
theorem orderCellSingularChain1_boundary {P : Type} [PartialOrder P] (c : OrdEdge P →₀ ℤ) :
    boundary 0 (orderCellSingularChain1 c) = orderCellSingularChain0 (P := P) (bdry1 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | single e r =>
    have h0 : (nerve P).δ (0 : Fin 2) (ordEdgeNerveEquiv P e) =
        ComposableArrows.mk₀ e.val.2 := by
      apply CategoryTheory.Functor.ext (fun i => by fin_cases i; rfl)
    have h1 : (nerve P).δ (1 : Fin 2) (ordEdgeNerveEquiv P e) =
        ComposableArrows.mk₀ e.val.1 := by
      apply CategoryTheory.Functor.ext (fun i => by fin_cases i; rfl)
    rw [orderCellSingularChain1_single, boundary_single, Fin.sum_univ_two]
    simp [orderNerveSingularSimplex_face, h0, h1, pow_zero, pow_one, one_smul, neg_smul]
    rw [bdry1_single, map_smul, map_sub,
      orderCellSingularChain0_single, orderCellSingularChain0_single]
    simp [orderCx, sub_eq_add_neg]

  | _ => simp_all
theorem orderSmallSingularApproximation0_realization {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    orderCellSingularChain0 (orderSmallCellularApproximation0 c) =
      orderSmallSingularApproximation0 c := by
  have he : orderCellSingularChain0.comp orderSmallCellularApproximation0 =
      (orderSmallSingularApproximation0 : smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] _) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, orderSmallCellularApproximation0_single,
      orderCellSingularChain0_single, orderSmallSingularApproximation0_single]
    rfl
  exact DFunLike.congr_fun he c


def orderSmallSingularApproximation1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Chain (orderNerveRealization P) 1 :=
  orderCellSingularChain1.comp orderSmallCellularApproximation1

def orderSmallSingularApproximation2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Chain (orderNerveRealization P) 2 :=
  orderCellSingularChain2.comp orderSmallCellularApproximation2

theorem orderSmallSingularApproximation1_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 1) :
    boundary 0 (orderSmallSingularApproximation1 c) =
      orderSmallSingularApproximation0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  erw [orderCellSingularChain1_boundary, orderSmallCellularApproximation1_boundary,
    orderSmallSingularApproximation0_realization]

theorem orderSmallSingularApproximation2_boundary {P : Type} [PartialOrder P]
    c :
    boundary 1 (orderSmallSingularApproximation2 c) =
      orderSmallSingularApproximation1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  erw [orderCellSingularChain2_boundary, orderSmallCellularApproximation2_boundary]
  rfl

theorem orderSmallSingularApproximation1_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallSingularApproximation1 (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val 1 :=
  orderCellSingularDecode1_supported _ (orderSmallToNerve1_single_carrier σ)

theorem orderSmallSingularApproximation2_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallSingularApproximation2 (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val 2 := by
  exact orderCellSingularDecode2_supported _ (orderSmallToNerve2_single_carrier σ)

/-- A carried linear map sends every simplex boundary into the parent carrier. -/
theorem orderSmallBoundary_map_carrier {P : Type} [PartialOrder P] {n k : ℕ}
    (H : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Chain (orderNerveRealization P) k)
    (hH : ∀ τ : OrderSmallSimplex P n,
      H (orderSmallSingle τ 1) ∈ orderSingularCarrierChains τ.val k)
    (σ : OrderSmallSimplex P (n + 1)) :
    H (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      orderSingularCarrierChains σ.val k := by
  rw [orderSmallSingle_boundary, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  exact orderSingularCarrierChains_face σ.val i k (hH (orderSmallSimplexFace i σ))
theorem orderSmallHomotopyOneFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    ∃ b, b ∈ orderSingularCarrierChains σ.val 2 ∧
      boundary 1 b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation1 (orderSmallSingle σ 1) -
        orderSmallHomotopy0 (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property 0
  · simp [Submodule.sub_mem, orderSingularCarrierChains_single, orderSmallSingularApproximation1_carrier, orderSmallBoundary_map_carrier, orderSmallHomotopy0_carrier]
  · rw [map_sub, map_sub, orderSmallSingularApproximation1_boundary, orderSmallHomotopy0_boundary]
    exact sub_self _

def orderSmallHomotopy1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Chain (orderNerveRealization P) 2 :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyOneFill_exists σ).choose)).comp
    (orderSmallChainEquiv P 1).toLinearMap

theorem orderSmallHomotopy1_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallHomotopy1 (orderSmallSingle σ 1) = (orderSmallHomotopyOneFill_exists σ).choose := by
  have he := (orderSmallChainEquiv P 1).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P 1 =>
    (orderSmallHomotopyOneFill_exists τ).choose))
      ((orderSmallChainEquiv P 1) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopy1_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallHomotopy1 (orderSmallSingle σ 1) ∈ orderSingularCarrierChains σ.val 2 := by
  rw [orderSmallHomotopy1_single]
  grind

theorem orderSmallHomotopy1_boundary {P : Type} [PartialOrder P]
    c :
    boundary 1 (orderSmallHomotopy1 c) = c.val - orderSmallSingularApproximation1 c -
      orderSmallHomotopy0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  have he : (boundary 1).comp orderSmallHomotopy1 =
      (smallChains (orderNerveRealizationOpenStar P) 1).subtype - orderSmallSingularApproximation1 -
        orderSmallHomotopy0.comp (smallBoundary (orderNerveRealizationOpenStar P) 0) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy1_single]
    exact (orderSmallHomotopyOneFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c

theorem orderSmallHomotopyTwoFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    ∃ b, b ∈ orderSingularCarrierChains σ.val 3 ∧
      boundary 2 b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation2 (orderSmallSingle σ 1) -
        orderSmallHomotopy1 (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property 1
  · simp [Submodule.sub_mem, orderSingularCarrierChains_single, orderSmallSingularApproximation2_carrier, orderSmallBoundary_map_carrier, orderSmallHomotopy1_carrier]
  · rw [map_sub, map_sub, orderSmallSingularApproximation2_boundary, orderSmallHomotopy1_boundary]
    have hd : smallBoundary (orderNerveRealizationOpenStar P) 0
        (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) = 0 :=
      DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) 0)
        (orderSmallSingle σ 1)
    rw [hd, map_zero, sub_zero]
    exact sub_self _

def orderSmallHomotopy2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Chain (orderNerveRealization P) 3 :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyTwoFill_exists σ).choose)).comp
    (orderSmallChainEquiv P 2).toLinearMap

theorem orderSmallHomotopy2_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallHomotopy2 (orderSmallSingle σ 1) = (orderSmallHomotopyTwoFill_exists σ).choose := by
  have he := (orderSmallChainEquiv P 2).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P 2 =>
    (orderSmallHomotopyTwoFill_exists τ).choose))
      ((orderSmallChainEquiv P 2) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopy2_boundary {P : Type} [PartialOrder P]
    c :
    boundary 2 (orderSmallHomotopy2 c) = c.val - orderSmallSingularApproximation2 c -
      orderSmallHomotopy1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  have he : (boundary 2).comp orderSmallHomotopy2 =
      (smallChains (orderNerveRealizationOpenStar P) 2).subtype - orderSmallSingularApproximation2 -
        orderSmallHomotopy1.comp (smallBoundary (orderNerveRealizationOpenStar P) 1) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy2_single]
    exact (orderSmallHomotopyTwoFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c

/-- Realizing the cellular approximation preserves the actual singular class
of every star-small two-cycle. -/
theorem orderSmallCellularApproximation2_homologous {P : Type} [PartialOrder P]
    c
    (hc : smallBoundary (orderNerveRealizationOpenStar P) 1 c = 0) :
    ∃ b,
      boundary 2 b = c.val - orderCellSingularChain2 (orderSmallCellularApproximation2 c) := by
  refine ⟨orderSmallHomotopy2 c, ?_⟩
  rw [orderSmallHomotopy2_boundary, hc, map_zero, sub_zero]
  rfl

theorem orderNerveRealization_twoCycle_cellularRepresentative {P : Type} [PartialOrder P]
    c (hc : boundary 1 c = 0) :
    ∃ z, bdry2 (orderCx P) z = 0 ∧
      ∃ b, boundary 2 b = c - orderCellSingularChain2 z := by
  obtain ⟨d, hd, hz, a, ha⟩ := orderNerveRealization_exists_small_cycle P 1 c hc
  let d' : smallChains (orderNerveRealizationOpenStar P) 2 := ⟨d, hd⟩
  have hd' : smallBoundary (orderNerveRealizationOpenStar P) 1 d' = 0 := Subtype.ext hz
  obtain ⟨b, hb⟩ := orderSmallCellularApproximation2_homologous d' hd'
  refine ⟨orderSmallCellularApproximation2 d', orderSmallCellularApproximation2_cycle d' hd',
    b - a, ?_⟩
  rw [map_sub, hb, ha]
  abel


open CategoryTheory AlgebraicTopology
theorem orderNerveExplicitSingularH2_epi (P : Type) [PartialOrder P] :
    Epi (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) 2) := by
  apply shortComplex_homologyMap_epi_of_representatives
  intro c hc
  change ((complex (orderNerveRealization P)).d 2 ((ComplexShape.down ℕ).next 2)) c = 0 at hc
  rw [ChainComplex.next_nat_succ, complex_d] at hc
  obtain ⟨z, hz, b, hb⟩ := orderNerveRealization_twoCycle_cellularRepresentative c hc
  refine ⟨Finsupp.mapDomain (ordTriNerveEquiv P) z, ?_, ?_⟩
  · change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d 2
      ((ComplexShape.down ℕ).next 2) _ = 0
    rw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq]
    erw [mathlibOrderNerve_d2, hz, Finsupp.mapDomain_zero]
  · change ∃ a,
      (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev 2) 2 a = _
    erw [ChainComplex.prev]
    refine ⟨b, ?_⟩
    erw [complex_d]
    exact hb

theorem orderNerveSingularH2Comparison_factor (P : Type) [PartialOrder P] :
    orderNerveSingularH2Comparison P =
      HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) 2 ≫
        (homologyMathlibIso (orderNerveRealization P) 2).hom := by
  have he : orderNerveExplicitSingularMap P ≫ (complexMathlibIso (orderNerveRealization P)).hom =
      orderNerveRealizationChainComparison P ≫
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom := by
    simp [orderNerveExplicitSingularMap, complexMathlibIso, Category.assoc]
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveRealizationChainComparison P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveExplicitSingularMap P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (complexMathlibIso (orderNerveRealization P)).hom
  grind

theorem orderNerveSingularH2Comparison_epi (P : Type) [PartialOrder P] :
    Epi (orderNerveSingularH2Comparison P) := by
  rw [orderNerveSingularH2Comparison_factor]
  letI := orderNerveExplicitSingularH2_epi P
  infer_instance

theorem orderCellSingularH2Map_surjective (P : Type) [PartialOrder P] :
    Function.Surjective (orderCellSingularH2Map P) := by
  intro x
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp (orderNerveSingularH2Comparison_epi P) x
  obtain ⟨z, rfl⟩ := (mathlibOrderNerveComplexH2Equiv P).surjective y
  exact ⟨z, hy⟩

/-- A zero cellular pushdown annihilates every actual singular second-homology
class, without any remaining comparison-image hypothesis. -/
theorem orderNerveSingularH2Map_zero_of_orderH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0 := by
  letI := orderNerveSingularH2Comparison_epi P
  apply (cancel_epi (orderNerveSingularH2Comparison P)).mp
  rw [orderNerveSingularH2Comparison_pushdown_zero f hf hzero, Limits.comp_zero]

variable {P : Type} [PartialOrder P]
def orderNerveTightCarrier {n} (σ : Simplex (orderNerveRealization P) n) : Set P :=
  {p | (∃ z, σ z ∈ orderNerveRealizationOpenStar P p) ∧ p ∈ orderNerveSingularCarrier σ}

theorem orderNerveTightCarrier_face {n} (σ : Simplex (orderNerveRealization P) (n + 1))
    i : orderNerveTightCarrier (face i σ) ⊆ orderNerveTightCarrier σ := by
  rintro p ⟨⟨z, hz⟩, hp⟩
  exact ⟨⟨_, hz⟩, orderNerveSingularCarrier_face σ i hp⟩

theorem orderNerveStarIndices_subset_tight {n} (σ : Simplex (orderNerveRealization P) n) :
    orderNerveSingularStarIndices σ ⊆ orderNerveTightCarrier σ := by
  intro p hp
  exact ⟨⟨stdSimplex.vertex 0, hp _⟩, orderNerveSingularStarIndices_subset_carrier σ hp⟩

theorem orderNerveTightCarrier_acyclic {n : ℕ} (σ : OrderSmallSimplex P n) :
    Nerve.AcyclicIn (orderNerveTightCarrier σ.val) := by
  obtain ⟨v, hv⟩ := σ.property
  have hv' := orderNerveStarIndices_subset_tight σ.val hv
  apply Nerve.acyclicIn_of_subtype _ ⟨v, hv'⟩
  intro c hc hz
  exact orderNerve_cycle_bounds_of_comparable
    (⟨v, hv'⟩ : orderNerveTightCarrier σ.val) (fun p => p.property.2 v hv) hc hz

theorem orderNerveTightCarrier_subset {n} (σ : Simplex (orderNerveRealization P) n)
    A (hσ : ∀ z, σ z ∈ orderNerveRealizationSubcomplex P A) :
    orderNerveTightCarrier σ ⊆ A := by
  rintro p ⟨⟨z, hz⟩, _⟩
  by_contra hp
  have he := hσ z p hp
  change 0 < orderNerveRealizationCoordinates P (σ z) p at hz
  simp_all

theorem orderSmallToNerve0_tight (σ : OrderSmallSimplex P 0) :
    orderSmallToNerve0 (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveTightCarrier σ.val) := by
  rw [orderSmallToNerve0_single, one_smul]
  apply Nerve.of_mem_incOn (by simp)
  intro p hp
  have hp' : p = orderSmallChosenVertex σ := by simpa using hp
  rw [hp']
  exact orderNerveStarIndices_subset_tight σ.val σ.property.choose_spec
structure OrderTightNerveStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ Nerve.IncOn (orderNerveTightCarrier σ.val)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 1) (map c) = map c
  closed_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    Nerve.bdry (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) = 0

def orderTightNerveStageZero : OrderTightNerveStage P 0 where
  map := orderSmallToNerve0
  carrier := orderSmallToNerve0_tight
  homogeneous := orderSmallToNerve0_length
  closed_boundary c := by
    rw [orderSmallToNerve0_boundary]
    change augmentation (boundary 0 c.val) • _ = 0
    rw [augmentation_boundary, zero_smul]

theorem orderTightNerveBoundary_carrier {n}
    (f : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ τ : OrderSmallSimplex P n,
      f (orderSmallSingle τ 1) ∈ Nerve.IncOn (orderNerveTightCarrier τ.val))
    (σ : OrderSmallSimplex P (n + 1)) :
    f (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      Nerve.IncOn (orderNerveTightCarrier σ.val) := by
  rw [orderSmallSingle_boundary, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_face σ.val i hp)
    (hf (orderSmallSimplexFace i σ))

/-- Every new simplex can be filled in its own acyclic order carrier. -/
theorem orderTightNerveStage_fill {n} (s : OrderTightNerveStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b, b ∈ Nerve.IncOn (orderNerveTightCarrier σ.val) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b =
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  obtain ⟨b, hb, he⟩ := orderNerveTightCarrier_acyclic σ _
    (orderTightNerveBoundary_carrier s.map s.carrier σ) (s.closed_boundary _)
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he]
  exact s.homogeneous _

def orderTightNerveStageNextMap {n} (s : OrderTightNerveStage P n) :
    smallChains (orderNerveRealizationOpenStar P) (n + 1) →ₗ[ℤ] Nerve.Ch P :=
  (Finsupp.linearCombination ℤ (fun σ => (orderTightNerveStage_fill s σ).choose)).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderTightNerveStageNextMap_single {n} s
    (σ : OrderSmallSimplex P (n + 1)) :
    orderTightNerveStageNextMap s (orderSmallSingle σ 1) =
      (orderTightNerveStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P (n + 1) =>
    (orderTightNerveStage_fill s τ).choose))
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderTightNerveStageNextMap_boundary {n} s
    c :
    Nerve.bdry (orderTightNerveStageNextMap s c) =
      s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : Nerve.bdry.toIntLinearMap.comp (orderTightNerveStageNextMap s) =
      s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    change Nerve.bdry (orderTightNerveStageNextMap s (orderSmallSingle σ 1)) = _
    rw [orderTightNerveStageNextMap_single]
    exact (orderTightNerveStage_fill s σ).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderTightNerveStageNext {n} (s : OrderTightNerveStage P n) :
    OrderTightNerveStage P (n + 1) where
  map := orderTightNerveStageNextMap s
  carrier σ := by
    rw [orderTightNerveStageNextMap_single]
    exact (orderTightNerveStage_fill s σ).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 2)).toIntLinearMap.comp
        (orderTightNerveStageNextMap s) = orderTightNerveStageNextMap s := by
      apply orderSmallSingle_spans
      intro σ
      change Nerve.lengthProjection (n + 2)
        (orderTightNerveStageNextMap s (orderSmallSingle σ 1)) = _
      rw [orderTightNerveStageNextMap_single]
      exact (orderTightNerveStage_fill s σ).choose_spec.2.1
    exact DFunLike.congr_fun he c
  closed_boundary c := by
    rw [orderTightNerveStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    change smallBoundary (orderNerveRealizationOpenStar P) n
      (smallBoundary (orderNerveRealizationOpenStar P) (n + 1) c) = 0 at hd
    rw [hd, map_zero]

/-- A carried approximation exists simultaneously in all dimensions. -/
def orderTightNerveStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderTightNerveStage P n
  | 0 => orderTightNerveStageZero
  | n + 1 => orderTightNerveStageNext (orderTightNerveStage P n)

def orderTightToNerve (P : Type) [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderTightNerveStage P n).map

theorem orderTightToNerve_carrier n (σ : OrderSmallSimplex P n) :
    orderTightToNerve P n (orderSmallSingle σ 1) ∈
      Nerve.IncOn (orderNerveTightCarrier σ.val) :=
  (orderTightNerveStage P n).carrier σ

theorem orderTightToNerve_length n
    c :
    Nerve.lengthProjection (n + 1) (orderTightToNerve P n c) = orderTightToNerve P n c :=
  (orderTightNerveStage P n).homogeneous c

theorem orderTightToNerve_boundary n
    c :
    Nerve.bdry (orderTightToNerve P (n + 1) c) =
      orderTightToNerve P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderTightNerveStageNextMap_boundary (orderTightNerveStage P n) c

theorem orderTightToNerve_mem_inc n
    c :
    orderTightToNerve P n c ∈ Nerve.Inc P := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  induction d using Finsupp.induction_linear with
  | single σ r =>
    have hr : Finsupp.single σ r = r • Finsupp.single σ 1 := by simp
    rw [hr, map_smul, map_smul, orderSmallChainEquiv_symm_single]
    exact (Nerve.Inc P).zsmul_mem
      (Nerve.incOn_le_inc _ (orderTightToNerve_carrier n σ)) r

  | _ => aesop
/-- The tightened approximation respects every induced vertex subcomplex. -/
theorem orderTightToNerve_supported n A
    c
    (hc : c.val ∈ subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n) :
    orderTightToNerve P n c ∈ Nerve.IncOn A := by
  obtain ⟨d, rfl⟩ := (orderSmallChainEquiv P n).symm.surjective c
  have hd : d ∈ Finsupp.supported ℤ ℤ {σ : OrderSmallSimplex P n |
      ∀ z, σ.val z ∈ orderNerveRealizationSubcomplex P A} := by
    rw [subChains_eq_supported, Finsupp.mem_supported] at hc
    rw [Finsupp.mem_supported]
    intro σ hσ
    apply hc
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hσ ⊢
    have he := congrArg (fun e => e σ)
      ((orderSmallChainEquiv P n).apply_symm_apply d)
    change ((orderSmallChainEquiv P n).symm d).val σ.val = d σ at he
    rwa [he]
  exact VertexChains.map_mem_of_supported _ (Nerve.IncOn A).toIntSubmodule
    ((orderTightToNerve P n).comp (orderSmallChainEquiv P n).symm.toLinearMap)
    (by
      intro σ hσ
      change orderTightToNerve P n ((orderSmallChainEquiv P n).symm (Finsupp.single σ 1)) ∈ _
      rw [orderSmallChainEquiv_symm_single]
      exact Nerve.incOn_mono (fun _ hp => orderNerveTightCarrier_subset σ.val A hσ hp)
        (orderTightToNerve_carrier n σ)) hd

end

section
open scoped unitInterval
variable (P : Type) [PartialOrder P]
def orderNerveConeBase : C(orderNerveRealization P, orderNerveRealization (WithTop P)) :=
  (orderNerveRealizationMap (fun p : P => (p : WithTop P)) WithTop.coe_mono).hom

def orderNerveRadialCone : C(I × orderNerveRealization P,
    orderNerveRealization (WithTop P)) where
  toFun rx := orderNerveRealizationCone (⊤ : WithTop P)
    (fun _ => Or.inl le_top) (unitInterval.symm rx.1) (orderNerveConeBase P rx.2)
  continuous_toFun := (orderNerveRealizationCone_continuous
    (⊤ : WithTop P) (fun _ => Or.inl le_top)).comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((orderNerveConeBase P).continuous.comp continuous_snd))

@[simp] theorem orderNerveConeBase_coordinate (x : orderNerveRealization P) (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) p =
      orderNerveRealizationCoordinates P x p :=
  orderNerveRealizationCoordinates_map_injective _ WithTop.coe_mono
    WithTop.coe_injective x p

@[simp] theorem orderNerveConeBase_top x :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveConeBase P x) ⊤ = 0 :=
  orderNerveRealizationCoordinates_map_outside _ WithTop.coe_mono x ⊤
    (by rintro ⟨p, hp⟩; exact WithTop.coe_ne_top hp)

@[simp] theorem orderNerveRadialCone_top (r : I) (x : orderNerveRealization P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) ⊤ =
      1 - (r : ℝ) := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_coordinate (r : I) (x : orderNerveRealization P)
    (p : P) :
    orderNerveRealizationCoordinates (WithTop P) (orderNerveRadialCone P (r, x)) p =
      (r : ℝ) * orderNerveRealizationCoordinates P x p := by
  simp [orderNerveRadialCone, orderNerveRealizationCone_coordinates]

@[simp] theorem orderNerveRadialCone_zero x :
    orderNerveRadialCone P (0, x) = orderNerveRealizationVertex (⊤ : WithTop P) := by
  simp [orderNerveRadialCone]

@[simp] theorem orderNerveRadialCone_one x :
    orderNerveRadialCone P (1, x) = orderNerveConeBase P x := by
  simp [orderNerveRadialCone]

theorem orderNerveRadialCone_eq_iff a b :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have ht := (orderNerveRadialCone_top P a.1 a.2).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates (WithTop P) z ⊤) h).trans
        (orderNerveRadialCone_top P b.1 b.2))
    have hr : a.1 = b.1 := Subtype.ext (by linarith)
    refine ⟨hr, ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      apply orderNerveRealizationCoordinates_injective P
      funext p
      have hp := (orderNerveRadialCone_coordinate P a.1 a.2 p).symm.trans
        ((congrArg (fun z => orderNerveRealizationCoordinates (WithTop P) z (p : WithTop P)) h).trans
          (orderNerveRadialCone_coordinate P b.1 b.2 p))
      rw [← hr] at hp
      have hn := fun ha => hz (Subtype.ext ha)
      exact (mul_left_cancel₀ hn) hp
  · aesop

theorem orderNerveRadialCone_surjective [Fintype P] [Nonempty P] :
    Function.Surjective (orderNerveRadialCone P) := by
  intro x
  let c := orderNerveRealizationCoordinates (WithTop P) x
  have hc (p : WithTop P) : 0 ≤ c p := orderNerveRealizationCoordinates_nonneg x p
  have hsum : c ⊤ + ∑ p : P, c p = 1 := by
    have hs := orderNerveRealizationCoordinates_sum x
    erw [Fintype.sum_option] at hs
    exact hs
  have hsnonneg : 0 ≤ ∑ p : P, c p := Finset.sum_nonneg (fun p _ => hc p)
  let r : I := ⟨1 - c ⊤, by constructor <;> linarith [hc ⊤]⟩
  have hsumr : ∑ p : P, c p = (r : ℝ) := by dsimp [r]; linarith
  by_cases hr : r = 0
  · let p₀ : P := Classical.choice inferInstance
    refine ⟨(0, orderNerveRealizationVertex p₀), ?_⟩
    rw [orderNerveRadialCone_zero]
    apply orderNerveRealizationCoordinates_injective (WithTop P)
    funext p
    induction p using WithTop.recTopCoe with
    | top =>
        have hz := congrArg (fun t : I => (t : ℝ)) hr
        dsimp [r] at hz
        simp only [orderNerveRealizationCoordinates_vertex, ite_true]
        linarith
    | coe p =>
        have hp : c p ≤ ∑ q : P, c q :=
          Finset.single_le_sum (f := fun q : P => c (q : WithTop P))
            (fun q _ => hc q) (Finset.mem_univ p)
        grind [Set.Icc.coe_zero, orderNerveRealizationCoordinates_vertex, WithTop.top_ne_coe]
  · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1
      (fun hz => hr (Subtype.ext hz.symm))
    let d : P → ℝ := fun p => c p / (r : ℝ)
    have hd : ∀ p, 0 ≤ d p := fun p => div_nonneg (hc p) r.property.1
    have hdsum : ∑ p, d p = 1 := by
      erw [← Finset.sum_div, hsumr, div_self (ne_of_gt hrpos)]
    have hdchain : IsChain (· ≤ ·) {p | 0 < d p} := by
      intro p hp q hq hpq
      have hp' : 0 < c p := (div_pos_iff_of_pos_right hrpos).mp hp
      have hq' : 0 < c q := (div_pos_iff_of_pos_right hrpos).mp hq
      have h := orderNerveRealizationCoordinates_support_chain x hp' hq'
        (fun he => hpq (WithTop.coe_injective he))
      exact h.elim (fun h => Or.inl (WithTop.coe_le_coe.mp h))
        (fun h => Or.inr (WithTop.coe_le_coe.mp h))
    obtain ⟨y, hy⟩ := orderNerveRealizationCoordinates_exists d hd hdsum hdchain
    refine ⟨(r, y), ?_⟩
    apply orderNerveRealizationCoordinates_injective (WithTop P)
    funext p
    induction p using WithTop.recTopCoe with
    | top => aesop
    | coe p =>
        erw [orderNerveRadialCone_coordinate, hy p]
        change (r : ℝ) * (c p / (r : ℝ)) = c p
        field_simp [ne_of_gt hrpos]
end

section
variable {P : Type} [PartialOrder P] (a : P)
def uOrderRealizationProjection :
    C(orderNerveRealization (UOrder P a), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap uOrderEnd uOrderEnd_monotone,
    (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone).hom.continuous⟩

theorem uOrderRealizationProjection_isCoveringMap (hc : IsConnected (orderCx P)) :
    IsCoveringMap (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover (a := a) hc).realizationMap_isCoveringMap

theorem uOrderRealizationProjection_surjective (hc : IsConnected (orderCx P)) :
    Function.Surjective (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover (a := a) hc).realizationMap_surjective
end

theorem uOrderRealization_simplyConnected {P : Type} [PartialOrder P] a :
    SimplyConnectedSpace (orderNerveRealization (UOrder P a)) := by
  letI : Nonempty (UOrder P a) := ⟨UV.base (orderCx P) a⟩
  exact orderNerveRealization_simplyConnected (UOrder P a)
    uOrder_complex_isConnected uOrder_complex_simplyConnected

section
theorem orderNerveRealizationMap_congr {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {f g : P → Q} hf hg (he : f = g)
    x :
    orderNerveRealizationMap f hf x = orderNerveRealizationMap g hg x := by
  subst g
  rfl

variable {X S : Type} [PartialOrder X] [PartialOrder S]
  (a : S →o X) (d : S → ℕ) (hd : StrictMono d) (hd₁ : ∀ s, d s ≤ 1)

include hd hd₁ in
theorem rankOne_maximal {s t} (hs : d s = 1) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  grind

include hd in
theorem rankOne_minimal {s t} (ht : d t = 0) (h : s ≤ t) : s = t := by
  by_contra hne
  have hh := hd (lt_of_le_of_ne h hne)
  omega

def cylinderHalfCollapse : CylP a → CylP a
  | .inl x => .inl x
  | .inr s => if d s = 1 then .inl (a s) else .inr s

include hd hd₁ in
theorem cylinderHalfCollapse_monotone : Monotone (cylinderHalfCollapse a d) := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · exact hpq.elim
  · change a s ≤ y at hpq
    change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylinderHalfCollapse a d (Sum.inl y))
    by_cases hs : d s = 1 <;> simpa [cylinderHalfCollapse, hs, ↓reduceIte, CylP.le] using hpq
  · change s ≤ t at hpq
    by_cases hs : d s = 1
    · grind [rankOne_maximal, le_rfl]
    · by_cases ht : d t = 1
      · change ((if d s = 1 then Sum.inl (a s) else Sum.inr s) : CylP a) ≤
          (if d t = 1 then Sum.inl (a t) else Sum.inr t)
        rw [if_neg hs, if_pos ht]
        exact a.monotone hpq
      · change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylinderHalfCollapse a d (Sum.inr t))
        simpa [cylinderHalfCollapse, if_neg hs, if_neg ht, CylP.le] using hpq

include hd hd₁ in
theorem cylinderHalfCollapse_cross :
    ∀ p q, p ≤ q ∨ q ≤ p →
      p ≤ cylinderHalfCollapse a d q ∨ cylinderHalfCollapse a d q ≤ p := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · by_cases ht : d t = 1
    · rw [cylinderHalfCollapse, if_pos ht]
      rcases hpq with h | h
      · exact h.elim
      · exact Or.inr h
    · simp_all [cylinderHalfCollapse]
  · exact hpq
  · by_cases ht : d t = 1
    · rw [cylinderHalfCollapse, if_pos ht]
      rcases hpq with h | h
      · exact Or.inl (a.monotone h)
      · have he := rankOne_maximal d hd hd₁ ht h
        subst s
        exact Or.inl (le_refl (a t))
    · simp_all [cylinderHalfCollapse]

include hd hd₁ in
theorem cylinderCollapse_half_cross :
    ∀ p q, p ≤ q ∨ q ≤ p →
      cylinderHalfCollapse a d p ≤ cylCollapse a q ∨
        cylCollapse a q ≤ cylinderHalfCollapse a d p := by
  intro p q hpq
  rcases p with x | s <;> rcases q with y | t
  · exact hpq
  · rcases hpq with h | h
    · exact h.elim
    · exact Or.inr h
  · rcases hpq with h | h
    · by_cases hs : d s = 1
      · change CylP.le a (cylinderHalfCollapse a d (Sum.inr s)) (cylCollapse a (Sum.inl y)) ∨
          CylP.le a (cylCollapse a (Sum.inl y)) (cylinderHalfCollapse a d (Sum.inr s))
        simpa [cylinderHalfCollapse, if_pos hs, cylCollapse, cylRetr, cylIn, Sum.elim_inl, id_eq, CylP.le] using
          (Or.inl h : a s ≤ y ∨ y ≤ a s)
      · simp_all [cylinderHalfCollapse, cylCollapse, cylRetr, cylIn]
    · exact h.elim
  · by_cases hs : d s = 1
    · simp [cylinderHalfCollapse, if_pos hs, cylCollapse, cylRetr, cylIn]
      exact hpq.elim (fun h => Or.inl (a.monotone h)) (fun h => Or.inr (a.monotone h))
    · have hs₀ : d s = 0 := by have := hd₁ s; omega
      apply Or.inl
      change ((if d s = 1 then Sum.inl (a s) else Sum.inr s) : CylP a) ≤ Sum.inl (a t)
      rw [if_neg hs]
      rcases hpq with h | h
      · exact a.monotone h
      · have he := rankOne_minimal d hd hs₀ h
        subst t
        exact le_rfl

def cylinderRealizationInclusion :
    C(orderNerveRealization X, orderNerveRealization (CylP a)) :=
  ⟨orderNerveRealizationMap (cylIn a) (cylIn_monotone a),
    (orderNerveRealizationMap (cylIn a) (cylIn_monotone a)).hom.continuous⟩

def cylinderRealizationRetraction :
    C(orderNerveRealization (CylP a), orderNerveRealization X) :=
  ⟨orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a),
    (orderNerveRealizationMap (cylRetr a) (cylRetr_monotone a)).hom.continuous⟩

theorem cylinderRealization_section :
    (cylinderRealizationRetraction a).comp (cylinderRealizationInclusion a) =
      ContinuousMap.id (orderNerveRealization X) := by
  apply ContinuousMap.ext
  intro x
  erw [orderNerveRealizationMap_comp]
  have he : cylRetr a ∘ cylIn a = id := rfl
  simp_all [orderNerveRealizationMap_id]

def rankOneCylinderRealizationDeformation : ContinuousMap.Homotopy
    (ContinuousMap.id (orderNerveRealization (CylP a)))
    ((cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a)) := by
  let H₀ := orderNerveRealizationContiguousHomotopy id monotone_id
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (cylinderHalfCollapse_cross a d hd hd₁)
  let H₁ := orderNerveRealizationContiguousHomotopy
    (cylinderHalfCollapse a d) (cylinderHalfCollapse_monotone a d hd hd₁)
    (cylCollapse a) (cylCollapse_monotone a) (cylinderCollapse_half_cross a d hd hd₁)
  have hzero :
      (⟨orderNerveRealizationMap id monotone_id,
        (orderNerveRealizationMap id monotone_id).hom.continuous⟩ :
          C(orderNerveRealization (CylP a), orderNerveRealization (CylP a))) =
        ContinuousMap.id _ := by
    apply ContinuousMap.ext
    exact orderNerveRealizationMap_id (CylP a)
  have hone :
      (⟨orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a),
        (orderNerveRealizationMap (cylCollapse a) (cylCollapse_monotone a)).hom.continuous⟩ :
          C(orderNerveRealization (CylP a), orderNerveRealization (CylP a))) =
      (cylinderRealizationInclusion a).comp (cylinderRealizationRetraction a) := by
    apply ContinuousMap.ext
    intro x
    exact (orderNerveRealizationMap_comp (cylRetr a) (cylRetr_monotone a)
      (cylIn a) (cylIn_monotone a) x).symm
  exact (hzero ▸ hone ▸ H₀.trans H₁)

def rankOneCylinderRealizationHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (CylP a)) (orderNerveRealization X) where
  toFun := cylinderRealizationRetraction a
  invFun := cylinderRealizationInclusion a
  left_inv := ⟨(rankOneCylinderRealizationDeformation a d hd hd₁).symm⟩
  right_inv := by rw [cylinderRealization_section]
end

section
variable {P : Type u} [PartialOrder P]
def strictConeTriangle (v : P) (e : StrictOrdEdge (StrictBelow v)) : StrictOrdTri P :=
  ⟨(e.1.1.val, e.1.2.val, v), e.2, e.1.2.property⟩

/-- Extracting a link preserves each genuine cone-triangle coefficient. -/
theorem strictTopLinkChain_apply v (c : StrictOrdTri P →₀ ℤ)
    e :
    strictTopLinkChain v c e = c (strictConeTriangle v e) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rcases t with ⟨⟨a, b, z⟩, hab, hbz⟩
    rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
    by_cases ht : z = v
    · subst z
      simp [strictTopLinkChain, strictTopLinkTriangle, strictConeTriangle,
        Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictBelow,
        Subtype.mk.injEq, Prod.mk.injEq]
    · simp [strictTopLinkChain, strictTopLinkTriangle, ht, strictConeTriangle,
        StrictOrdTri, StrictOrdEdge, StrictBelow]

  | _ => simp_all
theorem strictOrderCxMap_onE_injective {Q : Type u} [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f) :
    Function.Injective (strictOrderCxMap f hf).onE := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · apply hi
    exact congrArg (fun t => t.1.1) h
  · apply hi
    exact congrArg (fun t => t.1.2) h

/-- An actual injective strict cellular map preserves its edge coefficients. -/
theorem strictOrderCxMap_chain1_apply {Q : Type u} [PartialOrder Q]
    (f : P → Q) hf (hi : Function.Injective f)
    (c : StrictOrdEdge P →₀ ℤ) e :
    chain1 (strictOrderCxMap f hf) c ((strictOrderCxMap f hf).onE e) = c e := by
  exact Finsupp.mapDomain_apply_of_injective (strictOrderCxMap_onE_injective f hf hi) c e

/-- An actual order isomorphism induces an equivalence of actual strict edges. -/
def strictOrderEdgeEquiv {Q : Type u} [PartialOrder Q] (e : P ≃o Q) :
    StrictOrdEdge P ≃ StrictOrdEdge Q where
  toFun := (strictOrderCxMap e e.strictMono).onE
  invFun := (strictOrderCxMap e.symm e.symm.strictMono).onE
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> simp [strictOrderCxMap]
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> simp [strictOrderCxMap]
end

section
variable {P : Type u} [PartialOrder P]
def StrictAbove (v : P) := {p : P // v < p}

instance (v : P) : PartialOrder (StrictAbove v) := Subtype.partialOrder _

def strictSourceRayEdge (v : P) (e : StrictOrdEdge P) :
    StrictAbove v →₀ ℤ := by
  classical
  exact if h : e.1.1 = v then Finsupp.single ⟨e.1.2, h ▸ e.2⟩ 1 else 0

def strictSourceRayChain (v : P) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictAbove v →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictSourceRayEdge v)

def strictBottomLinkTriangle (v : P) (t : StrictOrdTri P) :
    StrictOrdEdge (StrictAbove v) →₀ ℤ := by
  classical
  exact if h : t.1.1 = v then Finsupp.single
    ⟨(⟨t.1.2.1, h ▸ t.2.1⟩, ⟨t.1.2.2, h ▸ t.2.1.trans t.2.2⟩), t.2.2⟩ 1 else 0

def strictBottomLinkChain (v : P) :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (StrictAbove v) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (strictBottomLinkTriangle v)

def strictBottomConeTriangle (v : P) (e : StrictOrdEdge (StrictAbove v)) :
    StrictOrdTri P :=
  ⟨(v, e.1.1.val, e.1.2.val), e.1.1.property, e.2⟩

theorem strictBottomLinkChain_apply v (c : StrictOrdTri P →₀ ℤ)
    e :
    strictBottomLinkChain v c e = c (strictBottomConeTriangle v e) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rcases t with ⟨⟨z, a, b⟩, hza, hab⟩
    rcases e with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩
    by_cases ht : z = v
    · subst z
      simp [strictBottomLinkChain, strictBottomLinkTriangle, strictBottomConeTriangle,
        Finsupp.single_apply, StrictOrdTri, StrictOrdEdge, StrictAbove,
        Subtype.mk.injEq, Prod.mk.injEq]
    · simp [strictBottomLinkChain, strictBottomLinkTriangle, ht, strictBottomConeTriangle,
        StrictOrdTri, StrictOrdEdge, StrictAbove]

  | _ => simp_all
theorem strictSourceRayChain_apply v (c : StrictOrdEdge P →₀ ℤ)
    x :
    strictSourceRayChain v c x = c ⟨(v, x.val), x.property⟩ := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    rcases x with ⟨x, hx⟩
    by_cases ha : a = v
    · subst a
      simp [strictSourceRayChain, strictSourceRayEdge, Finsupp.single_apply,
        StrictOrdEdge, StrictAbove, Subtype.mk.injEq, Prod.mk.injEq]
    · simp_all [strictSourceRayChain, strictSourceRayEdge, StrictOrdEdge]

  | _ => simp_all
/-- At a minimal vertex the extracted upper link has the negative source-ray
boundary.  This identity applies to every finite chain, including relative chains. -/
theorem strictBottomLink_boundary v (hm : ∀ p, p ≤ v → p = v)
    c :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) =
      -strictSourceRayChain v (bdry2 (strictOrderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd, neg_add]
  | single t n =>
    have hmid : t.1.2.1 ≠ v := by
      intro he
      have ht := hm t.1.1 (he ▸ t.2.1.le)
      exact (ne_of_lt t.2.1) (ht.trans he.symm)
    rw [strictTriangle_bdry2_single, map_sub, map_add]
    by_cases ht : t.1.1 = v
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht, bdry1, strictOrderCx, smul_sub,
        neg_sub]
    · simp [strictSourceRayChain, strictSourceRayEdge, strictBottomLinkChain,
        strictBottomLinkTriangle, strictTriangleEdge01, strictTriangleEdge12,
        strictTriangleEdge02, hmid, ht]

/-- Only source-edge boundary vanishing is used; no absolute cycle premise is
introduced when extracting the link of a relative two-chain. -/
theorem strictBottomLink_relative_cycle v (hm : ∀ p, p ≤ v → p = v)
    (c : StrictOrdTri P →₀ ℤ)
    (hc : ∀ e, e.1.1 = v → bdry2 (strictOrderCx P) c e = 0) :
    bdry1 (strictOrderCx (StrictAbove v)) (strictBottomLinkChain v c) = 0 := by
  rw [strictBottomLink_boundary v hm]
  have hz : strictSourceRayChain v (bdry2 (strictOrderCx P) c) = 0 := by
    ext x
    rw [strictSourceRayChain_apply]
    exact hc _ rfl
  rw [hz, neg_zero]

namespace IsPosetCover
variable {Q : Type u} [PartialOrder Q] {f : P → Q} (hf : IsPosetCover f)

include hf in
theorem upperInterval_le_reflect {a b v} (ha : v ≤ a) (hb : v ≤ b)
    (h : f a ≤ f b) : a ≤ b := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a (f b) h
  have hc := hf.up_inj (ha.trans hac) hb hfc
  exact hc ▸ hac

def upperIntervalLift v (q : StrictAbove (f v)) :
    StrictAbove v := by
  let a := Classical.choose (hf.up v q.1 q.2.le)
  have hs : v ≤ a ∧ f a = q.1 := (Classical.choose_spec (hf.up v q.1 q.2.le)).1
  exact ⟨a, lt_of_le_of_ne hs.1 (by
    intro he
    exact (ne_of_lt q.2) ((congrArg f he).trans hs.2))⟩

theorem upperIntervalLift_projection v q :
    f (hf.upperIntervalLift v q).1 = q.1 :=
  (Classical.choose_spec (hf.up v q.1 q.2.le)).1.2

/-- An actual cover identifies each upper link with the actual upper link in
the base.  Distinct pole lifts are not identified by this construction. -/
def upperIntervalOrderIso v :
    StrictAbove v ≃o StrictAbove (f v) where
  toFun p := ⟨f p.1, hf.strictMono p.2⟩
  invFun := hf.upperIntervalLift v
  left_inv p := Subtype.ext (hf.up_inj (hf.upperIntervalLift v _).2.le p.2.le
    (hf.upperIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.upperIntervalLift_projection v q)
  map_rel_iff' {a b} := ⟨fun h => upperInterval_le_reflect hf a.2.le b.2.le h,
    fun h => hf.mono h⟩

end IsPosetCover

def strictAboveCongr {a b : P} (h : a = b) : StrictAbove a ≃o StrictAbove b := by
  cases h
  exact OrderIso.refl _

theorem strictAboveCongr_val {a b : P} (h : a = b) (x : StrictAbove a) :
    (strictAboveCongr h x).val = x.val := by
  cases h
  rfl
end

section
variable {X Y : Complex2.{u}} {p : Hom X Y} (hp : IsCovering p) (a : X.V)
include hp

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
        rwa [endpt_mapPath] at ht
      obtain ⟨l, hl, hmap, hml⟩ := lift_htpy hp m.2 hh
      have hn := liftPath_unique hp l n.1 a _ _ hl n.2 hmap
      apply UV.sound
      rwa [hn] at hml

theorem univLiftV_surjective_of_covering : Function.Surjective (univLiftV a p) := by
  intro v
  induction v using UV.ind with
  | h n =>
    obtain ⟨l, b, hl, hmap⟩ := exists_liftPathAt hp n.1 a _ n.2
    have hl' : IsPath X.src X.tgt l a (endpt X a l) := by grind [endpt_eq_of_isPath]
    refine ⟨UV.mk ⟨l, hl'⟩, ?_⟩
    rw [univLiftV_mk]
    congr 1
    exact Subtype.ext hmap

theorem univLiftF_injective_of_covering : Function.Injective (univLiftF a p) := by
  intro v w h
  have hv := univLiftV_injective_of_covering hp a
    (congrArg (fun f => f.1.1) h)
  have hf :=
    congrArg (fun f => f.1.2) h
  have hb := v.2.symm.trans ((congrArg endV hv).trans w.2)
  have hc := hp.cell.1 (Subtype.ext (Prod.ext hf hb))
  exact Subtype.ext (Prod.ext hv hc)

theorem univLiftF_surjective_of_covering : Function.Surjective (univLiftF a p) := by
  intro t
  obtain ⟨v, hv⟩ := univLiftV_surjective_of_covering hp a t.1.1
  have he : p.onV (endV v) = endV t.1.1 := by grind [endV_univLiftV]
  obtain ⟨f, ⟨hf, hb⟩, _⟩ := exists_unique_liftCell hp t.1.2 (t.2.symm.trans he.symm)
  refine ⟨⟨(v, f), hb.symm⟩, ?_⟩
  exact Subtype.ext (Prod.ext hv hf)

theorem univLiftE_injective_of_covering : Function.Injective (univLiftE a p) := by
  intro v w h
  have hv := univLiftV_injective_of_covering hp a
    (congrArg (fun e => e.1.1) h)
  have he :=
    congrArg (fun e => e.1.2) h
  have hs :=
    w.2.symm.trans (congrArg endV hv.symm)
  have hg := liftGerm_unique hp (a := endV v.1.1) (x := (v.1.2, true))
    (y := (w.1.2, true)) v.2.symm hs (Prod.ext he rfl)
  exact Subtype.ext (Prod.ext hv (congrArg Prod.fst hg))

theorem univLift_cycle_iff_of_covering c :
    bdry2 (uCover Y (p.onV a)) (chain2 (univLift X p a) c) = 0 ↔
      bdry2 (uCover X a) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (univLiftE_injective_of_covering hp a)
    rw [Finsupp.mapDomain_zero]
    exact h
  · simp_all

theorem exists_unique_cycle_lift_of_covering c
    (hc : bdry2 (uCover Y (p.onV a)) c = 0) :
    ∃! d : UF X a →₀ ℤ,
      chain2 (univLift X p a) d = c ∧ bdry2 (uCover X a) d = 0 := by
  obtain ⟨d, hd⟩ := Finsupp.mapDomain_surjective (univLiftF_surjective_of_covering hp a) c
  have hd' : chain2 (univLift X p a) d = c := hd
  refine ⟨d, ⟨hd', (univLift_cycle_iff_of_covering hp a d).mp (by rw [hd']; exact hc)⟩, ?_⟩
  intro e he
  exact Finsupp.mapDomain_injective (univLiftF_injective_of_covering hp a)
    (he.1.trans hd'.symm)
end

section
variable {K : Complex2.{u}} {x y : K.V} {a : List (K.E × Bool)}
  (ha : IsPath K.src K.tgt a x y)
def pathTransportP (p : PathFrom K y) : PathFrom K x :=
  ⟨a ++ p.1, by
    rw [endpt_append, endpt_eq_of_isPath ha]
    exact ha.append p.2⟩

theorem endpt_pathTransportP p :
    endpt K x (pathTransportP ha p).1 = endpt K y p.1 := by
  erw [endpt_append, endpt_eq_of_isPath ha]

/-- Prefixing descends to homotopy classes of paths. -/
def pathTransportV (c : UV K y) : UV K x :=
  Quotient.map (pathTransportP ha) (by
    intro p q hpq
    change Htpy K x (endpt K x (pathTransportP ha p).1)
      (pathTransportP ha p).1 (pathTransportP ha q).1
    rw [endpt_pathTransportP]
    exact Htpy.append_congr ha p.2 (Htpy.refl _) hpq) c


@[simp] theorem endV_pathTransportV c :
    endV (pathTransportV ha c) = endV c := by
  induction c using UV.ind with
  | h p => exact endpt_pathTransportP ha p

/-- Prefixing commutes with extending a path by an edge, including the
convention that an edge with the wrong source leaves a path unchanged. -/
theorem extend_pathTransportV eb c :
    extend eb (pathTransportV ha c) = pathTransportV ha (extend eb c) := by
  induction c using UV.ind with
  | h p =>
      have hl : (extendP eb (pathTransportP ha p)).1 =
          (pathTransportP ha (extendP eb p)).1 := by
        by_cases h : endpt K y p.1 = germSrc K.src K.tgt eb
        · have h' : endpt K x (pathTransportP ha p).1 = germSrc K.src K.tgt eb := by
            rw [endpt_pathTransportP]
            exact h
          rw [extendP_pos h']
          change (a ++ p.1) ++ [eb] = a ++ (extendP eb p).1
          rw [extendP_pos h]
          exact List.append_assoc _ _ _
        · have h' : ¬ endpt K x (pathTransportP ha p).1 = germSrc K.src K.tgt eb := by
            rw [endpt_pathTransportP]
            exact h
          rw [extendP_neg h']
          change a ++ p.1 = a ++ (extendP eb p).1
          rw [extendP_neg h]
      apply UV.sound
      rw [hl]
      exact Htpy.refl _

/-- Transport an edge by prefixing the path attached to its initial vertex. -/
def pathTransportE (e : UE K y) : UE K x :=
  ⟨(pathTransportV ha e.1.1, e.1.2), by rw [endV_pathTransportV]; exact e.2⟩

/-- Transport a face by prefixing the path attached to its base vertex. -/
def pathTransportF (t : UF K y) : UF K x :=
  ⟨(pathTransportV ha t.1.1, t.1.2), by rw [endV_pathTransportV]; exact t.2⟩

theorem liftGerm_pathTransportV {c} {eb}
    h
    h' :
    liftGerm (pathTransportV ha c) eb h' =
      (pathTransportE ha (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      exact Prod.ext (extend_pathTransportV ha (e, false) c) rfl

theorem uLiftPath_pathTransportV :
    ∀ (p : List (K.E × Bool)) (c : UV K y) (z : K.V),
      IsPath K.src K.tgt p (endV c) z →
        uLiftPath p (pathTransportV ha c) =
          (uLiftPath p c).map (fun eb => (pathTransportE ha eb.1, eb.2)) := by
  intro p
  induction p with
  | nil => intro c z _; rfl
  | cons eb p ih =>
      intro c z hp
      have h := hp.1
      have h' : endV (pathTransportV ha c) = germSrc K.src K.tgt eb := by simp_all
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons,
        liftGerm_pathTransportV ha h h', extend_pathTransportV ha eb c,
        ih (extend eb c) z (by rw [endV_extend h]; exact hp.2)]

/-- The actual cellular change of universal-cover base along `a : x ⟶ y`. -/
def uCoverPathTransport : Hom (uCover K y) (uCover K x) where
  onV := pathTransportV ha
  onE := pathTransportE ha
  onF := pathTransportF ha
  src_onE := fun _ => rfl
  tgt_onE := fun e => extend_pathTransportV ha (e.1.2, true) e.1.1
  base_onF := fun _ => rfl
  att_onF := by
    intro t
    apply uLiftPath_pathTransportV
    rw [t.2]
    exact K.att_isLoop t.1.2

theorem uCoverPathTransport_base :
    (uCoverPathTransport ha).onV (UV.base K y) =
      UV.mk ⟨a, by rw [endpt_eq_of_isPath ha]; exact ha⟩ := by
  apply congrArg UV.mk
  exact Subtype.ext (List.append_nil a)

/-- Prefix transport intertwines the deck actions by conjugation along the same path. -/
theorem uCoverPathTransport_deckV (γ : Pi1 K y) c :
    (uCoverPathTransport ha).onV (deckV γ c) =
      deckV (pi1Conj ha γ) ((uCoverPathTransport ha).onV c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          apply UV.sound
          change Htpy K x (endpt K x (a ++ (g.1 ++ p.1)))
            (a ++ (g.1 ++ p.1)) ((a ++ g.1 ++ revPath a) ++ (a ++ p.1))
          rw [endpt_append, endpt_eq_of_isPath ha,
            endpt_append, endpt_eq_of_isPath g.2]
          have h := (htpy_revPath_append ha).congr_append (ha.append g.2) p.2
          simpa using h.symm
end

section
variable {X Y : Complex2.{u}}
theorem univLiftV_deckV (f : Hom X Y) (a : X.V) (g : Pi1 X a) (v : UV X a) :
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

theorem deckV_free (a : X.V) (g : Pi1 X a) (v : UV X a)
    (h : deckV g v = v) : g = 1 := by
  obtain ⟨d, _, hu⟩ := (isRegular_univProj (X := X) (x₀ := a)).simply_transitive v v rfl
  exact (hu g h).trans (hu 1 (deckV_one v)).symm
end

end FiniteChains.Comb

/-! Explicit finite barycentric subdivision in degrees one and two.
Proof terms only; not compiled under the current workflow. -/



namespace FiniteChains.Davis
open Mirror Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Image of a finite nonempty chain under a monotone map. Repeated images
are removed from the simplex, without discarding their chain coefficients. -/
def barycentricMap (f : P → Q) (hf : Monotone f) (σ : NeSpx (cmpRel P)) :
    NeSpx (cmpRel Q) :=
  ⟨σ.1.image f, σ.2.1.image f, by
    apply isSimplex_cmpRel_iff.mpr
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact ((isSimplex_cmpRel_iff.mp σ.2.2) x hx y hy).imp (fun h => hf h) (fun h => hf h)⟩

theorem barycentricMap_monotone (f : P → Q) hf :
    Monotone (barycentricMap f hf) := fun _ _ h => Finset.image_mono f h

@[simp] theorem barycentricMap_spx1 (f : P → Q) hf a :
    barycentricMap f hf (spx1 a) = spx1 (f a) := rfl

@[simp] theorem barycentricMap_spx2 (f : P → Q) hf
    {a b} (hab : a ≤ b) :
    barycentricMap f hf (spx2 hab) = spx2 (hf hab) := by
  ext
  simp [barycentricMap, spx2]

@[simp] theorem chainMax_barycentricMap (f : P → Q) hf
    (σ : NeSpx (cmpRel P)) :
    chainMax (barycentricMap f hf σ) = f (chainMax σ) := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (chainMax_mem (barycentricMap f hf σ))
    rw [← he]
    exact hf (le_chainMax σ hx)
  · exact le_chainMax (barycentricMap f hf σ)
      (Finset.mem_image.mpr ⟨chainMax σ, chainMax_mem σ, rfl⟩)

def spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) : NeSpx (cmpRel P) :=
  ⟨{a, b, c}, by simp, by
    apply isSimplex_cmpRel_iff.mpr
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [Or.inl le_rfl, Or.inl hab, Or.inl (hab.trans hbc),
      Or.inr hab, Or.inl le_rfl, Or.inl hbc,
      Or.inr (hab.trans hbc), Or.inr hbc, Or.inl le_rfl]⟩

theorem spx2_le_spx3_left {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hab ≤ spx3 hab hbc := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> simp [spx3]

theorem spx2_le_spx3_outer {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 (hab.trans hbc) ≤ spx3 hab hbc := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> simp [spx3]

theorem spx2_le_spx3_right {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    spx2 hbc ≤ spx3 hab hbc := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> simp [spx3]

@[simp] theorem chainMax_spx3 {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    chainMax (spx3 hab hbc) = c := by
  apply le_antisymm
  · have h := chainMax_mem (spx3 hab hbc)
    simp [spx3, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact (le_of_eq h).trans (hab.trans hbc)
    · exact (le_of_eq h).trans hbc
    · exact le_of_eq h
  · simp [spx3, le_chainMax]

@[simp] theorem barycentricMap_spx3 (f : P → Q) hf
    {a b c} (hab : a ≤ b) (hbc : b ≤ c) :
    barycentricMap f hf (spx3 hab hbc) = spx3 (hf hab) (hf hbc) := by
  ext
  simp [barycentricMap, spx3]

def barycentricFlag (x : P) (e t : NeSpx (cmpRel P))
    (hxe : spx1 x ≤ e) (het : e ≤ t) : OrdTri (NeSpx (cmpRel P)) :=
  ⟨(spx1 x, e, t), hxe, het⟩

def barycentricEdge (e : OrdEdge P) : OrdEdge (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single ⟨(spx1 e.1.1, spx2 e.2), spx1_le_spx2_left e.2⟩ 1 -
    Finsupp.single ⟨(spx1 e.1.2, spx2 e.2), spx1_le_spx2_right e.2⟩ 1

def barycentricTriangle (t : OrdTri P) : OrdTri (NeSpx (cmpRel P)) →₀ ℤ :=
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 t.2.2) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right t.2.2) (spx2_le_spx3_right t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.1 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.2.2 (spx2 (t.2.1.trans t.2.2)) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_outer t.2.1 t.2.2)) 1 +
  Finsupp.single (barycentricFlag t.1.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_left _) (spx2_le_spx3_left t.2.1 t.2.2)) 1 -
  Finsupp.single (barycentricFlag t.1.2.1 (spx2 t.2.1) (spx3 t.2.1 t.2.2)
    (spx1_le_spx2_right _) (spx2_le_spx3_left t.2.1 t.2.2)) 1

def barycentricChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] (OrdEdge (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricEdge

def barycentricChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] (OrdTri (NeSpx (cmpRel P)) →₀ ℤ) :=
  Finsupp.linearCombination ℤ barycentricTriangle

theorem barycentricTriangle_boundary t :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricTriangle t) =
      barycentricChain1 (Comb.bdry2 (orderCx P) (Finsupp.single t 1)) := by
  simp only [barycentricTriangle, map_add, map_sub, Comb.bdry2_single, one_smul]
  simp only [pathChain, orderCx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp
  simp [barycentricFlag, barycentricChain1,
    barycentricEdge, Comb.bdry2, pathChain]
  abel

theorem barycentricChain2_boundary c :
    Comb.bdry2 (orderCx (NeSpx (cmpRel P))) (barycentricChain2 c) =
      barycentricChain1 (Comb.bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [← Finsupp.smul_single_one t n, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simpa only [barycentricChain2, Finsupp.linearCombination_single, one_smul] using
      barycentricTriangle_boundary t

  | _ => simp_all
theorem barycentric_mapDomain_sub {I J : Type u} (f : I → J) (x y : I →₀ ℤ) :
    Finsupp.mapDomain f (x - y) = Finsupp.mapDomain f x - Finsupp.mapDomain f y :=
  (Finsupp.mapDomain.addMonoidHom f).map_sub x y

theorem barycentricChain2_natural (f : P → Q) hf (c : OrdTri P →₀ ℤ) :
    chain2 (orderCxMap (barycentricMap f hf) (barycentricMap_monotone f hf))
      (barycentricChain2 c) = barycentricChain2 (chain2 (orderCxMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, chain2,
      orderCxMap, barycentric_mapDomain_sub, Finsupp.mapDomain_add,
      barycentricMap_spx1, barycentricMap_spx2, barycentricMap_spx3]

  | _ => simp_all
/-- Degenerate weak triangles have zero subdivision, so no artificial
diagonal cell survives the reverse map. -/
theorem barycentricTriangle_degenerate (t : OrdTri P)
    (ht : t.1.1 = t.1.2.1 ∨ t.1.2.1 = t.1.2.2) : barycentricTriangle t = 0 := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  rcases ht with h | h
  · simp_all [barycentricTriangle, barycentricFlag, spx1]
  · simp_all [barycentricTriangle, barycentricFlag, spx1]

theorem barycentricChain2_normalization (c : OrdTri P →₀ ℤ) :
    barycentricChain2 c = barycentricChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    by_cases hab : t.1.1 = t.1.2.1
    · simp [barycentricChain2, barycentricTriangle_degenerate t (Or.inl hab),
        normalizeOrdChain2_single, normalizeOrdTriangle, hab]
    · by_cases hbc : t.1.2.1 = t.1.2.2
      · simp [barycentricChain2, barycentricTriangle_degenerate t (Or.inr hbc),
          normalizeOrdChain2_single, normalizeOrdTriangle, hbc]
      · have h1 := lt_of_le_of_ne t.2.1 hab
        have h2 := lt_of_le_of_ne t.2.2 hbc
        simp [normalizeOrdChain2_single, normalizeOrdTriangle, h1, h2,
          ordStrictInclusion2, strictOrderIncl]

  | _ => simp_all
/-- The last-vertex map recovers the original strict triangle with coefficient
one; the other five flags collapse and have zero normalized coefficient. -/
theorem barycentricChain2_lastVertex (c : OrdTri P →₀ ℤ) :
    normalizeOrdChain2 (chain2 (orderCxMap (chainMax (P := P)) chainMax_monotone)
      (barycentricChain2 c)) = normalizeOrdChain2 c := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [barycentricChain2, barycentricTriangle, barycentricFlag, chain2,
      orderCxMap, barycentric_mapDomain_sub, Finsupp.mapDomain_add,
      normalizeOrdChain2, normalizeOrdTriangle]

  | _ => simp_all
end FiniteChains.Davis

section
/-! Explicit affine paths along actual realization edges, with exact
barycentric coordinates and injectivity. Unlike an arbitrary chosen path
inside a simplex, these paths parametrize each edge exactly once.
Pending Lean verification. -/

open scoped unitInterval
open Set Topology


namespace FiniteChains.Comb
open CategoryTheory Simplicial

variable {P : Type} [PartialOrder P]

def affineEdgeSimplex {a b : P} (h : a ≤ b) :
    (nerve P).obj (Opposite.op ⦋1⦌) := ComposableArrows.mk₁ (homOfLE h)

def affineEdgeEndpoint {a b : P} (h : a ≤ b) (i : Fin 2) :
    SimplexCategory.toTop.obj ⦋1⦌ :=
  Classical.choose (orderNerveRealizationVertex_mem_simplex (affineEdgeSimplex h) i)

theorem affineEdgeEndpoint_spec {a b} (h : a ≤ b) i :
    orderNerveRealizationSimplex P (affineEdgeSimplex h) (affineEdgeEndpoint h i) =
      orderNerveRealizationVertex ((affineEdgeSimplex h).obj i) :=
  Classical.choose_spec (orderNerveRealizationVertex_mem_simplex (affineEdgeSimplex h) i)

def orderNerveAffineEdgePath {a b : P} (h : a ≤ b) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) where
  toFun t := orderNerveRealizationSimplex P (affineEdgeSimplex h)
    (topologicalSimplexBlend t (affineEdgeEndpoint h 0) (affineEdgeEndpoint h 1))
  continuous_toFun := (orderNerveRealizationSimplex P (affineEdgeSimplex h)).hom.continuous.comp
    (topologicalSimplexBlend_continuous.comp (continuous_id.prodMk
      (continuous_const.prodMk continuous_const)))
  source' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
    simp
    rfl
  target' := by
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
    simp
    rfl

theorem orderNerveAffineEdgePath_coordinates {a b} (h : a ≤ b) t p :
    orderNerveRealizationCoordinates P (orderNerveAffineEdgePath h t) p =
      (1 - (t : ℝ)) * (if a = p then 1 else 0) + (t : ℝ) * (if b = p then 1 else 0) := by
  erw [orderNerveRealizationCoordinates_blend, affineEdgeEndpoint_spec, affineEdgeEndpoint_spec]
  simp [orderNerveRealizationCoordinates_vertex]
  rfl

def orderNerveComparablePath {a b : P} (h : a ≤ b ∨ b ≤ a) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) :=
  if hab : a ≤ b then orderNerveAffineEdgePath hab
  else (orderNerveAffineEdgePath (h.resolve_left hab)).symm

theorem orderNerveComparablePath_coordinates {a b} (h : a ≤ b ∨ b ≤ a) t p :
    orderNerveRealizationCoordinates P (orderNerveComparablePath h t) p =
      (1 - (t : ℝ)) * (if a = p then 1 else 0) + (t : ℝ) * (if b = p then 1 else 0) := by
  by_cases hab : a ≤ b
  · simp_all [orderNerveComparablePath, orderNerveAffineEdgePath_coordinates]
  · simp [orderNerveComparablePath, dif_neg hab, Path.symm_apply, Function.comp_apply,
      orderNerveAffineEdgePath_coordinates, unitInterval.coe_symm_eq]
    ring

theorem orderNerveAffineRealization_vertex (v : P → ℝ) p :
    orderNerveAffineRealization v (orderNerveRealizationVertex p) = v p := by
  have h := congrArg (fun k => k (default : SimplexCategory.toTop.{0}.obj ⦋0⦌))
    (orderNerveAffineRealization_simplex v (n := ⦋0⦌) (ComposableArrows.mk₀ p))
  erw [h]
  haveI : Unique (Fin (⦋0⦌.len + 1)) := by
    simpa using (inferInstance : Unique (Fin 1))
  simp only [orderNerveAffineSimplex, ComposableArrows.mk₀, Fintype.sum_unique, Functor.const_obj_obj]
  simp_all

theorem orderNerveAffineEdgePath_affine (v : P → ℝ) {a b}
    (h : a ≤ b) t :
    orderNerveAffineRealization v (orderNerveAffineEdgePath h t) =
      (1 - (t : ℝ)) * v a + (t : ℝ) * v b := by
  have hs (z : SimplexCategory.toTop.obj ⦋1⦌) := congrArg (fun k => k z)
    (orderNerveAffineRealization_simplex v (affineEdgeSimplex h))
  change ∀ z, orderNerveAffineRealization v
    (orderNerveRealizationSimplex P (affineEdgeSimplex h) z) =
      orderNerveAffineSimplex v (affineEdgeSimplex h) z at hs
  erw [hs, orderNerveAffineSimplex_blend, ← hs, ← hs,
    affineEdgeEndpoint_spec, affineEdgeEndpoint_spec,
    orderNerveAffineRealization_vertex, orderNerveAffineRealization_vertex]
  rfl

theorem orderNerveComparablePath_affine (v : P → ℝ) {a b}
    (h : a ≤ b ∨ b ≤ a) t :
    orderNerveAffineRealization v (orderNerveComparablePath h t) =
      (1 - (t : ℝ)) * v a + (t : ℝ) * v b := by
  by_cases hab : a ≤ b
  · simpa [orderNerveComparablePath, dif_pos hab] using
      orderNerveAffineEdgePath_affine v hab t
  · simp [orderNerveComparablePath, dif_neg hab, Path.symm_apply, Function.comp_apply]
    rw [orderNerveAffineEdgePath_affine v (h.resolve_left hab), unitInterval.coe_symm_eq]
    ring

/-- Collapsing vertices is allowed: the affine path formula is natural for
every monotone map, including the actual letter-reading map. -/
theorem orderNerveComparablePath_natural {Q : Type} [PartialOrder Q]
    (f : P → Q) hf {a b} (h : a ≤ b ∨ b ≤ a)
    (h' : f a ≤ f b ∨ f b ≤ f a) t :
    orderNerveRealizationMap f hf (orderNerveComparablePath h t) =
      orderNerveComparablePath h' t := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  change orderNerveAffineRealization (fun z => if z = q then 1 else 0)
    (orderNerveRealizationMap f hf (orderNerveComparablePath h t)) = _
  rw [orderNerveAffineRealization_natural, orderNerveComparablePath_affine,
    orderNerveComparablePath_coordinates]
  rfl

theorem orderNerveComparablePath_injective {a b : P} (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) :
    Function.Injective (orderNerveComparablePath h) := by
  intro s t hst
  have hcoord := congrArg (fun x => orderNerveRealizationCoordinates P x b) hst
  simp [orderNerveComparablePath_coordinates, if_neg hne, mul_zero, mul_one, zero_add] at hcoord
  grind

theorem orderNerveComparablePath_of_support [Fintype P] {a b}
    (h : a ≤ b ∨ b ≤ a) (hne : a ≠ b) x
    (hx : ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0) :
    ∃ t, orderNerveComparablePath h t = x := by
  let c := orderNerveRealizationCoordinates P x
  have hsum : c a + c b = 1 := by
    calc
      c a + c b = ∑ p ∈ ({a, b} : Finset P), c p := by simp [hne]
      _ = ∑ p : P, c p := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        simp at hp
        exact hx p hp.1 hp.2
      _ = 1 := orderNerveRealizationCoordinates_sum x
  have ha := orderNerveRealizationCoordinates_nonneg x a
  have hb := orderNerveRealizationCoordinates_nonneg x b
  let t : I := ⟨c b, hb, by dsimp [c] at hsum ⊢; linarith⟩
  refine ⟨t, ?_⟩
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [orderNerveComparablePath_coordinates]
  grind

end FiniteChains.Comb
end

section
/-! Realizing an explicitly enumerated finite rank-one poset cycle gives
an actual topological circle. All topological assertions follow from exact
affine edge coordinates. Pending Lean verification. -/

open scoped unitInterval
open Topology

namespace FiniteChains.Comb
open RelativeAttachment

structure FinitePosetCycle (P : Type) [PartialOrder P] (n : ℕ) where
  positive : 0 < n
  vertex : Fin (n + 2) ≃ P
  consecutive : ∀ i : Fin (n + 1),
    vertex i.castSucc ≤ vertex i.succ ∨ vertex i.succ ≤ vertex i.castSucc
  closing : vertex (Fin.last (n + 1)) ≤ vertex 0 ∨ vertex 0 ≤ vertex (Fin.last (n + 1))
  edges : ∀ a b : P, a ≠ b → (a ≤ b ∨ b ≤ a) →
    (∃ i : Fin (n + 1), (a = vertex i.castSucc ∧ b = vertex i.succ) ∨
      (b = vertex i.castSucc ∧ a = vertex i.succ)) ∨
    (a = vertex (Fin.last (n + 1)) ∧ b = vertex 0) ∨
      (b = vertex (Fin.last (n + 1)) ∧ a = vertex 0)
  height : P → ℕ
  height_strict : StrictMono height
  height_le : ∀ p, height p ≤ 1

namespace FinitePosetCycle

variable {P : Type} [PartialOrder P] {n : ℕ} (C : FinitePosetCycle P n)

def edge (i : Fin (n + 1)) := orderNerveComparablePath (C.consecutive i)
def lastEdge := orderNerveComparablePath C.closing

theorem edge_coordinates i t p :
    orderNerveRealizationCoordinates P (C.edge i t) p =
      (1 - (t : ℝ)) * (if C.vertex i.castSucc = p then 1 else 0) +
        (t : ℝ) * (if C.vertex i.succ = p then 1 else 0) :=
  orderNerveComparablePath_coordinates _ _ _

theorem lastEdge_coordinates t p :
    orderNerveRealizationCoordinates P (C.lastEdge t) p =
      (1 - (t : ℝ)) * (if C.vertex (Fin.last (n + 1)) = p then 1 else 0) +
        (t : ℝ) * (if C.vertex 0 = p then 1 else 0) :=
  orderNerveComparablePath_coordinates _ _ _

theorem vne {i j : Fin (n + 2)} (h : i.val ≠ j.val) : C.vertex i ≠ C.vertex j :=
  fun he => h (congrArg Fin.val (C.vertex.injective he))

theorem edge_injective (i : Fin (n + 1)) : Function.Injective (C.edge i) :=
  orderNerveComparablePath_injective _ (C.vne (by simp))

theorem lastEdge_injective : Function.Injective C.lastEdge :=
  orderNerveComparablePath_injective _ (C.vne (by simp))

theorem edge_meet (i j : Fin (n + 1)) (hij : i < j) (s t : I)
    (h : C.edge i s = C.edge j t) : s = 1 ∧ t = 0 := by
  have hij' : i.val < j.val := hij
  have hi0 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex i.castSucc)) h
  have hj1 := congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex j.succ)) h
  have hi : C.vertex i.succ ≠ C.vertex i.castSucc := C.vne (by simp)
  have hji : C.vertex j.castSucc ≠ C.vertex i.castSucc := C.vne (by simpa using ne_of_gt hij')
  have hji' : C.vertex j.succ ≠ C.vertex i.castSucc := C.vne (by dsimp; omega)
  have hij₁ : C.vertex i.castSucc ≠ C.vertex j.succ := C.vne (by dsimp; omega)
  have hij₂ : C.vertex i.succ ≠ C.vertex j.succ := C.vne (by dsimp; omega)
  have hj : C.vertex j.castSucc ≠ C.vertex j.succ := C.vne (by simp)
  simp only [edge_coordinates, ite_true, if_neg hi, if_neg hji, if_neg hji',
    mul_one, mul_zero, add_zero] at hi0
  simp only [edge_coordinates, ite_true, if_neg hij₁, if_neg hij₂, if_neg hj,
    mul_one, mul_zero, zero_add, add_zero] at hj1
  grind

def «prefix» : Path (orderNerveRealizationVertex (C.vertex 0))
    (orderNerveRealizationVertex (C.vertex (Fin.last (n + 1)))) :=
  arcConcat n (orderNerveRealizationVertex ∘ C.vertex) C.edge

theorem prefix_injective : Function.Injective C.prefix :=
  arcConcat_injective n _ _ C.edge_injective C.edge_meet

theorem prefix_meet_last s t (h : C.prefix s = C.lastEdge t) :
    C.prefix s = orderNerveRealizationVertex (C.vertex 0) ∨
      C.prefix s = orderNerveRealizationVertex (C.vertex (Fin.last (n + 1))) := by
  obtain ⟨i, u, hu⟩ := (arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex)
    C.edge _).mp ⟨s, rfl⟩
  have he := hu.trans h
  by_cases hi : i.val = 0
  · have hc := (C.edge_coordinates i u (C.vertex (Fin.last (n + 1)))).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates P z
        (C.vertex (Fin.last (n + 1)))) he).trans
          (C.lastEdge_coordinates t (C.vertex (Fin.last (n + 1)))))
    have h₀ : C.vertex i.castSucc ≠ C.vertex (Fin.last (n + 1)) := C.vne (by dsimp; omega)
    have h₁ : C.vertex i.succ ≠ C.vertex (Fin.last (n + 1)) := C.vne (by
      have hn := C.positive
      dsimp
      omega)
    have hz : C.vertex 0 ≠ C.vertex (Fin.last (n + 1)) := C.vne (by simp)
    simp only [if_neg h₀, if_neg h₁, if_neg hz,
      ite_true, mul_zero, mul_one, add_zero] at hc
    have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
    exact Or.inl (h.trans (by rw [ht]; exact C.lastEdge.target))
  · have hc := (C.edge_coordinates i u (C.vertex 0)).symm.trans
      ((congrArg (fun z => orderNerveRealizationCoordinates P z (C.vertex 0)) he).trans
        (C.lastEdge_coordinates t (C.vertex 0)))
    have h₀ : C.vertex i.castSucc ≠ C.vertex 0 := C.vne (by simpa using hi)
    have h₁ : C.vertex i.succ ≠ C.vertex 0 := C.vne (by simp)
    have hz : C.vertex (Fin.last (n + 1)) ≠ C.vertex 0 := C.vne (by simp)
    simp only [if_neg h₀, if_neg h₁, if_neg hz,
      ite_true, mul_zero, mul_one, zero_add, add_zero] at hc
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
    exact Or.inr (h.trans (by rw [ht]; exact C.lastEdge.source))

def traversal : Path (orderNerveRealizationVertex (C.vertex 0))
    (orderNerveRealizationVertex (C.vertex 0)) := C.prefix.trans C.lastEdge

theorem traversal_fiber s t (h : C.traversal s = C.traversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
  path_trans_loop_fiber C.prefix C.lastEdge C.prefix_injective C.lastEdge_injective
    C.prefix_meet_last h

include C in
theorem height_ne {a b} (hne : a ≠ b) (h : a ≤ b ∨ b ≤ a) :
    C.height a ≠ C.height b := by
  rcases h with h | h
  · exact ne_of_lt (C.height_strict (lt_of_le_of_ne h hne))
  · exact (ne_of_lt (C.height_strict (lt_of_le_of_ne h hne.symm))).symm

include C in
theorem support_pair [Fintype P] x :
    ∃ a b, a ≠ b ∧ (a ≤ b ∨ b ≤ a) ∧
      ∀ p, p ≠ a → p ≠ b → orderNerveRealizationCoordinates P x p = 0 := by
  let c := orderNerveRealizationCoordinates P x
  have hpositive : ∃ a, 0 < c a := by
    by_contra hn
    push_neg at hn
    have hs : ∑ a, c a ≤ 0 := Finset.sum_nonpos (fun a _ => hn a)
    have he := orderNerveRealizationCoordinates_sum x
    linarith
  obtain ⟨a, ha⟩ := hpositive
  have hc := orderNerveRealizationCoordinates_support_chain x
  by_cases hb : ∃ b, b ≠ a ∧ 0 < c b
  · obtain ⟨b, hba, hb⟩ := hb
    have hab := hc ha hb hba.symm
    refine ⟨a, b, hba.symm, hab, ?_⟩
    intro p hpa hpb
    apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
    by_contra hp
    have hp' := lt_of_not_ge hp
    have h₁ := C.height_ne hba.symm hab
    have h₂ := C.height_ne hpa (hc hp' ha hpa)
    have h₃ := C.height_ne hpb (hc hp' hb hpb)
    have ha₁ := C.height_le a
    have hb₁ := C.height_le b
    have hp₁ := C.height_le p
    omega
  · have hz : ∀ p, p ≠ a → c p = 0 := by
      intro p hpa
      apply le_antisymm _ (orderNerveRealizationCoordinates_nonneg x p)
      exact le_of_not_gt (fun hp => hb ⟨p, hpa, hp⟩)
    let k := C.vertex.symm a
    by_cases hk : k = Fin.last (n + 1)
    · have he :=
        (congrArg C.vertex hk).symm.trans (C.vertex.apply_symm_apply a)
      refine ⟨a, C.vertex 0, ?_, ?_, fun p hpa _ => hz p hpa⟩
      · grind
      · rw [← he]
        exact C.closing
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hk
      have he :=
        (congrArg C.vertex hi).trans (C.vertex.apply_symm_apply a)
      refine ⟨a, C.vertex i.succ, ?_, ?_, fun p hpa _ => hz p hpa⟩
      · grind
      · rw [← he]
        exact C.consecutive i

theorem traversal_surjective : Function.Surjective C.traversal := by
  letI : Fintype P := Fintype.ofEquiv (Fin (n + 2)) C.vertex
  intro x
  obtain ⟨a, b, hne, hab, hs⟩ := C.support_pair x
  rcases C.edges a b hne hab with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support (C.consecutive i)
      (C.vne (by simp)) x (fun p h₀ h₁ => hs p h₁ h₀)
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inl ((arcConcat_range n (orderNerveRealizationVertex ∘ C.vertex) C.edge x).mpr
      ⟨i, t, ht⟩)
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x hs
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := orderNerveComparablePath_of_support C.closing
      (C.vne (by simp)) x (fun p h₀ h₁ => hs p h₁ h₀)
    change x ∈ Set.range (C.prefix.trans C.lastEdge)
    rw [Path.trans_range]
    exact Or.inr ⟨t, ht⟩

def boundaryHomeomorph : orderNerveRealization P ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  (simpleLoopBoundaryHomeomorph C.traversal C.traversal_surjective C.traversal_fiber).symm

end FinitePosetCycle
end FiniteChains.Comb
end

section
/-! The explicit cycle boundary parametrization is natural under a map
preserving the ordered vertex enumeration. Pending Lean verification. -/

open scoped unitInterval
open Topology


namespace FiniteChains.RelativeAttachment

theorem arcConcat_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) n (v : Fin (n + 2) → X) (w : Fin (n + 2) → Y)
    (F : ∀ i : Fin (n + 1), Path (v i.castSucc) (v i.succ))
    (G : ∀ i : Fin (n + 1), Path (w i.castSucc) (w i.succ))
    (h : ∀ i t, f (F i t) = G i t) t :
    f (arcConcat n v F t) = arcConcat n w G t := by
  induction n generalizing t with
  | zero => exact h 0 t
  | succ n ih =>
    simp [arcConcat, Path.trans_apply]
    split_ifs
    · tauto
    · tauto

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb
open RelativeAttachment

theorem orderNerveComparablePath_natural_bijective {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hb : Function.Bijective f) {a b} (h : a ≤ b ∨ b ≤ a)
    (h' : f a ≤ f b ∨ f b ≤ f a) t :
    orderNerveRealizationMap f hf (orderNerveComparablePath h t) =
      orderNerveComparablePath h' t := by
  apply orderNerveRealizationCoordinates_injective Q
  funext q
  obtain ⟨p, rfl⟩ := hb.2 q
  rw [orderNerveRealizationCoordinates_map_injective f hf hb.1]
  simp [orderNerveComparablePath_coordinates, hb.1.eq_iff]

namespace FinitePosetCycle

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ}
  (C : FinitePosetCycle P n) (D : FinitePosetCycle Q n)
  (f : P → Q) (hf : Monotone f) (hv : ∀ i, f (C.vertex i) = D.vertex i)

include hv in
theorem vertex_map_bijective : Function.Bijective f := by
  constructor
  · intro a b hab
    obtain ⟨i, rfl⟩ := C.vertex.surjective a
    obtain ⟨j, rfl⟩ := C.vertex.surjective b
    rw [hv, hv] at hab
    exact congrArg C.vertex (D.vertex.injective hab)
  · intro q
    obtain ⟨i, rfl⟩ := D.vertex.surjective q
    exact ⟨C.vertex i, hv i⟩

include hv in
theorem edge_natural i t :
    orderNerveRealizationMap f hf (C.edge i t) = D.edge i t := by
  have h' :=
    (C.consecutive i).imp (fun h => hf h) (fun h => hf h)
  have h := orderNerveComparablePath_natural_bijective f hf
    (C.vertex_map_bijective D f hv) (C.consecutive i) h' t
  grind [edge, orderNerveComparablePath_coordinates, orderNerveRealizationCoordinates_injective]

include hv in
theorem lastEdge_natural t :
    orderNerveRealizationMap f hf (C.lastEdge t) = D.lastEdge t := by
  have h' :=
    C.closing.imp (fun h => hf h) (fun h => hf h)
  have h := orderNerveComparablePath_natural_bijective f hf
    (C.vertex_map_bijective D f hv) C.closing h' t
  grind [lastEdge, orderNerveComparablePath_coordinates, orderNerveRealizationCoordinates_injective]

include hv in
theorem traversal_natural t :
    orderNerveRealizationMap f hf (C.traversal t) = D.traversal t := by
  have hp := arcConcat_natural (orderNerveRealizationMap f hf) n
    (orderNerveRealizationVertex ∘ C.vertex) (orderNerveRealizationVertex ∘ D.vertex)
    C.edge D.edge (C.edge_natural D f hf hv)
  simp [traversal, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact C.lastEdge_natural D f hf hv _

theorem boundaryHomeomorph_traversal t :
    C.boundaryHomeomorph (C.traversal t) =
      unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) := by
  apply C.boundaryHomeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change C.traversal t = simpleLoopBoundaryHomeomorph C.traversal
    C.traversal_surjective C.traversal_fiber
      (unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t))
  simp [simpleLoopBoundaryHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, simpleLoopSquareHomeomorph_traversal]

include hv in
theorem boundaryHomeomorph_natural x :
    D.boundaryHomeomorph (orderNerveRealizationMap f hf x) = C.boundaryHomeomorph x := by
  obtain ⟨t, rfl⟩ := C.traversal_surjective x
  rw [C.traversal_natural D f hf hv, D.boundaryHomeomorph_traversal,
    C.boundaryHomeomorph_traversal]

theorem boundaryHomeomorph_natural_cast {m} (D' : FinitePosetCycle Q m)
    hnm f' hf'
    (hv' : ∀ i, f' (C.vertex i) = D'.vertex (Fin.cast (congrArg (fun k => k + 2) hnm) i))
    x :
    D'.boundaryHomeomorph (orderNerveRealizationMap f' hf' x) = C.boundaryHomeomorph x := by
  subst m
  exact C.boundaryHomeomorph_natural D' f' hf' hv' x

end FinitePosetCycle
end FiniteChains.Comb
end

section
/-! Actual affine realization of composable order-edge words, with exact
monotone-map naturality. Pending Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.Comb
open ContinuousEdgeWords CategoryTheory

variable {P : Type} [PartialOrder P]

def affineOrderWordPath (l : List ((orderCx P).E × Bool)) {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) :
    Path (orderNerveRealizationVertex a) (orderNerveRealizationVertex b) :=
  realize (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
    (fun e => orderNerveAffineEdgePath (P := P) e.property) l hl

theorem affineGermPath_coordinates g t p :
    orderNerveRealizationCoordinates P
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath (P := P) e.property) g t) p =
      (1 - (t : ℝ)) * (if germSrc (orderCx P).src (orderCx P).tgt g = p then 1 else 0) +
        (t : ℝ) * (if germTgt (orderCx P).src (orderCx P).tgt g = p then 1 else 0) := by
  rcases g with ⟨e, b⟩
  cases b
  · simp [germPath, Path.symm_apply, Function.comp_apply, orderNerveAffineEdgePath_coordinates,
      unitInterval.coe_symm_eq, germSrc_false, germTgt_false]
    ring
  · exact orderNerveAffineEdgePath_coordinates e.property t p

theorem comparablePath_homotopic_single {a b : P} (h : a ≤ b ∨ b ≤ a)
    (g : (orderCx P).E × Bool)
    (hs : a = germSrc (orderCx P).src (orderCx P).tgt g)
    (ht : germTgt (orderCx P).src (orderCx P).tgt g = b) :
    (orderNerveComparablePath h).Homotopic (affineOrderWordPath [g] ⟨hs, ht⟩) := by
  subst a
  subst b
  have he : orderNerveComparablePath h =
      germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath (P := P) e.property) g := by
    apply Path.ext
    funext t
    apply orderNerveRealizationCoordinates_injective P
    funext p
    rw [orderNerveComparablePath_coordinates, affineGermPath_coordinates]
  rw [he]
  exact (Path.Homotopic.trans_refl _).symm

theorem affineWord_map_vertex {Q : Type} [PartialOrder Q]
    (f : P → Q) hf p :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex p) =
      orderNerveRealizationVertex (f p) :=
  congrArg (fun k => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ p))

theorem affineGermPath_map {Q : Type} [PartialOrder Q]
    (f : P → Q) hf g t :
    orderNerveRealizationMap f hf
      (germPath (orderCx P).src (orderCx P).tgt (orderNerveRealizationVertex (P := P))
        (fun e => orderNerveAffineEdgePath (P := P) e.property) g t) =
      germPath (orderCx Q).src (orderCx Q).tgt (orderNerveRealizationVertex (P := Q))
        (fun e => orderNerveAffineEdgePath (P := Q) e.property)
        ((orderCxMap f hf).onE g.1, g.2) t := by
  rcases g with ⟨e, b⟩
  cases b
  · change orderNerveRealizationMap f hf
      (orderNerveAffineEdgePath e.property (unitInterval.symm t)) =
        orderNerveAffineEdgePath (hf e.property) (unitInterval.symm t)
    simpa [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property)
        (Or.inl (hf e.property)) (unitInterval.symm t)
  · change orderNerveRealizationMap f hf (orderNerveAffineEdgePath e.property t) =
      orderNerveAffineEdgePath (hf e.property) t
    simpa [orderNerveComparablePath, dif_pos e.property, dif_pos (hf e.property)] using
      orderNerveComparablePath_natural f hf (Or.inl e.property) (Or.inl (hf e.property)) t

theorem affineOrderWordPath_map {Q : Type} [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (l : List ((orderCx P).E × Bool)) {a b : P}
    (hl : IsPath (orderCx P).src (orderCx P).tgt l a b) (t : I) :
    orderNerveRealizationMap f hf (affineOrderWordPath l hl t) =
      affineOrderWordPath (mapPath (orderCxMap f hf) l)
        (isPath_mapPath (orderCxMap f hf) hl) t := by
  induction l generalizing a t with
  | nil =>
    cases hl
    exact affineWord_map_vertex f hf b
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    simp [affineOrderWordPath, realize, mapPath, List.map_cons, Path.trans_apply, Path.cast_coe]
    split_ifs with hhalf
    · exact affineGermPath_map f hf g _
    · rcases g with ⟨e, direction⟩
      cases direction <;> simpa [affineOrderWordPath, mapPath] using
        ih ht ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩

end FiniteChains.Comb
end

section
/-! A monotone image of an explicit cycle reads its ordered edge word by
an actual endpoint-preserving path homotopy. Pending Lean verification. -/

open scoped unitInterval Topology

namespace FiniteChains.Comb.FinitePosetCycle
open RelativeAttachment ContinuousEdgeWords

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ}
  (C : FinitePosetCycle P n) (f : P → Q) (hf : Monotone f)

def mappedEdge (i : Fin (n + 1)) :=
  orderNerveComparablePath ((C.consecutive i).imp (fun h => hf h) (fun h => hf h))

def mappedLastEdge := orderNerveComparablePath (C.closing.imp (fun h => hf h) (fun h => hf h))

def mappedLoop : Path (orderNerveRealizationVertex (f (C.vertex 0)))
    (orderNerveRealizationVertex (f (C.vertex 0))) :=
  (arcConcat n (fun i => orderNerveRealizationVertex (f (C.vertex i)))
    (C.mappedEdge f hf)).trans (C.mappedLastEdge f hf)

theorem mappedLoop_apply t :
    C.mappedLoop f hf t = orderNerveRealizationMap f hf (C.traversal t) := by
  have hp := arcConcat_natural (orderNerveRealizationMap f hf) n
    (orderNerveRealizationVertex ∘ C.vertex)
    (fun i => orderNerveRealizationVertex (f (C.vertex i))) C.edge (C.mappedEdge f hf)
    (fun i s => orderNerveComparablePath_natural f hf
      (C.consecutive i) ((C.consecutive i).imp (fun h => hf h) (fun h => hf h)) s)
  simp [mappedLoop, traversal, Path.trans_apply]
  split_ifs
  · exact (hp _).symm
  · exact (orderNerveComparablePath_natural f hf C.closing
      (C.closing.imp (fun h => hf h) (fun h => hf h)) _).symm

variable (g : Fin (n + 2) → (orderCx Q).E × Bool)
  (hs : ∀ i, f (C.vertex i) = germSrc (orderCx Q).src (orderCx Q).tgt (g i))
  (ht : ∀ i : Fin (n + 1), germTgt (orderCx Q).src (orderCx Q).tgt (g i.castSucc) =
    f (C.vertex i.succ))
  (hclose : germTgt (orderCx Q).src (orderCx Q).tgt (g (Fin.last (n + 1))) = f (C.vertex 0))

def mappedWordValid : IsPath (orderCx Q).src (orderCx Q).tgt (List.ofFn g)
    (f (C.vertex 0)) (f (C.vertex 0)) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  exact (isPath_ofFn _ _ (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc)
    (fun i => hs i.castSucc) ht).append ⟨hs _, hclose⟩

theorem mappedLoop_homotopic_word :
    (C.mappedLoop f hf).Homotopic
      (affineOrderWordPath (List.ofFn g) (C.mappedWordValid f g hs ht hclose)) := by
  have hp := (arcConcat_homotopic_concat n
      (fun i => orderNerveRealizationVertex (f (C.vertex i))) (C.mappedEdge f hf)).trans
    (concat_homotopic_realize_ofFn (orderCx Q).src (orderCx Q).tgt
      (orderNerveRealizationVertex (P := Q)) (fun e => orderNerveAffineEdgePath (P := Q) e.property)
      (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc) (fun i => hs i.castSucc) ht
      (C.mappedEdge f hf) (fun i => comparablePath_homotopic_single
        ((C.consecutive i).imp (fun h => hf h) (fun h => hf h)) _ (hs i.castSucc) (ht i)))
  have hl := comparablePath_homotopic_single
    (C.closing.imp (fun h => hf h) (fun h => hf h)) (g (Fin.last (n + 1)))
    (hs _) hclose
  have H := (hp.hcomp hl).trans
    (realize_append (orderCx Q).src (orderCx Q).tgt (orderNerveRealizationVertex (P := Q))
      (fun e => orderNerveAffineEdgePath (P := Q) e.property)
      (List.ofFn (fun i => g i.castSucc)) [g (Fin.last (n + 1))]
      (isPath_ofFn _ _ (n + 1) (f ∘ C.vertex) (fun i => g i.castSucc)
        (fun i => hs i.castSucc) ht) ⟨hs _, hclose⟩)
  have he : List.ofFn (fun i => g i.castSucc) ++ [g (Fin.last (n + 1))] =
      List.ofFn g := by simpa using (List.ofFn_succ' g).symm
  aesop

end FiniteChains.Comb.FinitePosetCycle
end

/-! Radial identification of an actual order-nerve cone with a genuine normed
disk. The input is the boundary homeomorphism; the extension, its inverse,
continuity, and exact boundary restriction are constructed here. -/

namespace FiniteChains.RelativeAttachment
open scoped unitInterval

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]


def ballRadialQuotient : C(I × UnitBoundary E, ClosedUnitBall E) where
  toFun rx := ⟨(rx.1 : ℝ) • rx.2.val, (fun E r x => by grind [norm_smul, Real.norm_of_nonneg, x.property]) E rx.1 rx.2⟩
  continuous_toFun := by
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] theorem ballRadialQuotient_norm r x :
    ‖(ballRadialQuotient E (r, x)).val‖ = (r : ℝ) := by
  erw [norm_smul, Real.norm_of_nonneg r.property.1, x.property, mul_one]

@[simp] theorem ballRadialQuotient_one x :
    ballRadialQuotient E (1, x) = unitBoundaryInclusion E x := by
  ext
  exact one_smul ℝ x.val

theorem ballRadialQuotient_eq_iff a b :
    ballRadialQuotient E a = ballRadialQuotient E b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  constructor
  · intro h
    have hn := (ballRadialQuotient_norm E a.1 a.2).symm.trans
      ((congrArg (fun x => ‖x.val‖) h).trans
        (ballRadialQuotient_norm E b.1 b.2))
    have hr := Subtype.ext hn
    refine ⟨hr, ?_⟩
    by_cases hz : a.1 = 0
    · exact Or.inl hz
    · right
      ext
      have he := congrArg (fun x => x.val) h
      change (a.1 : ℝ) • a.2.val = (b.1 : ℝ) • b.2.val at he
      rw [← hr] at he
      have hrne := fun ha => hz (Subtype.ext ha)
      simpa [smul_smul, inv_mul_cancel₀ hrne, one_smul] using congrArg (fun x => (a.1 : ℝ)⁻¹ • x) he
  · rintro ⟨hr, hz | hx⟩
    · apply Subtype.ext
      change (a.1 : ℝ) • a.2.val = (b.1 : ℝ) • b.2.val
      rw [← hr, hz]
      simp
    · grind

theorem ballRadialQuotient_surjective (u : UnitBoundary E) :
    Function.Surjective (ballRadialQuotient E) := by
  intro x
  by_cases hx : x.val = 0
  · exact ⟨(0, u), Subtype.ext (by simp [ballRadialQuotient, hx])⟩
  · have hn := norm_ne_zero_iff.mpr hx
    let r : I := ⟨‖x.val‖, norm_nonneg _, x.property⟩
    let v : UnitBoundary E := ⟨‖x.val‖⁻¹ • x.val, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]⟩
    refine ⟨(r, v), Subtype.ext ?_⟩
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem unitBoundary_isCompact [ProperSpace E] : IsCompact {x : E | ‖x‖ = 1} := by
  simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1

end FiniteChains.RelativeAttachment

namespace FiniteChains.Comb
open RelativeAttachment
open scoped unitInterval

variable {P : Type} [PartialOrder P] [Fintype P] [Nonempty P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : orderNerveRealization P ≃ₜ UnitBoundary E)

def coneBallQuotient : C(I × orderNerveRealization P, ClosedUnitBall E) :=
  (ballRadialQuotient E).comp
    ⟨fun rx => (rx.1, e rx.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

theorem coneBallQuotient_surjective : Function.Surjective (coneBallQuotient e) := by
  let p₀ : P := Classical.choice inferInstance
  intro x
  obtain ⟨⟨r, u⟩, hu⟩ := ballRadialQuotient_surjective E
    (e (orderNerveRealizationVertex p₀)) x
  exact ⟨(r, e.symm u), by simpa [coneBallQuotient, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] using hu⟩

theorem coneBallQuotient_fibers a b :
    orderNerveRadialCone P a = orderNerveRadialCone P b ↔
      coneBallQuotient e a = coneBallQuotient e b := by
  rw [orderNerveRadialCone_eq_iff]
  erw [ballRadialQuotient_eq_iff]
  simp_all

/-- Extend a boundary homeomorphism radially over the actual order cone. -/
def orderNerveWithTopBallHomeomorph :
    orderNerveRealization (WithTop P) ≃ₜ ClosedUnitBall E := by
  letI : CompactSpace (UnitBoundary E) := isCompact_iff_compactSpace.mp
    (unitBoundary_isCompact E)
  letI : CompactSpace (orderNerveRealization P) := e.isClosedEmbedding.compactSpace
  exact quotientSameFibersHomeomorph (orderNerveRadialCone P) (coneBallQuotient e)
    ((orderNerveRadialCone P).continuous.isClosedMap.isQuotientMap
      (orderNerveRadialCone P).continuous (orderNerveRadialCone_surjective P))
    ((coneBallQuotient e).continuous.isClosedMap.isQuotientMap
      (coneBallQuotient e).continuous (coneBallQuotient_surjective e))
    (coneBallQuotient_fibers e)

theorem orderNerveWithTopBallHomeomorph_radial r x :
    orderNerveWithTopBallHomeomorph e (orderNerveRadialCone P (r, x)) =
      ballRadialQuotient E (r, e x) := by
  exact quotientSameFibersHomeomorph_apply _ _ _ _ _ (r, x)

/-- The boundary restriction is exactly the supplied map, with no reparametrization. -/
theorem orderNerveWithTopBallHomeomorph_boundary x :
    orderNerveWithTopBallHomeomorph e (orderNerveConeBase P x) =
      unitBoundaryInclusion E (e x) := by
  rw [← orderNerveRadialCone_one P x, orderNerveWithTopBallHomeomorph_radial,
    ballRadialQuotient_one]

end FiniteChains.Comb

namespace FiniteChains.Nerve
open FreeAbelianGroup

/-- The recursive list boundary is the alternating face sum in every degree. -/
theorem bdryOn_ofFn {P : Type*} n (v : Fin (n + 1) → P) :
    bdryOn (List.ofFn v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        of (List.ofFn (fun j => v (i.succAbove j))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, bdryOn_cons, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
      map_sum, map_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp

end FiniteChains.Nerve

namespace FiniteChains.Comb
open CategoryTheory FreeAbelianGroup
open scoped Simplicial
variable {P : Type} [PartialOrder P]

/-- An order-nerve simplex, with all its vertices retained in order. -/
def orderNerveVertexList {n : ℕ} (s : ComposableArrows P n) : List P :=
  List.ofFn s.obj

theorem orderNerveVertexList_chain {n : ℕ} (s : ComposableArrows P n) :
    List.IsChain (· ≤ ·) (orderNerveVertexList s) := by
  rw [orderNerveVertexList, List.isChain_iff_pairwise, List.pairwise_ofFn]
  intro i j hij
  exact s.monotone hij.le

theorem orderNerveVertexList_length {n : ℕ} (s : ComposableArrows P n) :
    (orderNerveVertexList s).length = n + 1 := List.length_ofFn

theorem orderNerveVertexList_injective n :
    Function.Injective (orderNerveVertexList (P := P) (n := n)) := by
  intro s t h
  exact CategoryTheory.Functor.ext (fun i => congrFun (List.ofFn_injective h) i)

/-- Every increasing list of the required length is a genuine Mathlib simplex. -/
def orderNerveOfVertexList (n : ℕ) (l : List P)
    (hl : List.IsChain (· ≤ ·) l) (hlen : l.length = n + 1) :
    ComposableArrows P n :=
  (show Monotone (fun i : Fin (n + 1) => l[i.val]'(by omega)) from by
      intro i j hij
      rcases hij.eq_or_lt with he | he
      · exact le_of_eq (congrArg (fun k : Fin (n + 1) => l[k.val]'(by omega)) he)
      · exact (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hl))
          i.val j.val (by omega) (by omega) he).functor

theorem orderNerveVertexList_ofVertexList (n : ℕ) (l : List P)
    (hl : List.IsChain (· ≤ ·) l) (hlen : l.length = n + 1) :
    orderNerveVertexList (orderNerveOfVertexList n l hl hlen) = l := by
  apply List.ext_getElem
  · simpa [orderNerveVertexList] using hlen.symm
  · intro i hi hj
    simp only [orderNerveVertexList, List.getElem_ofFn]
    rfl

/-- Coefficient-preserving encoding, in arbitrary degree. -/
def orderNerveGradedEncode (n : ℕ) :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun s => of (orderNerveVertexList s))

theorem orderNerveGradedEncode_single (n : ℕ) (s : ComposableArrows P n) (r : ℤ) :
    orderNerveGradedEncode n (Finsupp.single s r) = r • of (orderNerveVertexList s) :=
  Finsupp.linearCombination_single ℤ r s

def orderNerveGradedDecodeList (n : ℕ) (l : List P) :
    ComposableArrows P n →₀ ℤ := by
  classical
  exact if h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    then Finsupp.single h.choose 1 else 0

def orderNerveGradedDecode (n : ℕ) :
    Nerve.Ch P →ₗ[ℤ] (ComposableArrows P n →₀ ℤ) :=
  (lift (orderNerveGradedDecodeList n)).toIntLinearMap

theorem orderNerveGradedDecode_of (n : ℕ) (l : List P) :
    orderNerveGradedDecode n (of l) = orderNerveGradedDecodeList n l :=
  lift_apply_of _ _

theorem orderNerveGradedDecodeList_vertexList (n : ℕ) (s : ComposableArrows P n) :
    orderNerveGradedDecodeList n (orderNerveVertexList s) = Finsupp.single s 1 := by
  have h : ∃ t, orderNerveVertexList t = orderNerveVertexList s := ⟨s, rfl⟩
  rw [orderNerveGradedDecodeList, dif_pos h, orderNerveVertexList_injective n h.choose_spec]

theorem orderNerveGradedDecode_encode (n : ℕ) (c : ComposableArrows P n →₀ ℤ) :
    orderNerveGradedDecode n (orderNerveGradedEncode n c) = c := by
  induction c using Finsupp.induction_linear with
  | single s r =>
    rw [orderNerveGradedEncode_single, map_smul, orderNerveGradedDecode_of,
      orderNerveGradedDecodeList_vertexList]
    simp

  | _ => simp_all
theorem orderNerveGradedEncode_injective n :
    Function.Injective (orderNerveGradedEncode (P := P) n) := by
  intro c d h
  simpa [orderNerveGradedDecode_encode] using congrArg (orderNerveGradedDecode n) h

theorem orderNerveGradedEncode_decode (n : ℕ) {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    orderNerveGradedEncode n (orderNerveGradedDecode n c) = Nerve.lengthProjection (n + 1) c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [orderNerveGradedDecode_of, Nerve.lengthProjection_of]
    by_cases hlen : l.length = n + 1
    · have he := orderNerveVertexList_ofVertexList n l hl hlen
      rw [if_pos hlen, ← he, orderNerveGradedDecodeList_vertexList,
        orderNerveGradedEncode_single, one_smul]
    · have he : ¬ ∃ s : ComposableArrows P n, orderNerveVertexList s = l := by
        rintro ⟨s, rfl⟩
        exact hlen (orderNerveVertexList_length s)
      rw [if_neg hlen, orderNerveGradedDecodeList, dif_neg he, map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => simp_all

end FiniteChains.Comb

/-! Actual sheet separation in the universal cover of the descent pushout.
The map L→K∪D L identifies old vertices, so fundamental-group injection
alone is insufficient; the regular-cover labels supply the missing test.
No universal-cover embedding hypothesis is assumed. Unverified source. -/



namespace FiniteChains.Comb

namespace EdgeLabels
variable {X : Complex2.{u}} {G : Type v} [Group G]

def vertexRead (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1) (a : X.V) : UV X a → G :=
  Quotient.lift (fun p : PathFrom X a => read w p.val) (fun _ _ h => read_htpy w hw h)

end EdgeLabels

namespace PushoutSheets
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

def potential (v : L.V) : Q := if h : ∃ d, i.onV d = v then
  RegularCoverLabels.sheet p hp a hr h.choose else 1

include hiV in
theorem potential_core d : potential p hp a hr i (i.onV d) =
    RegularCoverLabels.sheet p hp a hr d := by
  have h : ∃ e, i.onV e = i.onV d := ⟨d, rfl⟩
  simp [potential, hiV h.choose_spec]

def labels : (pushoutComplex p i hiV hiE).E → Q
  | Sum.inl e => RegularCoverLabels.edge p hp a hr e
  | Sum.inr e => (potential p hp a hr i (L.src e.val))⁻¹ * potential p hp a hr i (L.tgt e.val)

include he in
theorem labels_pushE e : labels p hp a hr i hiV hiE (pushE p i e) =
    (potential p hp a hr i (L.src e))⁻¹ * potential p hp a hr i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE]
    rw [i.src_onE, i.tgt_onE, potential_core p hp a hr i hiV,
      potential_core p hp a hr i hiV]
    exact RegularCoverLabels.edge_projection p hp a hr he d
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

include he in
theorem read_pushPath {l} {v w}
    (hl : IsPath L.src L.tgt l v w) :
    EdgeLabels.read (labels p hp a hr i hiV hiE)
      (mapPath (pushoutMap p i hiV hiE hiF) l) =
      (potential p hp a hr i v)⁻¹ * potential p hp a hr i w := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ (potential p hp a hr i)
    (labels_pushE p hp a hr he i hiV hiE) hl

include he hiF in
theorem labels_rel f :
    EdgeLabels.read (labels p hp a hr i hiV hiE) ((pushoutComplex p i hiV hiE).att f) = 1 := by
  cases f with
  | inl f =>
      change EdgeLabels.read _ (mapPath (pushoutInl p i hiV hiE) (K.att f)) = 1
      rw [EdgeLabels.read_mapPath]
      exact RegularCoverLabels.edge_rel p hp a hr he f
  | inr f =>
      simpa [inv_mul_cancel, pushoutComplex, pushoutMap, mapPath, Sum.elim_inr] using read_pushPath p hp a hr he i hiV hiE hiF (L.att_isLoop f.val)

include hiV in
/-- An old vertex is determined by its projected vertex together with its
actual deck coordinate. Off-core vertices already retain their labels. -/
theorem pushV_potential_injective {v w}
    (hv : pushV p i v = pushV p i w)
    (hs : potential p hp a hr i v = potential p hp a hr i w) : v = w := by
  by_cases hvD : ∃ d, i.onV d = v
  · obtain ⟨d, rfl⟩ := hvD
    rw [pushV_of_mem p hiV] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · grind [pushV_of_mem, potential_core, RegularCoverLabels.sheet_fibre_injective]
    · rw [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩] at hv
      exact (Sum.inl_ne_inr hv).elim
  · rw [pushV_of_off p i ⟨v, fun d hd => hvD ⟨d, hd⟩⟩] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · obtain ⟨e, rfl⟩ := hwD
      rw [pushV_of_mem p hiV] at hv
      exact (Sum.inr_ne_inl hv).elim
    · rw [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩] at hv
      exact congrArg (fun x => x.val) (Sum.inr.inj hv)

theorem read_univLift v₀ v :
    EdgeLabels.vertexRead (labels p hp a hr i hiV hiE)
      (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i v₀)
      (univLiftV v₀ (pushoutMap p i hiV hiE hiF) v) =
      (potential p hp a hr i v₀)⁻¹ * potential p hp a hr i (endV v) := by
  induction v using UV.ind with
  | h l => exact read_pushPath p hp a hr he i hiV hiE hiF l.property

include hp hr he in
theorem univLift_endpoint_reflect v₀ {v w}
    (h : univLiftV v₀ (pushoutMap p i hiV hiE hiF) v =
      univLiftV v₀ (pushoutMap p i hiV hiE hiF) w) : endV v = endV w := by
  apply pushV_potential_injective p hp a hr i hiV
  · have hv := congrArg endV h
    simpa [endV_univLiftV, pushoutMap] using hv
  · have hv := congrArg (EdgeLabels.vertexRead (labels p hp a hr i hiV hiE)
      (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i v₀)) h
    rw [read_univLift p hp a hr he i hiV hiE hiF v₀ v,
      read_univLift p hp a hr he i hiV hiE hiF v₀ w] at hv
    exact mul_left_cancel hv

include hp hr he in
theorem univLift_vertices_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF)) := by
  intro v w h
  have hv := univLift_endpoint_reflect p hp a hr he i hiV hiE hiF (i.onV d₀) h
  obtain ⟨g, hg, _⟩ := (isRegular_univProj (X := L) (x₀ := i.onV d₀)).simply_transitive v w hv
  change deckV g v = w at hg
  have hfix : deckV (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀) g)
      (univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF) v) =
      univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF) v := by
    rw [← univLiftV_deckV, hg, h]
  have hgone := PushoutFundamental.pi1_pushoutMap_injective p i hiV hiE hiF hD hL d₀ ht
    ((deckV_free _ _ _ hfix).trans (map_one _).symm)
  simp_all [deckV_one]

end PushoutSheets
end FiniteChains.Comb

/-! The actual L-copy in the universal pushout is injective on all cells.
The base map itself identifies old cells; source/base vertices and the
covering lifting uniqueness recover them. Unverified source. -/

namespace FiniteChains.Comb.PushoutSheets
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

include hp hiV hiE in
theorem pushE_injective_at_source {e f}
    (hs : L.src e = L.src f) (hf : pushE p i e = pushE p i f) : e = f := by
  by_cases heD : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := heD
    rw [pushE_of_mem p hiE] at hf
    by_cases hfD : ∃ e, i.onE e = f
    · obtain ⟨e, rfl⟩ := hfD
      rw [pushE_of_mem p hiE] at hf
      have hsrc := hiV (by simpa [i.src_onE] using hs)
      have hproj := Sum.inl.inj hf
      have hh := liftGerm_unique hp (x := (d, true)) (y := (e, true)) rfl hsrc.symm
        (congrArg (fun z => (z, true)) hproj)
      exact congrArg i.onE (congrArg Prod.fst hh)
    · rw [pushE_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      exact (Sum.inl_ne_inr hf).elim
  · rw [pushE_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onE d = f
    · obtain ⟨d, rfl⟩ := hfD
      rw [pushE_of_mem p hiE] at hf
      exact (Sum.inr_ne_inl hf).elim
    · rw [pushE_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      exact congrArg (fun x => x.val) (Sum.inr.inj hf)

include hp hiV hiF in
theorem pushF_injective_at_base {e f}
    (hs : L.base e = L.base f) (hf : pushF p i e = pushF p i f) : e = f := by
  by_cases heD : ∃ d, i.onF d = e
  · obtain ⟨d, rfl⟩ := heD
    rw [pushF_of_mem p hiF] at hf
    by_cases hfD : ∃ e, i.onF e = f
    · obtain ⟨e, rfl⟩ := hfD
      rw [pushF_of_mem p hiF] at hf
      have hbase := hiV (by simpa [i.base_onF] using hs)
      have hproj := Sum.inl.inj hf
      have hh := hp.cell.1 (Subtype.ext (Prod.ext hproj hbase))
      exact congrArg i.onF hh
    · rw [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      exact (Sum.inl_ne_inr hf).elim
  · rw [pushF_of_off p i ⟨e, fun d hd => heD ⟨d, hd⟩⟩] at hf
    by_cases hfD : ∃ d, i.onF d = f
    · obtain ⟨d, rfl⟩ := hfD
      rw [pushF_of_mem p hiF] at hf
      exact (Sum.inr_ne_inl hf).elim
    · rw [pushF_of_off p i ⟨f, fun d hd => hfD ⟨d, hd⟩⟩] at hf
      exact congrArg (fun x => x.val) (Sum.inr.inj hf)

include hp hr he in
theorem univLift_edges_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onE := by
  intro e f h
  have hv :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD hL d₀ ht
      (congrArg (fun e => e.val.1) h)
  have hs :=
    e.property.symm.trans ((congrArg endV hv).trans f.property)
  have hb := pushE_injective_at_source p hp i hiV hiE hs
    (congrArg (fun e => e.val.2) h)
  exact Subtype.ext (Prod.ext hv hb)

include hp hr he in
theorem univLift_faces_injective (hD : IsConnected D) (hL : IsConnected L)
    d₀ (ht : Pi1Trivial i) :
    Function.Injective (univLift L (pushoutMap p i hiV hiE hiF) (i.onV d₀)).onF := by
  intro e f h
  have hv :=
    univLift_vertices_injective p hp a hr he i hiV hiE hiF hD hL d₀ ht
      (congrArg (fun f => f.val.1) h)
  have hs :=
    e.property.symm.trans ((congrArg endV hv).trans f.property)
  have hb := pushF_injective_at_base p hp i hiV hiF hs
    (congrArg (fun f => f.val.2) h)
  exact Subtype.ext (Prod.ext hv hb)

end FiniteChains.Comb.PushoutSheets

/-! Actual oriented edge subdivisions of quotient cubes. -/


namespace FiniteChains.Davis
open RACG Mirror Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}

def cubePositiveVertex (c : QCube A) : QCube A :=
  ⟨∅, c.sgn, by simp [IsSimplex], fun _ h => by simp at h⟩

def cubeNegativeVertex (c : QCube A) (v : V) : QCube A :=
  ⟨∅, Function.update c.sgn v 1, by simp [IsSimplex],
    fun _ h => by simp at h⟩

theorem cubePositiveVertex_lt (c : QCube A) (v : V) (hv : v ∈ c.spx) :
    cubePositiveVertex c < c := by
  refine lt_of_le_of_ne ⟨Finset.empty_subset _, fun _ _ => rfl⟩ ?_
  intro h
  have hs : c.spx = ∅ := (congrArg QCube.spx h).symm
  simp [hs] at hv

theorem cubeNegativeVertex_lt (c : QCube A) (v : V) (hv : v ∈ c.spx) :
    cubeNegativeVertex c v < c := by
  refine lt_of_le_of_ne ⟨Finset.empty_subset _, ?_⟩ ?_
  · intro w hw
    have hne : w ≠ v := fun h => hw (h.symm ▸ hv)
    exact Function.update_of_ne hne _ _
  · intro h
    have hs : c.spx = ∅ := (congrArg QCube.spx h).symm
    simp [hs] at hv

/-- The two strict radial half-edges in the chosen free direction. -/
def cubeEdgeSubdivision (c : QCube A) v (hv : v ∈ c.spx) :
    (strictOrderCx (QCube A)).E →₀ ℤ :=
  Finsupp.single ⟨(cubeNegativeVertex c v, c), cubeNegativeVertex_lt c v hv⟩ 1 -
    Finsupp.single ⟨(cubePositiveVertex c, c), cubePositiveVertex_lt c v hv⟩ 1

/-- This actual subdivision has the positive endpoint minus the negative endpoint as boundary. -/
theorem cubeEdgeSubdivision_boundary c v hv :
    Comb.bdry1 (strictOrderCx (QCube A)) (cubeEdgeSubdivision c v hv) =
      Finsupp.single (cubePositiveVertex c) 1 - Finsupp.single (cubeNegativeVertex c v) 1 := by
  simp only [cubeEdgeSubdivision, map_sub, Comb.bdry1_single, one_smul]
  simp only [strictOrderCx]
  abel

theorem cubeEndpoints_ne (c : QCube A) (v : V) (hv : v ∈ c.spx) :
    cubeNegativeVertex c v ≠ cubePositiveVertex c := by
  intro h
  have he := congrArg (fun d => d.sgn v) h
  have hv0 := c.sgn_eq_zero v hv
  simp [cubeNegativeVertex, cubePositiveVertex, hv0] at he

/-- For a genuine one-dimensional cube these are its actual oriented subdivided edges. -/
def oneCubeSubdivision (c : QCube A) v (hs : c.spx = {v}) :
    (strictOrderCx (QCube A)).E →₀ ℤ :=
  cubeEdgeSubdivision c v (by rw [hs]; simp)

theorem oneCubeSubdivision_boundary c v hs :
    Comb.bdry1 (strictOrderCx (QCube A)) (oneCubeSubdivision c v hs) =
      Finsupp.single (cubePositiveVertex c) 1 - Finsupp.single (cubeNegativeVertex c v) 1 :=
  cubeEdgeSubdivision_boundary c v _

theorem cubeEdgeSubdivision_ne_zero (c : QCube A) (v : V) (hv : v ∈ c.spx) :
    cubeEdgeSubdivision c v hv ≠ 0 := by
  intro h
  have hb := congrArg (Comb.bdry1 (strictOrderCx (QCube A))) h
  rw [cubeEdgeSubdivision_boundary, map_zero] at hb
  have he := congrArg (fun z => z (cubePositiveVertex c)) hb
  simp [Ne.symm (cubeEndpoints_ne c v hv)] at he

theorem cubeEdgeSubdivision_filter_tgt d c v hv :
    (cubeEdgeSubdivision d v hv).filter
      (fun e : (strictOrderCx (QCube A)).E => e.1.2 = c) =
      if d = c then cubeEdgeSubdivision d v hv else 0 := by
  by_cases h : d = c <;> simp [cubeEdgeSubdivision, h, Finsupp.filter_single_of_pos, Finsupp.filter_single_of_neg]


/-! Faithful subdivision of finite chains on actual one-dimensional quotient cubes. -/

abbrev QEdge (A : CommRel V) := {c : QCube A // c.spx.card = 1}

def qEdgeDirection (c : QEdge A) : V :=
  Classical.choose (Finset.card_eq_one.mp c.2)

theorem qEdge_free_direction (c : QEdge A) : c.1.spx = {qEdgeDirection c} :=
  Classical.choose_spec (Finset.card_eq_one.mp c.2)


def qEdgeSubdivision (c : QEdge A) : (strictOrderCx (QCube A)).E →₀ ℤ :=
  oneCubeSubdivision c.1 (qEdgeDirection c) (qEdge_free_direction c)

theorem qEdgeSubdivision_eq (c : QEdge A) (v : V) (hs : c.1.spx = {v}) :
    qEdgeSubdivision c = oneCubeSubdivision c.1 v hs := by
  have he := (fun c v hs => Finset.singleton_inj.mp ((qEdge_free_direction c).symm.trans hs)) c v hs
  subst v
  rfl

def qEdgeChainSubdivision : (QEdge A →₀ ℤ) →ₗ[ℤ]
    ((strictOrderCx (QCube A)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ qEdgeSubdivision

theorem qEdgeSubdivision_ne_zero (c : QEdge A) : qEdgeSubdivision c ≠ 0 :=
  cubeEdgeSubdivision_ne_zero c.1 (qEdgeDirection c) (by rw [qEdge_free_direction]; simp)

theorem qEdgeChainSubdivision_filter_top (r : QEdge A →₀ ℤ) (c : QEdge A) :
    (qEdgeChainSubdivision r).filter
      (fun e : (strictOrderCx (QCube A)).E => e.1.2 = c.1) = r c • qEdgeSubdivision c := by
  induction r using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add r s hr hs => simp_all [map_add, Finsupp.filter_add, Finsupp.add_apply, add_smul]
  | single d n =>
      rw [qEdgeChainSubdivision, Finsupp.linearCombination_single, Finsupp.filter_smul]
      change n • (cubeEdgeSubdivision d.1 (qEdgeDirection d)
        (by rw [qEdge_free_direction]; simp)).filter _ = _
      rw [cubeEdgeSubdivision_filter_tgt]
      by_cases hd : d = c
      · aesop
      · aesop

theorem qEdgeChainSubdivision_injective : Function.Injective (qEdgeChainSubdivision (A := A)) := by
  intro r s h
  have hz : qEdgeChainSubdivision (r - s) = 0 := by rw [map_sub, h, sub_self]
  have hr : r - s = 0 := by
    ext c
    have he := congrArg (Finsupp.filter
      (fun e => e.1.2 = c.1)) hz
    rw [qEdgeChainSubdivision_filter_top, Finsupp.filter_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (qEdgeSubdivision_ne_zero c)
  exact sub_eq_zero.mp hr

end FiniteChains.Davis

/-! Vanishing of an actual top-cone internal boundary reflects lower-interval two-cycles. -/

namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

theorem strictTopConeEdgeChain_filter_top (f : P → Q) hf
    c (hc : ∀ x, f x < c) (z : (strictOrderCx P).E →₀ ℤ) :
    (strictTopConeEdgeChain f hf c hc z).filter
      (fun t => t.1.2.2 = c) = strictTopConeEdgeChain f hf c hc z := by grind [Finsupp.filter_eq_self_iff, strictTopConeEdgeChain_eq_zero_off_top]

theorem strictLowerChain_filter_top c z :
    (chain2 (strictLowerIncl c) z).filter
      (fun t : (strictOrderCx P).F => t.1.2.2 = c) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add z w hz hw => simp_all
  | single t n =>
      change (Finsupp.mapDomain (strictLowerIncl c).onF (Finsupp.single t n)).filter _ = 0
      rw [Finsupp.mapDomain_single]
      apply Finsupp.filter_single_of_neg
      exact t.1.2.2.2.ne

/-- An actual tetrahedral fan has zero internal top boundary only if its base is a two-cycle. -/
theorem strictLowerCone_internal_boundary_reflects_cycle c
    (z : (strictOrderCx (Set.Iio c)).F →₀ ℤ)
    (hz : (strictOrdBoundary3
      (strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z)).filter
          (fun t : (strictOrderCx P).F => t.1.2.2 = c) = 0) :
    bdry2 (strictOrderCx (Set.Iio c)) z = 0 := by
  have hzero := strictLowerChain_filter_top c z
  simp [strictLowerIncl] at hzero
  rw [strictTopConeTriangleChain_boundary, Finsupp.filter_sub,
    strictTopConeEdgeChain_filter_top, hzero, sub_zero] at hz
  apply strictTopConeEdgeChain_injective Subtype.val (fun _ _ h => h) c
    (fun x : Set.Iio c => x.2) Subtype.val_injective
  rwa [map_zero]

/-- Every genuine tetrahedron chain with this top vertex is the cone of an actual interval chain. -/
theorem exists_strictLowerConeChain c (y : StrictOrdTet P →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2 = c) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y := by
  let f := strictTopConeTriangleTetrahedron Subtype.val (fun _ _ h => h) c
    (fun x : Set.Iio c => x.2)
  have hf : Function.Injective f := strictTopConeTriangleTetrahedron_injective _ _ _ _
    Subtype.val_injective
  refine ⟨y.comapDomain f hf.injOn, ?_⟩
  apply Finsupp.mapDomain_comapDomain _ hf
  intro t ht
  have he := hy t ht
  obtain ⟨⟨a, b, d, e⟩, hab, hbd, hde⟩ := t
  change e = c at he
  subst e
  refine ⟨⟨(⟨a, hab.trans (hbd.trans hde)⟩, ⟨b, hbd.trans hde⟩, ⟨d, hde⟩), hab, hbd⟩, ?_⟩
  rfl

/-- A top-supported tetrahedron chain without internal boundary has an actual lower two-cycle. -/
theorem exists_strictLowerConeCycle c (y : StrictOrdTet P →₀ ℤ)
    (hy : ∀ t ∈ y.support, t.1.2.2.2 = c)
    (hint : (strictOrdBoundary3 y).filter
      (fun t : (strictOrderCx P).F => t.1.2.2 = c) = 0) :
    ∃ z : (strictOrderCx (Set.Iio c)).F →₀ ℤ,
      bdry2 (strictOrderCx (Set.Iio c)) z = 0 ∧
      strictTopConeTriangleChain Subtype.val (fun _ _ h => h) c
        (fun x : Set.Iio c => x.2) z = y := by
  obtain ⟨z, hz⟩ := exists_strictLowerConeChain c y hy
  grind [strictLowerCone_internal_boundary_reflects_cycle]

end FiniteChains.Comb

