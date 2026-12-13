module

public import RequestProject.Amalgamation
public import RequestProject.FiniteExtension
public import RequestProject.TriangleComparison

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.Comb

/-! ### Proposition 3.11 for chains given by explicit inclusions -/
/-! ### Chains with explicit inclusions -/

/-- The inclusion of the first term of a chain into its `i`-th term. -/
def inclFrom (c : ℕ → Complex2) (inc : ∀ i, Hom (c i) (c (i + 1))) :
    ∀ i, Hom (c 0) (c i)
  | 0 => Hom.id (c 0)
  | i + 1 => (inc i).comp (inclFrom c inc i)

end FiniteChains.Comb

namespace FiniteChains.Comb.RelChainW

variable {D : Complex2.{u}} {c : ℕ → Complex2.{u}} {n : ℕ} (K : Complex2.{u}) {L L' : Complex2.{u}}
  {D' : Complex2.{u}} (q : Hom D' K) (j : Hom D' L) (j' : Hom D' L') (k : Hom L L')
  (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
  (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
  (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j')
include hkj

/-! ### The descended chain -/
/-! ### The induced maps of pushouts are inclusions -/

theorem pushoutFunctor_injV (hkV : Function.Injective k.onV) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onV := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a : K.V, F.onV (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w : OffV j, F.onV (Sum.inr w) = Sum.inr ⟨k.onV w.1, off_map_V hkV hkj w⟩ :=
    fun w => pushV_of_off q j' ⟨k.onV w.1, off_map_V hkV hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkV (congrArg Subtype.val (Sum.inr_injective h))))

theorem pushoutFunctor_injE (hkE : Function.Injective k.onE) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onE := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a : K.E, F.onE (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w : OffE j, F.onE (Sum.inr w) = Sum.inr ⟨k.onE w.1, off_map_E hkE hkj w⟩ :=
    fun w => pushE_of_off q j' ⟨k.onE w.1, off_map_E hkE hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkE (congrArg Subtype.val (Sum.inr_injective h))))

theorem pushoutFunctor_injF (hkF : Function.Injective k.onF) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onF := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a : K.F, F.onF (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w : OffF j, F.onF (Sum.inr w) = Sum.inr ⟨k.onF w.1, off_map_F hkF hkj w⟩ :=
    fun w => pushF_of_off q j' ⟨k.onF w.1, off_map_F hkF hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · simp_all
  · simp_all
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkF (congrArg Subtype.val (Sum.inr_injective h))))

end FiniteChains.Comb.RelChainW

namespace FiniteChains.Comb

/-! ### The initial pair of Lemma 3.1 as a map-carrying relative chain -/
/-! ### Acyclicity of the presentation complex, read off the exponent-sum matrix -/

variable {I J : Type u} [DecidableEq I] (r : J → FreeGroup I) in
theorem bdry2_presComplex_eq_expCol :
    bdry2 (presComplex r) = Finsupp.linearCombination ℤ (expCol r) := by
  refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
  erw [bdry2_pres_single, Finsupp.linearCombination_single, one_smul, expCol_eq_expVec]
  rfl

/-! Acyclicity of an arbitrary combinatorial two-complex gives the
bijective exponent boundary of its actual spanning-tree presentation. -/

theorem bdry2_presComplex_eq_expMatrix {A J : Type u} [DecidableEq A]
    (ρ : J → FreeGroup A) : bdry2 (presComplex ρ) = FiniteChains.expMatrix ρ := by
  rw [bdry2_presComplex_eq_expCol]
  rfl

theorem oneSheetProjection_bijective {Q B : Type u} [One Q] [Subsingleton Q] :
    Function.Bijective (Prod.snd : Q × B → B) := by
  constructor
  · intro a b h
    exact Prod.ext (Subsingleton.elim ..) h
  · intro b <;> simp_all

end FiniteChains.Comb

namespace FiniteChains.Comb.SpanningTree

variable {D : Complex2} (T : SpanningTree D) in
theorem expMatrix_bijective_of_acyclic (hD : IsAcyclic D) :
    Function.Bijective (FiniteChains.expMatrix (treeRel T)) := by
  let N : Subgroup (FreeGroup (NonTree T)) := ⊤
  let hN : ∀ f, treeRel T f ∈ N := fun _ => Subgroup.mem_top _
  letI : Subsingleton (CovQ T N) := QuotientGroup.subsingleton_quotient_top
  have htree :=
    (isAcyclic_iff_of_cell_bijections (treeCoverProj T N hN)
      oneSheetProjection_bijective oneSheetProjection_bijective oneSheetProjection_bijective).mpr hD
  have hcover :=
    coverComplex_isAcyclic_of_treeCover T N hN htree
  have hpres :=
    (isAcyclic_iff_of_cell_bijections (coverProj hN)
      ⟨fun _ _ _ => Subsingleton.elim .., fun x => ⟨1, Subsingleton.elim ..⟩⟩
      oneSheetProjection_bijective oneSheetProjection_bijective).mp hcover
  have hb : Function.Bijective (bdry2 (presComplex (treeRel T))) :=
    ⟨hpres.h2, fun z => hpres.h1 z (bdry1_presComplex (treeRel T) z)⟩
  simp_all [bdry2_presComplex_eq_expMatrix]

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.Comb

section
variable {D K : Complex2.{u}} {Q : Type v} [Group Q] (p : Hom D K) (hp : IsCovering p)
  (a : DeckAction D Q) (hr : IsRegular p a) (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)

/-! The geometric generation input for regular-cover descent is now a
theorem. -/

include hp in
theorem isConnected_of_covering (hD : IsConnected D) : IsConnected K := by
  intro x y
  obtain ⟨d, rfl⟩ := hp.surjV x
  obtain ⟨e, rfl⟩ := hp.surjV y
  obtain ⟨l, hl⟩ := hD d e
  exact ⟨mapPath p l, isPath_mapPath p hl⟩

include hp hr he hf in
/-- Every genuine two-cycle of every universal cover of the pushout lies
in the span of actual lifted spherical classes from L. -/
theorem regularCover_cycle_mem_pi2FromSub_span
    (hDconn : IsConnected D) (hD : IsAcyclic D) (d₀ : D.V)
    {L : Complex2} (i : Hom D L)
    hiV hiE
    hiF (hL : IsConnected L) (ht : Pi1Trivial i)
    x
    c
    (hc : bdry2 (uCover (pushoutComplex p i hiV hiE) x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub (pushoutMap p i hiV hiE hiF) x) := by
  have hT := isConnected_pushoutComplex p i hiV hiE
    (isConnected_of_covering p hp hDconn) hL d₀
  obtain ⟨l, hl⟩ := hT x ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀))
  apply pi2Generated_changeBase (pushoutMap p i hiV hiE hiF) hl _ c hc
  exact PushoutRelativeCopies.cycle_mem_span_at_core p hp a hr he hf i hiV hiE hiF
    hDconn hL d₀ ht hD hT

end

/-! Regular-cover descent for arbitrary cell sets, carrying the actual
inclusions. -/

theorem pushE_eq_inr_imp {D K L : Complex2} (p : Hom D K) i
    (hi : Function.Injective i.onE) (e : L.E) w
    (h : pushE p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onE d = e
  · grind [pushE_of_mem]
  · rw [pushE_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    grind

theorem pushF_eq_inr_imp {D K L : Complex2} (p : Hom D K) i
    (hi : Function.Injective i.onF) (e : L.F) w
    (h : pushF p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onF d = e
  · grind [pushF_of_mem]
  · rw [pushF_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    grind

/-- Only actual map properties used in descent; no finite-cell assumptions. -/
structure RelativeCellChain (c : ℕ → Complex2.{u}) (n : ℕ) where
  inc : ∀ i, Hom (c i) (c (i + 1))
  incV : ∀ i, Function.Injective (inc i).onV
  incE : ∀ i, Function.Injective (inc i).onE
  incF : ∀ i, Function.Injective (inc i).onF
  conn : ∀ i, IsConnected (c i)
  zero : ∀ i < n, ZeroPi2 (inc i)
  pi1 : ∀ i, 1 ≤ i → i ≤ n → Pi1Trivial (inclFrom c inc i)
  proper : ∀ i < n, (¬ Function.Surjective (inc i).onE) ∨
    (¬ Function.Surjective (inc i).onF)

end FiniteChains.Comb

namespace FiniteChains.Comb.RelativeCellChain

variable {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelativeCellChain c n)

theorem inclV i : Function.Injective (inclFrom c R.inc i).onV := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incV i).comp hi

theorem inclE i : Function.Injective (inclFrom c R.inc i).onE := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incE i).comp hi

theorem inclF i : Function.Injective (inclFrom c R.inc i).onF := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incF i).comp hi

variable {K : Complex2.{u}} (p : Hom (c 0) K)

def desc : ℕ → Complex2
  | 0 => K
  | i + 1 => pushoutComplex p (inclFrom c R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))

def descInc : ∀ i, Hom (R.desc p i) (R.desc p (i + 1))
  | 0 => pushoutInl p (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1)
  | i + 1 => pushoutFunctor p (inclFrom c R.inc (i + 1)) (inclFrom c R.inc (i + 2))
      (R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))
      (R.inclV (i + 2)) (R.inclE (i + 2)) (R.inclF (i + 2)) rfl

theorem descInc_injective_V : ∀ i, Function.Injective (R.descInc p i).onV
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injV K p _ _ _ _ _ _ _ _ rfl (R.incV (i + 1))

theorem descInc_injective_E : ∀ i, Function.Injective (R.descInc p i).onE
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injE K p _ _ _ _ _ _ _ _ rfl (R.incE (i + 1))

theorem descInc_injective_F : ∀ i, Function.Injective (R.descInc p i).onF
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injF K p _ _ _ _ _ _ _ _ rfl (R.incF (i + 1))

theorem desc_connected (hp : IsCovering p) (d₀ : (c 0).V) : ∀ i, IsConnected (R.desc p i)
  | 0 => isConnected_of_covering p hp (R.conn 0)
  | i + 1 => isConnected_pushoutComplex p (inclFrom c R.inc (i + 1))
      (R.inclV (i + 1)) (R.inclE (i + 1))
      (isConnected_of_covering p hp (R.conn 0)) (R.conn (i + 1)) d₀

theorem descInc_zeroPi2 (hp : IsCovering p) {Q : Type v} [Group Q]
    (a : DeckAction (c 0) Q) (hr : IsRegular p a)
    (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
    (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
    (hD : IsAcyclic (c 0)) (d₀ : (c 0).V) : ∀ i < n, ZeroPi2 (R.descInc p i)
  | 0, hi => zeroPi2_pushoutInl (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1) (R.inclF 1)
      hp hD (R.conn 0) (isConnected_of_covering p hp (R.conn 0)) (R.conn 1)
      (R.pi1 1 le_rfl (by omega))
  | i + 1, hi => by
      apply zeroPi2_pushoutFunctor p _ _ _ _ _ _ _ _ _ rfl
        (R.desc_connected p hp d₀ (i + 2)) (R.zero (i + 1) hi)
      intro x z hz
      exact regularCover_cycle_mem_pi2FromSub_span p hp a hr he hf (R.conn 0) hD d₀
        (inclFrom c R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))
        (R.inclF (i + 1)) (R.conn (i + 1))
        (R.pi1 (i + 1) (by omega) (by omega)) x z hz

end FiniteChains.Comb.RelativeCellChain

namespace FiniteChains.RelativeNormalForm.AmbientChain

open Comb
variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : AmbientChain core n)

/-! Retain the actual maps and the triviality on fundamental groups in
the acyclic presentation construction. These data are needed by regular
cover descent and are lost if one retains only the existence of HasChain. -/

def cellComplex i := presComplex (c.chainRel i)

def cellInclusion i :=
  presInclHom (c.chainGenIncl i) (c.chainGenIncl_injective i)
    (c.chainRel i) (c.chainRel (i + 1)) (c.chainCellIncl i) (c.chainRel_incl i)

theorem cellInclusion_zero (hinj : Function.Injective (expMatrix core))
    i (hi : i < n + 1) : ZeroPi2 (c.cellInclusion i) := by
  apply (zeroPi2_presInclHom_iff (ρ := c.chainRel i)
    (c.chainGenIncl i) (c.chainGenIncl_injective i)
    (c.chainCellIncl i) (c.chainRel_incl i)).mpr
  exact (c.toPresChainFS hinj).zero_pi2 i hi

theorem first_cellInclusion_pi1Trivial : Pi1Trivial (c.cellInclusion 0) := by
  apply (pi1Trivial_presInclHom_iff (ρ := c.chainRel 0)
    (c.chainGenIncl 0) (c.chainGenIncl_injective 0)
    (c.chainCellIncl 0) (c.chainRel_incl 0)).mpr
  intro w
  induction w using QuotientGroup.induction_on with
  | H w =>
      let f :=
        (QuotientGroup.mk' (relSub (c.chainRel 1))).comp (FreeGroup.map Sum.inl)
      have hf : f = 1 := by
        apply FreeGroup.ext_hom
        intro a <;> exact c.core_trivial 0 a
      exact DFunLike.congr_fun hf w

end FiniteChains.RelativeNormalForm.AmbientChain

namespace FiniteChains.Comb.RelativeTreeAmbientChain

open SpanningTree RelativeNormalForm RelativeTreeExtension
variable {D : Complex2} (T : SpanningTree D) {n : ℕ} (c : AmbientChain (treeRel T) n)

/-! The actual acyclic-core ambient construction lifted back from its
spanning-tree presentation to the original combinatorial complex. -/

def stageEdges : ℕ → Type
  | 0 => D.E
  | _ + 1 => D.E ⊕ c.extraGen

def stageSource : ∀ i, stageEdges T c i → D.V
  | 0 => D.src
  | _ + 1 => source T

def stageTarget : ∀ i, stageEdges T c i → D.V
  | 0 => D.tgt
  | _ + 1 => target T

def stageBase : ∀ i, c.chainCell i → D.V
  | 0 => D.base
  | _ + 1 => Sum.elim D.base fun _ => T.root

def stageAttaching : ∀ i, c.chainCell i → List (stageEdges T c i × Bool)
  | 0 => D.att
  | i + 1 => Sum.elim (fun f => oldPath (D.att f))
      fun s => readWord T (restrictedExtra c.rel (c.stage i) s).toWord

/-- Keep the face family definitionally equal to the ambient chain's
family also at a variable index; this avoids transporting face labels. -/
def stages (i : ℕ) : Complex2 where
  V := D.V
  E := stageEdges T c i
  F := c.chainCell i
  src := stageSource T c i
  tgt := stageTarget T c i
  base := stageBase T c i
  att := stageAttaching T c i
  att_isLoop := by
    cases i with
    | zero => exact D.att_isLoop
    | succ i => exact (complex T (restrictedExtra c.rel (c.stage i))).att_isLoop

def trees : ∀ i, SpanningTree (stages T c i)
  | 0 => T
  | i + 1 => tree T (restrictedExtra c.rel (c.stage i))

def inclusions : ∀ i, Hom (stages T c i) (stages T c (i + 1))
  | 0 => oldInclusion T (restrictedExtra c.rel (c.stage 0))
  | i + 1 => inclusion T (restrictedExtra c.rel (c.stage i))
      (restrictedExtra c.rel (c.stage (i + 1))) (labelIncl (c.mono i)) fun _ => rfl

theorem inclusions_V i : Function.Injective (inclusions T c i).onV := by
  cases i <;> exact Function.injective_id

theorem inclusions_E i : Function.Injective (inclusions T c i).onE := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem inclusions_F i : Function.Injective (inclusions T c i).onF := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i =>
      exact c.chainCellIncl_injective (i + 1)

theorem trees_inclusions i e :
    (trees T c (i + 1)).isTree ((inclusions T c i).onE e) ↔
      (trees T c i).isTree e := by
  cases i <;> rfl

def generatorCoordinates : ∀ i, NonTree (trees T c i) ≃ c.chainGen i
  | 0 => Equiv.refl _
  | i + 1 => generatorEquiv T (restrictedExtra c.rel (c.stage i))

theorem relatorCoordinates i f :
    c.chainRel i f = FreeGroup.map (generatorCoordinates T c i)
      (treeRel (trees T c i) f) := by
  cases i with
  | zero => exact (FreeGroup.map.id (treeRel T f)).symm
  | succ i =>
      exact (treeRel_equation T (restrictedExtra c.rel (c.stage i)) f).symm

def presentationCoordinates i :=
  PresGeneratorRelabel.forward (generatorCoordinates T c i) _ _ (relatorCoordinates T c i)

def inversePresentationCoordinates i :=
  PresGeneratorRelabel.backward (generatorCoordinates T c i) _ _ (relatorCoordinates T c i)

def collapsedInclusion i :=
  presInclHom (nonTreeIncl (trees_inclusions T c i))
    (nonTreeIncl_injective (trees_inclusions T c i) (inclusions_E T c i))
    _ _ (inclusions T c i).onF (treeRel_onF (trees_inclusions T c i))

theorem generatorCoordinates_natural i a :
    generatorCoordinates T c (i + 1) (nonTreeIncl (trees_inclusions T c i) a) =
      c.chainGenIncl i (generatorCoordinates T c i a) := by
  cases i with
  | zero => rfl
  | succ i => rcases a with ⟨a | z, ha⟩ <;> rfl

theorem presentationCoordinates_square i :
    (presentationCoordinates T c (i + 1)).comp (collapsedInclusion T c i) =
      (c.cellInclusion i).comp (presentationCoordinates T c i) := by
  apply Hom.ext'
  · rfl
  · exact funext (generatorCoordinates_natural T c i)
  · cases i <;> rfl

theorem zeroPi2_inclusions (hinj : Function.Injective (expMatrix (treeRel T)))
    i (hi : i < n + 1) : ZeroPi2 (inclusions T c i) := by
  apply zeroPi2_of_zeroPi2_presInclHom (trees_inclusions T c i) (inclusions_E T c i)
  exact zeroPi2_of_retraction_square (collapsedInclusion T c i) (c.cellInclusion i)
    (presentationCoordinates T c i) (presentationCoordinates T c (i + 1))
    (inversePresentationCoordinates T c (i + 1))
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c i) (c.cellInclusion_zero hinj i hi)

theorem first_inclusion_pi1Trivial : Pi1Trivial (inclusions T c 0) := by
  apply pi1Trivial_of_pi1Trivial_presInclHom (trees_inclusions T c 0) (inclusions_E T c 0)
  exact pi1Trivial_of_retraction_square (collapsedInclusion T c 0) (c.cellInclusion 0)
    (presentationCoordinates T c 0) (presentationCoordinates T c 1)
    (inversePresentationCoordinates T c 1)
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c 0) c.first_cellInclusion_pi1Trivial

theorem inclFrom_pi1Trivial : ∀ i, 1 ≤ i →
    Pi1Trivial (inclFrom (stages T c) (inclusions T c) i)
  | 0, hi => by omega
  | 1, _ => fun a p hp => first_inclusion_pi1Trivial T c a p hp
  | i + 2, _ => Pi1Trivial.comp_left (inclusions T c (i + 1))
      (inclFrom_pi1Trivial (i + 1) (by omega))

theorem proper i (hi : i < n + 1) :
    (¬ Function.Surjective (inclusions T c i).onE) ∨
      (¬ Function.Surjective (inclusions T c i).onF) := by
  cases i with
  | zero =>
      left
      intro hs
      obtain ⟨e, he⟩ := hs (Sum.inr c.fresh)
      exact Sum.inl_ne_inr he
  | succ i =>
      rcases c.chain_proper (i + 1) hi with ⟨a, ha⟩ | ⟨f, hf⟩
      · exact False.elim (ha ⟨a, rfl⟩)
      · right
        intro hs
        tauto

def relativeChain (hinj : Function.Injective (expMatrix (treeRel T))) :
    RelativeCellChain (stages T c) (n + 1) where
  inc := inclusions T c
  incV := inclusions_V T c
  incE := inclusions_E T c
  incF := inclusions_F T c
  conn := by
    intro i
    cases i with
    | zero =>
        intro a b
        exact ⟨revPath (T.treePath a) ++ T.treePath b,
          (isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b)⟩
    | succ i => exact connected T (restrictedExtra c.rel (c.stage i))
  zero := zeroPi2_inclusions T c hinj
  pi1 := fun i hi _ => inclFrom_pi1Trivial T c i hi
  proper := proper T c

/-- An explicit relative chain over D itself, from the bijective
exponent boundary of its tree presentation. No cells of D are collapsed
in the resulting chain. -/
def actualRelativeChain h n :=
  relativeChain T (actualAmbientChain (treeRel T) h n) h.1

end FiniteChains.Comb.RelativeTreeAmbientChain

namespace FiniteChains.Comb

section

open SpanningTree RelativeNormalForm RelativeTreeAmbientChain
variable {D : Complex2.{0}} (T : SpanningTree D) (hD : IsAcyclic D)

/-! Unconditional relative chains over any acyclic combinatorial
two-complex with a spanning tree. -/

def acyclicRelativeStages n :=
  stages T (actualAmbientChain (treeRel T) (expMatrix_bijective_of_acyclic T hD) n)

def acyclicRelativeCellChain n :=
  actualRelativeChain T (expMatrix_bijective_of_acyclic T hD) n

end

variable {D K : Complex2} (T : SpanningTree D) (hD : IsAcyclic D) (p : Hom D K)

/-! The actual regular-cover sufficiency construction in the cellular
category: build relative chains upstairs and descend their particular
maps. -/

def regularCoverChainStages n :=
  (acyclicRelativeCellChain T hD n).desc p

def regularCoverChainInclusion n i :=
  (acyclicRelativeCellChain T hD n).descInc p i

theorem regularCoverChainInclusion_V n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onV :=
  (acyclicRelativeCellChain T hD n).descInc_injective_V p i

theorem regularCoverChainInclusion_E n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onE :=
  (acyclicRelativeCellChain T hD n).descInc_injective_E p i

theorem regularCoverChainInclusion_F n i :
    Function.Injective (regularCoverChainInclusion T hD p n i).onF :=
  (acyclicRelativeCellChain T hD n).descInc_injective_F p i

theorem regularCoverChain_connected (hp : IsCovering p) n i :
    IsConnected (regularCoverChainStages T hD p n i) :=
  (acyclicRelativeCellChain T hD n).desc_connected p hp T.root i

variable (hp : IsCovering p) {Q : Type v} [Group Q] (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e) (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)

include hp hr he hf in
theorem regularCoverChain_zeroPi2 n i (hi : i < n + 1) :
    ZeroPi2 (regularCoverChainInclusion T hD p n i) :=
  (acyclicRelativeCellChain T hD n).descInc_zeroPi2 p hp a hr he hf hD T.root i hi

/-- The actual descended inclusions form an arbitrary-length cellular
chain beginning literally at K. Strictness is regularCoverChain_proper. -/
def regularCoverTopChain n : TopChainFS K (n + 1) where
  X := regularCoverChainStages T hD p n
  inc := regularCoverChainInclusion T hD p n
  incV := regularCoverChainInclusion_V T hD p n
  incE := regularCoverChainInclusion_E T hD p n
  incF := regularCoverChainInclusion_F T hD p n
  conn := regularCoverChain_connected T hD p hp n
  base := Hom.id K
  baseV := Function.injective_id
  baseE := Function.injective_id
  baseF := Function.injective_id
  zero_pi2 := regularCoverChain_zeroPi2 T hD p hp a hr he hf n

end FiniteChains.Comb

namespace FiniteChains.Comb.RelativeCellChain

/-! The actual descended chains have stronger strictness than a generic
cellular chain: a fresh loop or a fresh face at every step. -/

variable {c : ℕ → Complex2} {n : ℕ} (R : RelativeCellChain c n) {K : Complex2}
  (p : Hom (c 0) K) in
theorem descInc_freshLoopOrFace i (h : FreshLoopOrFace (R.inc i)) :
    FreshLoopOrFace (R.descInc p i) := by
  rcases h with ⟨e, hloop, he⟩ | ⟨f, hf⟩
  · left
    cases i with
    | zero =>
        have hoff : ∀ d, (inclFrom c R.inc 1).onE d ≠ e := fun d hd => he ⟨d, hd⟩
        let w : OffE (inclFrom c R.inc 1) := ⟨e, hoff⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · change pushV p (inclFrom c R.inc 1) ((c 1).src e) =
            pushV p (inclFrom c R.inc 1) ((c 1).tgt e)
          exact congrArg (pushV p (inclFrom c R.inc 1)) hloop
        · rintro ⟨d, hd⟩
          exact Sum.inl_ne_inr hd
    | succ i =>
        have hoff : ∀ d, (inclFrom c R.inc (i + 2)).onE d ≠ e := fun d hd => he ⟨(inclFrom c R.inc (i + 1)).onE d, hd⟩
        let w : OffE (inclFrom c R.inc (i + 2)) := ⟨e, hoff⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · exact congrArg (pushV p (inclFrom c R.inc (i + 2))) hloop
        · rintro ⟨d, hd⟩
          cases d with
          | inl d => exact Sum.inl_ne_inr hd
          | inr d =>
              exact he ⟨d.val, pushE_eq_inr_imp p _ (R.inclE (i + 2))
                ((R.inc (i + 1)).onE d.val) w hd⟩
  · right
    cases i with
    | zero =>
        have hoff : ∀ d, (inclFrom c R.inc 1).onF d ≠ f := fun d hd => hf ⟨d, hd⟩
        refine ⟨Sum.inr ⟨f, hoff⟩, ?_⟩
        rintro ⟨d, hd⟩
        exact Sum.inl_ne_inr hd
    | succ i =>
        have hoff : ∀ d, (inclFrom c R.inc (i + 2)).onF d ≠ f := fun d hd => hf ⟨(inclFrom c R.inc (i + 1)).onF d, hd⟩
        let w : OffF (inclFrom c R.inc (i + 2)) := ⟨f, hoff⟩
        refine ⟨Sum.inr w, ?_⟩
        rintro ⟨d, hd⟩
        cases d with
        | inl d => exact Sum.inl_ne_inr hd
        | inr d =>
            exact hf ⟨d.val, pushF_eq_inr_imp p _ (R.inclF (i + 2))
              ((R.inc (i + 1)).onF d.val) w hd⟩

end FiniteChains.Comb.RelativeCellChain

namespace FiniteChains.Comb.RelativeTreeAmbientChain

open SpanningTree RelativeNormalForm in
variable {D : Complex2} (T : SpanningTree D) {n : ℕ} (c : AmbientChain (treeRel T) n) in
theorem inclusions_freshLoopOrFace i (hi : i < n + 1) :
    FreshLoopOrFace (inclusions T c i) := by
  cases i with
  | zero =>
      left
      refine ⟨Sum.inr c.fresh, rfl, ?_⟩
      rintro ⟨d, hd⟩
      exact Sum.inl_ne_inr hd
  | succ i =>
      rcases c.chain_proper (i + 1) hi with ⟨a, ha⟩ | ⟨f, hf⟩
      · exact False.elim (ha ⟨a, rfl⟩)
      · exact Or.inr ⟨f, hf⟩

end FiniteChains.Comb.RelativeTreeAmbientChain

namespace FiniteChains.Comb

theorem regularCoverChain_freshLoopOrFace {D K : Complex2}
    T hD (p : Hom D K)
    n i (hi : i < n + 1) :
    FreshLoopOrFace (regularCoverChainInclusion T hD p n i) :=
  (acyclicRelativeCellChain T hD n).descInc_freshLoopOrFace p i
    (RelativeTreeAmbientChain.inclusions_freshLoopOrFace T
      (RelativeNormalForm.actualAmbientChain (SpanningTree.treeRel T)
        (SpanningTree.expMatrix_bijective_of_acyclic T hD) n) i hi)

end FiniteChains.Comb

namespace FiniteChains.ClassicalCW

open Comb PresModel CategoryTheory

/-! Feed an acyclic regular covering of the original CW complex into
the actual cellular chain construction, through its constructed canonical
model. -/

abbrev CanonicalPos K := PresPos (canonicalWords K)

instance canonicalPos_nonempty K : Nonempty (CanonicalPos K) :=
  ⟨Sum.inl (Sum.inl Rose.base)⟩

instance canonicalPos_dimension K :
    (nerve (CanonicalPos K)).HasDimensionLE 2 :=
  orderNerve_hasDimensionLE (presPosDimension (canonicalWords K))
    (presPosDimension_strictMono (canonicalWords K)) 2
    (presPosDimension_le_two (canonicalWords K))

def canonicalTwoComplex K :=
  orderNerveTwoComplex (CanonicalPos K) (presPos_isConnected _ (canonicalWords_ne_nil K))

def originalCanonicalTwoComplexEquiv K :=
  originalCanonicalRealizationEquiv K

theorem canonicalTwoComplex_hasCover K
    (h : Whitehead.HasAcyclicRegularCover K) :
    Whitehead.HasAcyclicRegularCover (canonicalTwoComplex K) :=
  Whitehead.hasAcyclicRegularCover_of_homotopyEquiv (canonicalTwoComplex K) K
    (originalCanonicalTwoComplexEquiv K).symm h

end FiniteChains.ClassicalCW

namespace FiniteChains.Comb.SpanningTree

/-! A triangle forces a non-tree edge, independently of the chosen
spanning tree. -/

variable {P : Type u} [PartialOrder P] in
theorem nonempty_nonTree_of_strictTriangle (T : SpanningTree (strictOrderCx P))
    (t : StrictOrdTri P) : Nonempty (NonTree T) := by
  let e₀₁ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩
  let e₁₂ : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
  let e₀₂ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩
  by_cases h₀₁ : T.isTree e₀₁
  · by_cases h₁₂ : T.isTree e₁₂
    · by_cases h₀₂ : T.isTree e₀₂
      · have h₁ := T.height_step_of_isTree h₀₁
        have h₂ := T.height_step_of_isTree h₁₂
        have h₃ := T.height_step_of_isTree h₀₂
        change (T.ht t.val.1 + 1 = T.ht t.val.2.1 ∨
          T.ht t.val.2.1 + 1 = T.ht t.val.1) at h₁
        change (T.ht t.val.2.1 + 1 = T.ht t.val.2.2 ∨
          T.ht t.val.2.2 + 1 = T.ht t.val.2.1) at h₂
        change (T.ht t.val.1 + 1 = T.ht t.val.2.2 ∨
          T.ht t.val.2.2 + 1 = T.ht t.val.1) at h₃
        omega
      · exact ⟨⟨e₀₂, h₀₂⟩⟩
    · exact ⟨⟨e₁₂, h₁₂⟩⟩
  · exact ⟨⟨e₀₁, h₀₁⟩⟩

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.ClassicalCW

open Comb PresModel

def canonicalStrictTriangle K :=
  presCoverRelatorTriangle (canonicalWords K) id (IdentityChains.cover (canonicalWords K))
    (presCanonicalWords_positive (canonicalRelators K) (canonicalDummy K))
    ⟨(apexOf (canonicalWords K) (Sum.inr PUnit.unit), Sum.inr PUnit.unit), rfl⟩

def canonicalTreeGenerator K
    (T : SpanningTree (strictOrderCx (CanonicalPos K))) :=
  Classical.choice (T.nonempty_nonTree_of_strictTriangle (canonicalStrictTriangle K))

end FiniteChains.ClassicalCW
