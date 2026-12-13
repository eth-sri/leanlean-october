module

public import OAI.NumberTheory.DirichletL.Reflection.SectorData
public import OAI.NumberTheory.DirichletL.Reflection.SectorAggregation
public import OAI.NumberTheory.DirichletL.Reflection.WholeRow
public import OAI.NumberTheory.DirichletL.Reflection.TupleFamily

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve
universe u v
variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (rows Pset : EisIdeals) (S : EisIdeal→PrimeFamily σ)
  (hrows : ∀ K∈rows,Admissible K)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)

lemma sector_arithmetic_prescribed
    (D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode)
    (hcommon : ∀ (x y : SourcePair rows Pset),
      (D x.val.1 x.val.2 x.property).fixedFactor=(D y.val.1 y.val.2 y.property).fixedFactor ∧
      ∀ u m n b,actualCuspColumn (D x.val.1 x.val.2 x.property) s hc u m n b=
        actualCuspColumn (D y.val.1 y.val.2 y.property) s hc u m n b)
    (D0 : ControlledStratumArithmetic F.generator N a c mode) :
    ∃ E : SectorArithmetic (N:=N) F rows Pset S hrows s hc,E.completion=D := by
  by_cases hn : Nonempty (SourcePair rows Pset)
  · let x0 := Classical.choice hn
    exact ⟨{
      referenceIndex := φ⊕(PrimeIndex x0.val.1.val⊕σ)
      referencePrimes := F.reflected x0.val.1.val (hrows x0.val.1.val x0.val.1.property) <| S x0.val.2.val
      referenceArithmetic := D x0.val.1 x0.val.2 x0.property
      completion := D
      fixedFactor_eq := fun K P hp => hcommon ⟨(K,P),hp⟩ x0 |>.1
      cuspColumn_eq := fun K P hp => hcommon ⟨(K,P),hp⟩ x0 |>.2
    },rfl⟩
  · let F0 : PrimeFamily <| ULift.{v} φ := ⟨fun x => F.ideal x.down,fun x => F.maximal x.down,fun x => F.good x.down⟩
    let e : ULift.{v} φ ≃ φ := Equiv.ulift
    let D0' := reindexControlled D0 e
    exact ⟨{
      referenceIndex := ULift.{v} φ
      referencePrimes := F0
      referenceArithmetic := D0'
      completion := D
      fixedFactor_eq := fun K P hp => hn ⟨⟨(K,P),hp⟩⟩ |>.elim
      cuspColumn_eq := fun K P hp => hn ⟨⟨(K,P),hp⟩⟩ |>.elim
    },rfl⟩

theorem exists_global_sector_completion (hN : (9:Eis)*c∣N)
    (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hac : IsCoprime a c) (hF : Pairwise <| Function.onFun IsCoprime F.ideal)
    (hNF : ∀ f,IsCoprime ⟮N⟯ <| F.ideal f)
    (hrowcop : ∀ K∈rows,(∀ f,IsCoprime (F.ideal f) K) ∧ IsCoprime ⟮N⟯ K)
    (hprod : ∀ P∈Pset,(∏ i,(S P).ideal i)=P)
    (hScop : ∀ P∈Pset,Pairwise (Function.onFun IsCoprime (F.sum <| S P).ideal))
    (hSN : ∀ P∈Pset,∀ i,IsCoprime ⟮N⟯ <| S P |>.ideal i) :
    ∃ D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode,
    ∀ r p : Eis⧸⟮N^2⟯,
    ∃ E : SectorArithmetic (N:=N) F (fullRaySector N rows r) (fullRaySector N Pset p) S
      (fun K hK => hrows K (Finset.mem_filter.mp hK).1) s hc,
    ∀ (K : fullRaySector N rows r) (P : fullRaySector N Pset p) hp,
      E.completion K P hp=D ⟨K.val,Finset.mem_filter.mp K.property |>.1⟩
        ⟨P.val,Finset.mem_filter.mp P.property |>.1⟩ hp := by
  obtain ⟨Dpair,κ,A,_,_,hκ,hA⟩ := exists_source_pair_templates F rows Pset S hrows hprod N a c mode s hc
    hN hbase hac hF hNF hrowcop hScop hSN
  let D := fun (K : rows) (P : Pset) (hp : IsCoprime K.val P.val) => Dpair ⟨(K,P),hp⟩
  refine ⟨D,?_⟩
  intro r p
  let Ds := fun (K : fullRaySector N rows r) (P : fullRaySector N Pset p) (hp : IsCoprime K.val P.val) =>
    D ⟨K.val,Finset.mem_filter.mp K.property |>.1⟩ ⟨P.val,Finset.mem_filter.mp P.property |>.1⟩ hp
  have hh (x y : SourcePair (fullRaySector N rows r) <| fullRaySector N Pset p) :
      (Ds x.val.1 x.val.2 x.property).fixedFactor=(Ds y.val.1 y.val.2 y.property).fixedFactor ∧
      ∀ u m n b,actualCuspColumn (Ds x.val.1 x.val.2 x.property) s hc u m n b=
        actualCuspColumn (Ds y.val.1 y.val.2 y.property) s hc u m n b := by
    have hsector (x : SourcePair (fullRaySector N rows r) <| fullRaySector N Pset p) :
        separateSector N (primaryGenerator x.val.1.val) (primaryGenerator x.val.2.val)=(r,p) :=
      Prod.ext (Finset.mem_filter.mp x.val.1.property).2 (Finset.mem_filter.mp x.val.2.property).2
    let lift (z : SourcePair (fullRaySector N rows r) <| fullRaySector N Pset p) :
        SourcePair rows Pset :=
      ⟨(⟨z.val.1.val, Finset.mem_filter.mp z.val.1.property |>.1⟩,
        ⟨z.val.2.val, Finset.mem_filter.mp z.val.2.property |>.1⟩), z.property⟩
    constructor
    · exact hκ (lift x) |>.trans <| congrArg κ (hsector x |>.trans (hsector y).symm) |>.trans (hκ <| lift y).symm
    · intro u m n b
      dsimp only [Ds,D]
      exact hA (lift x) u m n b |>.trans
        ((congrArg (A · u m n b) <| hsector x |>.trans (hsector y).symm).trans
          (hA (lift y) u m n b).symm)
  obtain ⟨D0⟩ := F.exists_controlled N a c mode hc hN hbase hac hF hNF
  obtain ⟨E,hE⟩ := sector_arithmetic_prescribed F (fullRaySector N rows r) (fullRaySector N Pset p) S
    (fun K hK => hrows K (Finset.mem_filter.mp hK).1) s hc Ds hh D0
  refine ⟨E,?_⟩
  intro K P hp
  rw [hE]

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma sum_subtype_dite {α : Type*} [Fintype α] (p : α→Prop) (f : ∀ x,p x→ℂ) :
    (∑ x : {x // p x},f x.val x.property)=∑ x,if h:p x then f x h else 0 := by
  have hh := Fintype.sum_subtype_add_sum_subtype p fun x => if h:p x then f x h else 0
  have hz : (∑ x : {x // ¬p x},if h:p x.val then f x.val h else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact dite_eq_right x.property
  grind

section
variable (F : PrimeFamily φ)

section
variable (rows Pset : EisIdeals) (S : EisIdeal→PrimeFamily σ)
  (hrows : ∀ K∈rows,Admissible K) (jF : φ→ℕ)
  (D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
    ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) (W : ℝ→ℂ)
  (θ X : ℝ) (r aw : EisIdeal→ℂ)

def literalPairEntry (K P : EisIdeal) : ℂ :=
  if hK:K∈rows then if hP:P∈Pset then if hp:IsCoprime K P then
    r K*aw P*mixedReflectedValue (D ⟨K,hK⟩ ⟨P,hP⟩ hp) s
      (F.reflected K (hrows K hK) <| S P).generator_ne_zero hc
      (F.reflected K (hrows K hK) <| S P).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X
  else 0 else 0 else 0

lemma literalWholeRow_eq_pairs (K : rows) :
    literalWholeRow F K.val (hrows K.val K.property) S jF Pset (D K) s hc W θ X r aw=
      ∑ P∈Pset,literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw K.val P := by
  let f := fun (P : Pset) (hp : IsCoprime K.val P.val) => r K.val*aw P.val*
    mixedReflectedValue (D K P hp) s (F.reflected K.val (hrows K.val K.property) <| S P.val).generator_ne_zero hc
      (F.reflected K.val (hrows K.val K.property) <| S P.val).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K.val) σ) (CompletedHeight.normTwistedSource W θ) X
  change (∑ P : {P : Pset // IsCoprime K.val P.val},f P.val P.property)=_
  rw [sum_subtype_dite (fun P : Pset => IsCoprime K.val P.val) f,
    ←Finset.sum_coe_sort Pset <| literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw K.val]
  apply Finset.sum_congr rfl
  intro P hP
  simp only [literalPairEntry,dite_eq_left K.property,dite_eq_left P.property,f]

end

lemma literalPairEntry_restrict (rows Pset rows' Pset' : EisIdeals)
    (hrow : rows'⊆rows) (hP : Pset'⊆Pset) (S : EisIdeal→PrimeFamily σ)
    (hrows : ∀ K∈rows,Admissible K) (jF : φ→ℕ)
    (D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (E : SectorArithmetic (N:=N) F rows' Pset' S (fun K hK => hrows K <| hrow hK) s hc)
    (hE : ∀ (K : rows') (P : Pset') hp,E.completion K P hp=D ⟨K.val,hrow K.property⟩ ⟨P.val,hP P.property⟩ hp)
    (W : ℝ→ℂ) (θ X : ℝ) (r aw : EisIdeal→ℂ) (K P : EisIdeal) (hK : K∈rows') (hp : P∈Pset') :
    literalPairEntry F rows' Pset' S (fun K hK => hrows K <| hrow hK) jF E.completion s hc W θ X r aw K P=
      literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw K P := by
  simp only [literalPairEntry,dite_eq_left hK,dite_eq_left hp,dite_eq_left <| hrow hK,dite_eq_left <| hP hp]
  by_cases hcop : IsCoprime K P
  · simp only [dite_eq_left hcop,hE]
  · simp only [dite_eq_right hcop]

end

section
variable (F : PrimeFamily φ) (rows : EisIdeals) (tuples : Finset (σ→EisIdeal))

lemma slotProductCoefficient_norm
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
    (aw : (σ→EisIdeal)→ℂ) (haw : ∀ p∈tuples,‖aw p‖≤1)
    (P : EisIdeal) (hP : P∈tuples.image slotTupleProduct) :
    ‖slotProductCoefficient tuples aw P‖≤1 := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
  rw [slotProductCoefficient_at_product tuples hinj aw p hp]
  exact haw p hp

theorem literalWholeRow_eq_active_tuples (hne : tuples.Nonempty)
    (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
    (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i)
    (hinj : Set.InjOn slotTupleProduct (↑tuples : Set (σ→EisIdeal)))
    (hrows : ∀ K∈rows,Admissible K) (jF : φ→ℕ)
    (D : ∀ K : rows,∀ P : tuples.image slotTupleProduct,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property)
        <| tuplePrimeFamily tuples hne hmax hgood P.val).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (W : ℝ→ℂ) (θ X : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ) (K : rows) :
    literalWholeRow F K.val (hrows K.val K.property) (tuplePrimeFamily tuples hne hmax hgood)
      jF (tuples.image slotTupleProduct) (D K) s hc W θ X r (slotProductCoefficient tuples aw)=
    ∑ p : tuples,if hp:IsCoprime K.val (slotTupleProduct p.val) then
      r K.val*aw p.val*mixedReflectedValue
        (D K ⟨slotTupleProduct p.val,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩ hp) s
        (F.reflected K.val (hrows K.val K.property) <| tuplePrimeFamily tuples hne hmax hgood <| slotTupleProduct p.val).generator_ne_zero hc
        (F.reflected K.val (hrows K.val K.property) <| tuplePrimeFamily tuples hne hmax hgood <| slotTupleProduct p.val).generator_good
        (reflectedExponent jF) (slotIndices φ (PrimeIndex K.val) σ)
        (CompletedHeight.normTwistedSource W θ) X else 0 := by
  rw [literalWholeRow_eq_pairs F rows _ _ hrows jF D s hc W θ X r _ K,Finset.sum_image hinj,
    ←Finset.sum_coe_sort tuples]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [literalPairEntry,dite_eq_left K.property,
    dite_eq_left <| Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩,
    slotProductCoefficient_at_product tuples hinj aw p.val p.property]

end

lemma fullRaySector_subset (N : Eis) (rows : EisIdeals) (r : Eis⧸⟮N^2⟯) :
    fullRaySector N rows r⊆rows := Finset.filter_subset _ _

theorem literal_global_sector_energy [Fintype <| Eis⧸⟮N^2⟯]
    (F : PrimeFamily φ) (rows Pset : EisIdeals)
    (S : EisIdeal→PrimeFamily σ) (hrows : ∀ K∈rows,Admissible K) (jF : φ→ℕ)
    (D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (W : ℝ→ℂ) (θ X : ℝ) (r aw : EisIdeal→ℂ) (B : ℝ)
    (hsector : ∀ r₀ p₀ : Eis⧸⟮N^2⟯,
      ∃ E : SectorArithmetic (N:=N) F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S
        (fun K hK => hrows K <| fullRaySector_subset N rows r₀ hK) s hc,
        (∀ (K : fullRaySector N rows r₀) (P : fullRaySector N Pset p₀) hp,
          E.completion K P hp=D ⟨K.val,(fullRaySector_subset N rows r₀ K.property)⟩
            ⟨P.val,(fullRaySector_subset N Pset p₀ P.property)⟩ hp) ∧
        (∑ K : fullRaySector N rows r₀,‖literalWholeRow F K.val
          (hrows K.val <| fullRaySector_subset N rows r₀ K.property) S jF (fullRaySector N Pset p₀)
          (E.completion K) s hc W θ X r aw‖^2)≤B) :
    (∑ K : rows,‖literalWholeRow F K.val (hrows K.val K.property) S jF Pset
      (D K) s hc W θ X r aw‖^2)≤(Fintype.card <| Eis⧸⟮N^2⟯:ℝ)^3*B := by
  let f := literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw
  have hs (r₀ p₀ : Eis⧸⟮N^2⟯) :
      (∑ K∈fullRaySector N rows r₀,‖∑ P∈fullRaySector N Pset p₀,f K P‖^2)≤B := by
    obtain ⟨E,hE,hbound⟩ := hsector r₀ p₀
    have he : (∑ K : fullRaySector N rows r₀,‖literalWholeRow F K.val
          (hrows K.val <| fullRaySector_subset N rows r₀ K.property) S jF (fullRaySector N Pset p₀)
          (E.completion K) s hc W θ X r aw‖^2)=
        ∑ K∈fullRaySector N rows r₀,‖∑ P∈fullRaySector N Pset p₀,f K P‖^2 := by
      let fl := literalPairEntry F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S
        (fun K hK => hrows K <| fullRaySector_subset N rows r₀ hK) jF E.completion s hc W θ X r aw
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro K hK
          apply congrArg (‖·‖^2)
          apply literalWholeRow_eq_pairs
        _ = _ :=
          Eq.trans (Finset.sum_coe_sort _ (‖∑ P∈fullRaySector N Pset p₀,fl · P‖^2)) (by
          apply Finset.sum_congr rfl
          intro K hK
          apply congrArg (‖·‖^2)
          apply Finset.sum_congr rfl
          intro P hP
          apply literalPairEntry_restrict <;> assumption)
    rw [←he]
    exact hbound
  have hh := full_ray_sector_energy N rows Pset f B hs
  have he : (∑ K : rows,‖literalWholeRow F K.val (hrows K.val K.property) S jF Pset
      (D K) s hc W θ X r aw‖^2)=∑ K∈rows,‖∑ P∈Pset,f K P‖^2 := Eq.trans (by
        apply Finset.sum_congr rfl
        intro K hK
        exact congrArg (‖·‖^2) <| literalWholeRow_eq_pairs F rows Pset S hrows jF D s hc W θ X r aw K)
      (Finset.sum_coe_sort rows (‖∑ P∈Pset,f · P‖^2))
  rw [he]
  exact hh

end OAI.SevenEighths.InverseReflectedPhase
