module

public import OAI.NumberTheory.DirichletL.Reflection.TupleMembers

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ] [DecidableEq σ] {N a c : Eis} {mode : Bool}
variable (G : PrimeFamily φ) (rows : EisIdeals) (hrows : ∀ K∈rows,Admissible K)
    (tuples : Finset (σ→EisIdeal)) (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
    (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i) (Hrow Hslot : ℝ)

omit [DecidableEq σ] in
lemma activeTupleDyad_subset (i : Fin <| columnDyadicLength Hslot+1) : activeTupleDyad tuples Hslot i⊆tuples :=
  Finset.filter_subset _ _

lemma divisorDyadicBin_subset (i : Fin <| columnDyadicLength Hrow+1) : divisorDyadicBin rows Hrow i⊆rows :=
  Finset.filter_subset _ _

variable (C : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
    ∀ K : divisorDyadicBin rows Hrow i,∀ p : activeTupleDyad tuples Hslot j,
      IsCoprime K.val (slotTupleProduct p.val)→
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
        <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator N a c mode)

def dyadicTupleControlled (K : rows) (p : tuples) (hp : IsCoprime K.val <| slotTupleProduct p.val) :
    ControlledStratumArithmetic (G.reflected K.val (hrows K.val K.property)
      <| memberTupleFamily tuples hmax hgood p).generator N a c mode :=
  C (divisorDyadicLabel Hrow K.val) (divisorDyadicLabel Hslot <| slotTupleProduct p.val)
    ⟨K.val,Finset.mem_filter.mpr ⟨K.property,rfl⟩⟩ ⟨p.val,Finset.mem_filter.mpr ⟨p.property,rfl⟩⟩ hp

omit [DecidableEq σ] in
lemma dyadicTupleControlled_at (i : Fin <| columnDyadicLength Hrow+1) (j : Fin <| columnDyadicLength Hslot+1)
    (K : divisorDyadicBin rows Hrow i) (p : activeTupleDyad tuples Hslot j)
    (hp : IsCoprime K.val <| slotTupleProduct p.val) :
    dyadicTupleControlled G rows hrows tuples hmax hgood Hrow Hslot C
      ⟨K.val,divisorDyadicBin_subset rows Hrow i K.property⟩
      ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩ hp=C i j K p hp := by
  rcases K with ⟨K,hK⟩
  rcases p with ⟨p,hpT⟩
  have hi := Finset.mem_filter.mp hK |>.2
  have hj := Finset.mem_filter.mp hpT |>.2
  subst i
  subst j
  rfl

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

lemma dependent_sum_filter_partition {α β A : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid A]
    (T : Finset α) (label : α→β) (f : T→A) :
    (∑ p : T,f p)=∑ j : β,∑ p : T.filter (label ·=j),f ⟨p.val,Finset.mem_filter.mp p.property |>.1⟩ := by
  let g := fun p => if hp:p∈T then f ⟨p,hp⟩ else 0
  calc
    _ = _ := by
      symm
      rw [←Finset.sum_coe_sort T]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [g,dite_eq_left p.property]
    _ = _ :=
      Eq.trans (Finset.sum_fiberwise T label g).symm <| by
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      grind

theorem dependent_partition_energy {α β ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (rows : Finset α) (tuples : Finset β) (rowLabel : α→ι) (slotLabel : β→κ)
    (f : rows→tuples→ℂ) :
    (∑ k : rows,‖∑ p : tuples,f k p‖^2)≤
      (Fintype.card κ:ℝ)*∑ i : ι,∑ j : κ,
        ∑ k : rows.filter (rowLabel ·=i),
          ‖∑ p : tuples.filter (slotLabel ·=j),
            f ⟨k.val,Finset.mem_filter.mp k.property |>.1⟩
              ⟨p.val,Finset.mem_filter.mp p.property |>.1⟩‖^2 := by
  rw [dependent_sum_filter_partition rows rowLabel]
  calc
    _ ≤ ∑ i : ι,(Fintype.card κ:ℝ)*∑ j : κ,
        ∑ k : rows.filter (rowLabel ·=i),
          ‖∑ p : tuples.filter (slotLabel ·=j),
            f ⟨k.val,Finset.mem_filter.mp k.property |>.1⟩
              ⟨p.val,Finset.mem_filter.mp p.property |>.1⟩‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      let g := fun (j : κ) (k : rows.filter (rowLabel ·=i)) =>
        ∑ p : tuples.filter (slotLabel ·=j),
          f ⟨k.val,Finset.mem_filter.mp k.property |>.1⟩ ⟨p.val,Finset.mem_filter.mp p.property |>.1⟩
      have he := weighted_finite_row_energy (Finset.univ : Finset κ)
        (Finset.univ : Finset (rows.filter (rowLabel ·=i))) (fun _ => (1:ℂ)) g
      simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
      convert he using 1
      apply Finset.sum_congr rfl
      intro k hk
      congr 2
      exact dependent_sum_filter_partition tuples slotLabel _
    _ = _ := by rw [Finset.mul_sum]

variable {φ σ : Type*} [Fintype φ] [Fintype σ]
variable {N a c : Eis} {mode : Bool}
variable (G : PrimeFamily φ) (rows : EisIdeals) (hrows : ∀ K∈rows,Admissible K)
    (tuples : Finset (σ→EisIdeal)) (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
    (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i) (Hrow Hslot : ℝ)
variable (C : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
    ∀ K : divisorDyadicBin rows Hrow i,∀ p : activeTupleDyad tuples Hslot j,
      IsCoprime K.val (slotTupleProduct p.val)→
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
        <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator N a c mode)
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (jF : φ→ℕ) (W : ℝ→ℂ) (θ X : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ)

def dyadicPhysicalTerm (K : rows) (p : tuples) : ℂ :=
  if hp:IsCoprime K.val (slotTupleProduct p.val) then
    r K.val*aw p.val*mixedReflectedValue
      (dyadicTupleControlled G rows hrows tuples hmax hgood Hrow Hslot C K p hp) s
      (G.reflected K.val (hrows K.val K.property) <| memberTupleFamily tuples hmax hgood p).generator_ne_zero hc
      (G.reflected K.val (hrows K.val K.property) <| memberTupleFamily tuples hmax hgood p).generator_good
      (reflectedExponent jF) (slotIndices φ (PrimeIndex K.val) σ) (CompletedHeight.normTwistedSource W θ) X else 0

lemma dyadicPhysicalTerm_at (i : Fin <| columnDyadicLength Hrow+1)
    (j : Fin <| columnDyadicLength Hslot+1)
    (K : divisorDyadicBin rows Hrow i) (p : activeTupleDyad tuples Hslot j) :
    dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot C s hc jF W θ X r aw
      ⟨K.val,divisorDyadicBin_subset rows Hrow i K.property⟩
      ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩=
    if hp:IsCoprime K.val (slotTupleProduct p.val) then
      r K.val*aw p.val*mixedReflectedValue (C i j K p hp) s
        (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
          <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator_ne_zero hc
        (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
          <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator_good
        (reflectedExponent jF) (slotIndices φ (PrimeIndex K.val) σ) (CompletedHeight.normTwistedSource W θ) X else 0 := by
  unfold dyadicPhysicalTerm
  split_ifs with hp
  · rw [dyadicTupleControlled_at]
  · rfl

theorem dyadic_physical_energy (E : ℝ)
    (hE : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
      (∑ K : rows.filter (divisorDyadicLabel Hrow ·=i),
        ‖∑ p : tuples.filter (fun p => divisorDyadicLabel Hslot (slotTupleProduct p)=j),
          dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot C s hc jF W θ X r aw
            ⟨K.val,Finset.mem_filter.mp K.property |>.1⟩
            ⟨p.val,Finset.mem_filter.mp p.property |>.1⟩‖^2)≤E) :
    (∑ K : rows,‖∑ p : tuples,
      dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot C s hc jF W θ X r aw K p‖^2)≤
      (columnDyadicLength Hrow+1:ℝ)*(columnDyadicLength Hslot+1:ℝ)^2*E := by
  apply dependent_partition_energy rows tuples (divisorDyadicLabel Hrow)
    (fun p => divisorDyadicLabel Hslot <| slotTupleProduct p)
    (dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot C s hc jF W θ X r aw) |>.trans
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hE i j) (Nat.cast_nonneg <| Fintype.card <| Fin <| columnDyadicLength Hslot+1) |>.trans_eq
  simp <;> ring

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ]
variable {N a c : Eis} {mode : Bool}
variable (G : PrimeFamily φ) (rows : EisIdeals) (hrows : ∀ K∈rows,Admissible K)
    (tuples : Finset (σ→EisIdeal)) (hmax : ∀ p∈tuples,∀ i,p i |>.IsMaximal)
    (hgood : ∀ p∈tuples,∀ i,ConcretePrimeRowBridge.goodLambda∉p i) (Hrow Hslot : ℝ)

abbrev CellCompletion (i : Fin <| columnDyadicLength Hrow+1) (j : Fin <| columnDyadicLength Hslot+1) :=
    ∀ K : divisorDyadicBin rows Hrow i,∀ p : activeTupleDyad tuples Hslot j,
      IsCoprime K.val (slotTupleProduct p.val)→
      ControlledStratumArithmetic (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
        <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator N a c mode

variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0)
    (jF : φ→ℕ) (W : ℝ→ℂ) (X : ℝ)

def cellPhysicalTerm (i : Fin <| columnDyadicLength Hrow+1) (j : Fin <| columnDyadicLength Hslot+1)
    (D : CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j)
    (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ)
    (K : divisorDyadicBin rows Hrow i) (p : activeTupleDyad tuples Hslot j) : ℂ :=
    if hp:IsCoprime K.val (slotTupleProduct p.val) then
      r K.val*aw p.val*mixedReflectedValue (D K p hp) s
        (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
          <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator_ne_zero hc
        (G.reflected K.val (hrows K.val <| divisorDyadicBin_subset rows Hrow i K.property)
          <| memberTupleFamily tuples hmax hgood ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩).generator_good
        (reflectedExponent jF) (slotIndices φ (PrimeIndex K.val) σ) (CompletedHeight.normTwistedSource W θ) X else 0

theorem physical_dyad_selection_energy (E : ℝ→ℝ) (hE : ∀ θ,0≤E θ)
    (he : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
      (divisorDyadicBin rows Hrow i).Nonempty → (activeTupleDyad tuples Hslot j).Nonempty →
      ∃ D : CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j,
      ∀ (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ),
        (∀ K∈rows,‖r K‖≤1) → (∀ p∈tuples,‖aw p‖≤1) →
        (∑ K : divisorDyadicBin rows Hrow i,‖∑ p : activeTupleDyad tuples Hslot j,
          cellPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot s hc jF W X i j D θ r aw K p‖^2)≤E θ) :
    ∃ D : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
      CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j,
      ∀ (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ),
        (∀ K∈rows,‖r K‖≤1) → (∀ p∈tuples,‖aw p‖≤1) →
        (∑ K : rows,‖∑ p : tuples,
          dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot D s hc jF W θ X r aw K p‖^2)≤
          (columnDyadicLength Hrow+1:ℝ)*(columnDyadicLength Hslot+1:ℝ)^2*E θ := by
  have hall : ∀ i : Fin <| columnDyadicLength Hrow+1,∀ j : Fin <| columnDyadicLength Hslot+1,
      ∃ D : CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j,
      ∀ (θ : ℝ) (r : EisIdeal→ℂ) (aw : (σ→EisIdeal)→ℂ),
        (∀ K∈rows,‖r K‖≤1) → (∀ p∈tuples,‖aw p‖≤1) →
        (∑ K : divisorDyadicBin rows Hrow i,‖∑ p : activeTupleDyad tuples Hslot j,
          cellPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot s hc jF W X i j D θ r aw K p‖^2)≤E θ := by
    intro i j
    by_cases hi : (divisorDyadicBin rows Hrow i).Nonempty
    · by_cases hj : (activeTupleDyad tuples Hslot j).Nonempty
      · exact he i j hi hj
      · let D : CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j :=
          fun K p hp => hj ⟨p.val,p.property⟩ |>.elim
        refine ⟨D,?_⟩
        intro θ r aw hr haw
        simp_rw [show ∀ K : divisorDyadicBin rows Hrow i,
            (∑ p : activeTupleDyad tuples Hslot j,
              cellPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot s hc jF W X i j D θ r aw K p)=0 by
          intro K
          apply Finset.sum_eq_zero
          intro p hp
          exact hj ⟨p.val,p.property⟩ |>.elim,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero]
        exact hE θ
    · let D : CellCompletion (N:=N) (a:=a) (c:=c) (mode:=mode) G rows hrows tuples hmax hgood Hrow Hslot i j :=
        fun K p hp => hi ⟨K.val,K.property⟩ |>.elim
      refine ⟨D,?_⟩
      intro θ r aw hr haw
      have hzero : (∑ K : divisorDyadicBin rows Hrow i,‖∑ p : activeTupleDyad tuples Hslot j,
          cellPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot s hc jF W X i j D θ r aw K p‖^2)=0 := by
        apply Finset.sum_eq_zero
        intro K hK
        exact hi ⟨K.val,K.property⟩ |>.elim
      rw [hzero]
      exact hE θ
  choose D hD using hall
  refine ⟨D,?_⟩
  intro θ r aw hr haw
  apply dyadic_physical_energy G rows hrows tuples hmax hgood Hrow Hslot D s hc jF W θ X r aw <| E θ
  intro i j
  have hid : (∑ K : divisorDyadicBin rows Hrow i,‖∑ p : activeTupleDyad tuples Hslot j,
      dyadicPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot D s hc jF W θ X r aw
        ⟨K.val,divisorDyadicBin_subset rows Hrow i K.property⟩
        ⟨p.val,activeTupleDyad_subset tuples Hslot j p.property⟩‖^2)=
      ∑ K : divisorDyadicBin rows Hrow i,‖∑ p : activeTupleDyad tuples Hslot j,
        cellPhysicalTerm G rows hrows tuples hmax hgood Hrow Hslot s hc jF W X i j (D i j) θ r aw K p‖^2 := by
    apply Finset.sum_congr rfl
    intro K hK
    apply congrArg (‖·‖^2)
    apply Finset.sum_congr rfl
    intro p hp
    exact dyadicPhysicalTerm_at G rows hrows tuples hmax hgood Hrow Hslot D s hc jF W θ X r aw i j K p
  exact hid.trans_le <| hD i j θ r aw hr haw

end OAI.SevenEighths.InverseReflectedPhase
