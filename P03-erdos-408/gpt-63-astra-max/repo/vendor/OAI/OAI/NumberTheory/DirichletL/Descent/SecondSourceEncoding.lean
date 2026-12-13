module

public import OAI.NumberTheory.DirichletL.Inversion.InitialArithmetic
public import OAI.NumberTheory.DirichletL.Descent.SecondGenerator

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open CompletedGauss InverseSecondFibers
open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen sourceIdeal_ne_zero sourceIdeal_union sourceIdeal_injective sourcePrime source_prime_dvd)

@[ext] structure SecondOriginalSource (ι : Type*) (Jo Jn : ℕ) where
  q0 : EisIdeal
  quotient : EisIdeal
  J : EisIdeal
  C : EisIdeal
  s : EisIdeal
  b1 : EisIdeal
  A1 : EisIdeal
  A2 : EisIdeal
  dK : EisIdeal
  J2 : EisIdeal
  b2 : EisIdeal
  common : Finset ι
  divisor : Finset ι
  overlap : Finset ι
  frequency : Eis
  oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal
  newAssigned : Fin Jn → ι

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  [MaximalSpans p]

def originalSecondTuple {Jo Jn : ℕ} (u v : Eisˣ) (x : SecondOriginalSource ι Jo Jn) : SecondTuple Jo Jn where
  outer := ⟨x.q0,x.quotient,sourceIdeal p (x.common \ x.divisor)⟩
  core := ![x.J,x.C,sourceIdeal p x.divisor,x.s,x.b1,x.A1,x.A2,x.dK]
  commonResidual := sourceIdeal p x.overlap
  cubeResidual := x.J2
  secondCube := x.b2
  extractedCommon := sourceIdeal p x.common
  frequency := secondUnitFrequency u v x.frequency
  oldAssigned := x.oldAssigned
  newAssigned := fun i => sourcePrime p <| x.newAssigned i

structure SecondOriginalValid {Jo Jn : ℕ} (x : SecondOriginalSource ι Jo Jn) : Prop where
  j_split : x.s*x.J2 = x.J
  b_split : x.b1*x.b2 = x.q0^2*x.J2^2*x.s
  a1 : x.A1 ∣ (x.b1*x.b2).radical
  a2 : x.A2 ∣ (x.b1*x.b2).radical
  first_divisor : x.dK ∣ x.C*(x.b1*x.b2).radical
  first_generator : primaryGenerator x.dK ≠ 0
  second_subset : x.divisor ⊆ x.common
  old_support : ∀ i, (x.oldAssigned i).val ∣ x.q0*x.J*x.C*x.quotient
  new_support : ∀ i, x.newAssigned i ∈ x.common ∪ x.overlap

theorem originalSecondTuple_valid (hp : ∀ i, p i ≠ 0)
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i - 1)
    {Jo Jn : ℕ} (u v : Eisˣ) (x : SecondOriginalSource ι Jo Jn) (hx : SecondOriginalValid x) :
    Valid (originalSecondTuple p u v x)
      (secondChild <| originalSecondTuple p u v x).1
      (secondChild <| originalSecondTuple p u v x).2.1
      (secondChild <| originalSecondTuple p u v x).2.2 := by
  have hproduct : sourceIdeal p x.divisor * sourceIdeal p (x.common \ x.divisor) =
      sourceIdeal p x.common := by
    rw [←sourceIdeal_union p x.divisor (x.common \ x.divisor)
      <| Finset.disjoint_left.mpr fun i hi hj => Finset.mem_sdiff.mp hj |>.2 hi,
      Finset.union_sdiff_of_subset hx.second_subset]
  refine ⟨rfl,rfl,hx.j_split,hx.b_split,hx.a1,hx.a2,hx.first_divisor,?_,hx.first_generator,?_,rfl,?_,?_⟩
  · exact hproduct
  · change primaryGenerator (sourceIdeal p x.divisor) ≠ 0
    rw [sourceIdeal_gen p hp hpr]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  · intro i
    apply hx.old_support i |>.trans
    change x.q0*x.J*x.C*x.quotient ∣
      x.q0*(x.J*x.C*sourceIdeal p x.divisor*sourceIdeal p x.overlap)*x.quotient
    refine ⟨sourceIdeal p x.divisor*sourceIdeal p x.overlap,?_⟩
    ring
  · intro i
    change (sourcePrime p <| x.newAssigned i).val ∣
      x.J*x.C*sourceIdeal p x.divisor*sourceIdeal p x.overlap*sourceIdeal p (x.common \ x.divisor)
    have hslot : (sourcePrime p <| x.newAssigned i).val ∣
        sourceIdeal p x.common*sourceIdeal p x.overlap := by
      rcases Finset.mem_union.mp <| hx.new_support i with hi|hi
      · exact dvd_mul_of_dvd_left (source_prime_dvd p x.common _ hi) _
      · exact dvd_mul_of_dvd_right (source_prime_dvd p x.overlap _ hi) _
    apply hslot.trans
    refine ⟨x.J*x.C,?_⟩
    rw [←hproduct]
    ring

theorem originalSecondTuple_injective
    (hinj : Function.Injective <| spans p)
    {Jo Jn : ℕ} (u v : Eisˣ) :
    Function.Injective <| originalSecondTuple (Jo:=Jo) (Jn:=Jn) p u v := by
  intro x y hxy
  have hi := sourceIdeal_injective p hinj
  have hcore (i : Fin 8) := congrArg (fun z => z.core i) hxy
  apply SecondOriginalSource.ext
  · exact congrArg (fun z => z.outer.q0) hxy
  · exact congrArg (fun z => z.outer.quotient) hxy
  · exact hcore 0
  · exact hcore 1
  · exact hcore 3
  · exact hcore 4
  · exact hcore 5
  · exact hcore 6
  · exact hcore 7
  · exact congrArg SecondTuple.cubeResidual hxy
  · exact congrArg SecondTuple.secondCube hxy
  · exact hi <| congrArg SecondTuple.extractedCommon hxy
  · exact hi <| hcore 2
  · exact hi <| congrArg SecondTuple.commonResidual hxy
  · exact secondUnitFrequency_injective u v <| congrArg SecondTuple.frequency hxy
  · exact congrArg SecondTuple.oldAssigned hxy
  · funext i
    apply hinj
    exact congrArg (fun z => z.newAssigned i |>.val) hxy

end

section
open scoped Classical
open FirstPassCubeLabels SecondPassArithmetic CompletedGauss
open InverseInitialArithmetic (sourceIdeal sourceIdeal_gen sourceIdeal_ne_zero sourceIdeal_union sourceIdeal_injective sourcePrime source_prime_dvd)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  [MaximalSpans p]

lemma sourceIdeal_isRadical
    (hcop : CoprimeSpans p) (S : Finset ι) :
    sourceIdeal p S |>.IsRadical := by
  change ⟮∏ i ∈ S,p i⟯.IsRadical
  rw [FiniteGaussPhase.span_finset_prod]
  induction S using Finset.induction_on with
  | empty => exact fun _ _ => by simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Ideal.mul_eq_inf_of_isCoprime]
    · exact (inferInstance : ⟮p a⟯.IsPrime).isRadical.inf ih
    · apply IsCoprime.prod_right
      intro b hb
      exact hcop fun he => ha <| he.symm ▸ hb

omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma cubeRadical_span_dvd_product (B : Finset ι) (v : ι → ℕ)
    (hv : ∀ i ∈ B, 0 < v i) :
    sourceIdeal p B ∣ ⟮primeProduct p B v⟯ := by
  apply span_dvd_of_element_dvd
  change (∏ i ∈ B,p i) ∣ primeProduct p B v
  unfold primeProduct
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact dvd_pow_self _ <| Nat.ne_of_gt <| hv i hi

theorem cubeSupport_dvd_radical
    (hcop : CoprimeSpans p)
    (B : Finset ι) (v₁ v₂ : ι → ℕ) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i) :
    sourceIdeal p B ∣
      (⟮primeProduct p B v₁⟯*⟮primeProduct p B v₂⟯).radical := by
  apply Ideal.dvd_iff_le.mpr
  apply sourceIdeal_isRadical p hcop B |>.radical_le_iff.mpr
  apply Ideal.dvd_iff_le.mp
  rw [Ideal.span_singleton_mul_span_singleton,←primeProduct_add]
  exact cubeRadical_span_dvd_product p B _ hv

omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma aLabel_dvd_cubeSupport (B : Finset ι) (ε : ι → Bool) :
    ⟮aLabel p B ε⟯ ∣ sourceIdeal p B := by
  apply span_dvd_of_element_dvd
  unfold aLabel primeProduct
  change (∏ i ∈ B,p i^bit (ε i)) ∣ ∏ i ∈ B,p i
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  cases hh : ε i <;> simp [bit]

theorem firstMask_dvd_cube_radical
    (hcop : CoprimeSpans p)
    (B C D : Finset ι) (hCB : Disjoint C B) (hD : D ⊆ C∪B)
    (v₁ v₂ : ι → ℕ) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i) :
    sourceIdeal p D ∣ sourceIdeal p C *
      (⟮primeProduct p B v₁⟯*⟮primeProduct p B v₂⟯).radical := by
  have hd := InverseInitialArithmetic.sourceIdeal_dvd p D (C∪B) hD
  rw [sourceIdeal_union p C B hCB] at hd
  exact hd.trans <| mul_dvd_mul_left _ <| cubeSupport_dvd_radical p hcop B v₁ v₂ hv

section
variable (hp : ∀ i, p i ≠ 0) (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i - 1)
  (hcop : CoprimeSpans p) {Jo Jn : ℕ}
  (B C D G E V : Finset ι) (hCB : Disjoint C B) (hD : D ⊆ C∪B) (hE : E ⊆ G) (v₁ v₂ : ι → ℕ)
  (ε₁ ε₂ : ι → Bool) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i) (t : EisIdeal) (k : Eis)
  (oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal) (newAssigned : Fin Jn → ι)

def cubeSecondSource :
    SecondOriginalSource ι Jo Jn where
  q0 := ⟮b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯
  quotient := t
  J := ⟮jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯
  C := sourceIdeal p C
  s := ⟮squarefreeLabel p B (fun i => v₁ i+v₂ i)⟯
  b1 := ⟮primeProduct p B v₁⟯
  A1 := ⟮aLabel p B ε₁⟯
  A2 := ⟮aLabel p B ε₂⟯
  dK := sourceIdeal p D
  J2 := ⟮j2Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯
  b2 := ⟮primeProduct p B v₂⟯
  common := G
  divisor := E
  overlap := V
  frequency := k
  oldAssigned := oldAssigned
  newAssigned := newAssigned

include hp hpr hcop hCB hD hE hv in
theorem cubeSecondSource_valid (hold : ∀ i, (oldAssigned i).val ∣
      ⟮b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯ *
      ⟮jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯ * sourceIdeal p C * t)
    (hnew : ∀ i, newAssigned i ∈ G∪V) :
    SecondOriginalValid <| cubeSecondSource p B C D G E V v₁ v₂ ε₁ ε₂ t k oldAssigned newAssigned := by
  constructor
  · change ⟮squarefreeLabel p B (fun i => v₁ i+v₂ i)⟯ *
        ⟮j2Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂⟯ = _
    rw [Ideal.span_singleton_mul_span_singleton,←jLabel_eq_squarefree_mul_j2]
    rfl
  · have hb := congrArg (fun a => (⟮a⟯ : EisIdeal))
      <| cube_pair_product_decomposition p B v₁ v₂ ε₁ ε₂ hv
    simpa only [cubeSecondSource,pow_two,←Ideal.span_singleton_mul_span_singleton] using hb
  · exact aLabel_dvd_cubeSupport p B ε₁ |>.trans <| cubeSupport_dvd_radical p hcop B v₁ v₂ hv
  · exact aLabel_dvd_cubeSupport p B ε₂ |>.trans <| cubeSupport_dvd_radical p hcop B v₁ v₂ hv
  · apply firstMask_dvd_cube_radical <;> assumption
  · change primaryGenerator (sourceIdeal p D) ≠ 0
    rw [sourceIdeal_gen p hp hpr]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  · exact hE
  · exact hold
  · exact hnew

end

omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem oldSlot_dvd_reconstructed_support
    (B C : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool)
    (hv : ∀ i ∈ B, 0 < v i) (P t : EisIdeal)
    (hP : P ∣ sourceIdeal p B*sourceIdeal p C*t) :
    P ∣ ⟮b0Label p B v ε₁ ε₂⟯*
      ⟮jLabel p B v ε₁ ε₂⟯*sourceIdeal p C*t := by
  have hb := span_dvd_of_element_dvd <| cubeRadical_dvd_jLabel_b0 p B v ε₁ ε₂ hv
  rw [←Ideal.span_singleton_mul_span_singleton,mul_comm ⟮jLabel p B v ε₁ ε₂⟯] at hb
  exact hP.trans <| mul_dvd_mul_right (mul_dvd_mul_right hb _) _

theorem cubeSecondSource_valid_original_slots (hp : ∀ i, p i ≠ 0)
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i - 1)
    (hcop : CoprimeSpans p)
    {Jo Jn : ℕ} (B C D G E V : Finset ι) (hCB : Disjoint C B)
    (hD : D ⊆ C∪B) (hE : E ⊆ G)
    (v₁ v₂ : ι → ℕ) (ε₁ ε₂ : ι → Bool) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i)
    (t : EisIdeal) (k : Eis)
    (oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal) (newAssigned : Fin Jn → ι)
    (hold : ∀ i, (oldAssigned i).val ∣ sourceIdeal p B*sourceIdeal p C*t)
    (hnew : ∀ i, newAssigned i ∈ G∪V) :
    SecondOriginalValid <| cubeSecondSource p B C D G E V v₁ v₂ ε₁ ε₂ t k oldAssigned newAssigned :=
  cubeSecondSource_valid p hp hpr hcop B C D G E V hCB hD hE v₁ v₂ ε₁ ε₂ hv t k
    oldAssigned newAssigned
    (fun i => oldSlot_dvd_reconstructed_support p B C _ ε₁ ε₂ hv _ t <| hold i) hnew

end
open scoped Classical
open SecondPassArithmetic InverseSecondFibers
open InverseInitialArithmetic (sourceIdeal sourceIdeal_injective)

@[ext] structure MarkedSecondSource (ι : Type*) (Jo Jn : ℕ) where
  cube : CubeCoordinates ι
  firstCommon : Finset ι
  firstDivisor : Finset ι
  second : SecondExpansionData ι
  quotient : EisIdeal
  oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal
  newAssigned : Fin Jn → ι

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  [MaximalSpans p]

def markedSecondOriginal {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn) : SecondOriginalSource ι Jo Jn :=
  cubeSecondSource p x.cube.support x.firstCommon x.firstDivisor
    x.second.sourceCommon x.second.divisor x.second.overlap
    x.cube.leftExponent x.cube.rightExponent x.cube.leftBit x.cube.rightBit
    x.quotient x.second.frequency x.oldAssigned x.newAssigned

variable (hp : ∀ i, p i ≠ 0)
include hp

section
variable (hinj : Function.Injective <| spans p) {Jo Jn : ℕ}
include hinj

theorem markedSecondOriginal_injOn :
    Set.InjOn (markedSecondOriginal (Jo:=Jo) (Jn:=Jn) p) {x | x.cube.Admissible} := by
  intro x hx y hy hxy
  have hc : x.cube = y.cube := by
    apply cubeDivisorKey_injective_on_product p hp hinj hx hy
    · simpa only [markedSecondOriginal,cubeSecondSource,cubeProductIdeal] using
        congrArg (fun z => z.b1*z.b2) hxy
    · funext i
      fin_cases i
      · exact congrArg SecondOriginalSource.b1 hxy
      · exact congrArg SecondOriginalSource.A1 hxy
      · exact congrArg SecondOriginalSource.A2 hxy
  apply MarkedSecondSource.ext hc
  · exact sourceIdeal_injective p hinj <| congrArg SecondOriginalSource.C hxy
  · exact sourceIdeal_injective p hinj <| congrArg SecondOriginalSource.dK hxy
  · apply SecondExpansionData.ext
    · exact congrArg SecondOriginalSource.common hxy
    · exact congrArg SecondOriginalSource.divisor hxy
    · exact congrArg SecondOriginalSource.overlap hxy
    · exact congrArg SecondOriginalSource.frequency hxy
  · exact congrArg SecondOriginalSource.quotient hxy
  · exact congrArg SecondOriginalSource.oldAssigned hxy
  · exact congrArg SecondOriginalSource.newAssigned hxy

theorem markedSecondTuple_injOn (u v : Eisˣ) :
    Set.InjOn (fun x : MarkedSecondSource ι Jo Jn => originalSecondTuple p u v <| markedSecondOriginal p x)
      {x | x.cube.Admissible} := fun x hx y hy he => markedSecondOriginal_injOn p hp hinj hx hy
    <| originalSecondTuple_injective p hinj u v he

end

variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i - 1)
  (hcop : CoprimeSpans p)
include hpr hcop

theorem markedSecondOriginal_valid {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)
    (hCB : Disjoint x.firstCommon x.cube.support)
    (hD : x.firstDivisor ⊆ x.firstCommon∪x.cube.support)
    (hE : x.second.divisor ⊆ x.second.sourceCommon)
    (hold : ∀ i, (x.oldAssigned i).val ∣
      sourceIdeal p x.cube.support*sourceIdeal p x.firstCommon*x.quotient)
    (hnew : ∀ i, x.newAssigned i ∈ x.second.sourceCommon∪x.second.overlap) :
    SecondOriginalValid <| markedSecondOriginal p x :=
  cubeSecondSource_valid_original_slots p hp hpr hcop x.cube.support x.firstCommon x.firstDivisor
    x.second.sourceCommon x.second.divisor x.second.overlap hCB hD hE
    x.cube.leftExponent x.cube.rightExponent x.cube.leftBit x.cube.rightBit x.cube.support_pos
    x.quotient x.second.frequency x.oldAssigned x.newAssigned hold hnew

theorem actual_marked_second_source_fiber
    (hinj : Function.Injective <| spans p)
    {Jo Jn : ℕ} (u v : Eisˣ) (source : Finset <| MarkedSecondSource ι Jo Jn)
    (ha : ∀ x ∈ source, x.cube.Admissible)
    (hCB : ∀ x ∈ source, Disjoint x.firstCommon x.cube.support)
    (hD : ∀ x ∈ source, x.firstDivisor ⊆ x.firstCommon∪x.cube.support)
    (hE : ∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon)
    (hold : ∀ x ∈ source, ∀ i, (x.oldAssigned i).val ∣
      sourceIdeal p x.cube.support*sourceIdeal p x.firstCommon*x.quotient)
    (hnew : ∀ x ∈ source, ∀ i, x.newAssigned i ∈ x.second.sourceCommon∪x.second.overlap)
    (γ : OuterTriple) (f : EisIdeal) (k : Eis)
    (hf : f ≠ 0) (hq : γ.q0 ≠ 0) (ht : γ.quotient ≠ 0) (hr : γ.residual ≠ 0)
    (K : ℕ) (ho : Jo ≤ 2*K) (hn : Jn ≤ 2*K) :
    (source.filter fun x => secondChild (originalSecondTuple p u v <| markedSecondOriginal p x) = (γ,f,k)).card ≤
      (IdealMobiusDivisorSum.idealDivisors f).card^(9+4*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.q0).card^(5+2*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.quotient).card^(2*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.residual).card^(2*K) := by
  classical
  let encode := fun x : MarkedSecondSource ι Jo Jn => originalSecondTuple p u v <| markedSecondOriginal p x
  let S := source.filter fun x => secondChild (encode x) = (γ,f,k)
  have hvalid : ∀ x ∈ source,
      Valid (encode x) (secondChild <| encode x).1 (secondChild <| encode x).2.1 (secondChild <| encode x).2.2 := fun x hx => originalSecondTuple_valid p hp hpr u v (markedSecondOriginal p x)
      <| markedSecondOriginal_valid p hp hpr hcop x (hCB x hx) (hD x hx) (hE x hx) (hold x hx) <| hnew x hx
  have hv : ∀ y ∈ S.image encode, Valid y γ f k := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxs,he⟩ := Finset.mem_filter.mp hx
    simpa only [he] using hvalid x hxs
  have hi : Set.InjOn encode (S : Set (MarkedSecondSource ι Jo Jn)) := fun x hx y hy he => markedSecondTuple_injOn p hp hinj u v
      (ha x (Finset.mem_filter.mp hx).1) (ha y (Finset.mem_filter.mp hy).1) he
  have hb := valid_tuple_card_le_slot_cap (S.image encode) γ f k hf hq ht hr hv K ho hn
  rw [Finset.card_image_iff.mpr hi] at hb
  exact hb

end OAI.SevenEighths.InverseMoment
