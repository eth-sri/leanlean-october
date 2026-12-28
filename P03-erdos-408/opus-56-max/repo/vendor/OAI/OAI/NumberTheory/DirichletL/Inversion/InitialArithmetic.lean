module

public import OAI.NumberTheory.DirichletL.Descent.GeneratorTransport
public import OAI.NumberTheory.DirichletL.Descent.InitializationEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialArithmetic

open ActualEisensteinCubic SecondPassArithmetic

open MixedCrossSeparation (columnCoefficient)

open SevenEighths.InverseMoment SevenEighths.InverseInitialFibers CompletedGauss

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i≠0) [∀ i, (Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, λ₀∉Ideal.span {p i})

section
variable (Ψ : O →* ℂ) (j C d h : O) (H : Finset ι→ℂ) (S : Finset ι)

def initialColumn  :=
  columnCoefficient p hp hcop hg S * Ψ (∏ i∈S,p i) *
    rowCoprimeMask (fun i=>Ideal.span {p i}) S (j*C) *
    star (finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S d) *
    finiteSquarefreeRow (fun i=>Ideal.span {p i}) hg S h * H S

theorem initialColumn_eq_secondPre :
    initialColumn p hp hcop hg Ψ j C d h H S =
      secondPreColumn p hp hcop hg Ψ (j*C) 1 1 d h H S := by
  simp only [initialColumn,secondPreColumn,ActualEisensteinCubic.finiteSquarefreeRow_one (fun i=>Ideal.span {p i}) hg S,one_pow,mul_one]

end

theorem initial_common_extraction (hpr : ∀ i,λ₀^2∣p i-1)
    (Ψ) (j t d h) (H)
    (V N) (hVN : Disjoint V N) :
    initialColumn p hp hcop hg Ψ j (d*t) d h H (V∪N) =
      initialColumn p hp hcop hg Ψ j (d*t) d h (fun _=>1) V *
      secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (fun U=>H (V∪U)) N := by
  simp only [initialColumn_eq_secondPre]
  simpa  using secondPreColumn_union p hp hcop hg hpr Ψ j t 1 1 d h H V N hVN

theorem initial_input_row (F) (Ψ : O →* ℂ) (j : O)
    (H) (z : O) :
    inputConjugateRow p hg F Ψ j 1 1 H z =
      FirstCauchyArithmetic.supportConjugateSum (fun i=>Ideal.span {p i}) hg F
        (fun S=>Ψ (∏ i∈S,p i)*rowCoprimeMask (fun i=>Ideal.span {p i}) S j*H S) z := by
  unfold inputConjugateRow
  congr 1
  funext S
  simp only [secondInputCoefficient,ActualEisensteinCubic.finiteSquarefreeRow_one (fun i=>Ideal.span {p i}) hg S,one_pow,mul_one]

section
variable (S : Finset ι)

def sourceIdeal  := Ideal.span {∏ i∈S,p i}

include hp in
omit [DecidableEq ι] [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem sourceIdeal_ne_zero : sourceIdeal p S≠0 :=
  Ideal.span_singleton_eq_bot.not.mpr (Finset.prod_ne_zero_iff.mpr (fun i _=>hp i))

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem sourceIdeal_union (T) (hst : Disjoint S T) :
    sourceIdeal p (S∪T)=sourceIdeal p S*sourceIdeal p T := by
  simp only [sourceIdeal,Finset.prod_union hst,Ideal.span_singleton_mul_span_singleton]

end

include hp in
omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem sourceIdeal_gen (hpr : ∀ i,λ₀^2∣p i-1) (S) :
    primaryGenerator (sourceIdeal p S)=∏ i∈S,p i := by
  apply primaryGenerator_span _ (Finset.prod_ne_zero_iff.mpr (fun i _=>hp i))
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, show p i* ∏ j∈S,p j -1=(p i-1)* ∏ j∈S,p j +(∏ j∈S,p j -1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hpr i) _) ih

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem sourceIdeal_dvd (E G) (hEG : E⊆G) : sourceIdeal p E∣sourceIdeal p G := by
  refine ⟨sourceIdeal p (G\E),?_⟩
  rw [←sourceIdeal_union p E (G\E) (by exact Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hj).2 hi)),
    Finset.union_sdiff_of_subset hEG]

def sourcePrime (i : ι) : SmoothMobiusCorrection.PrimeIdeal :=
  ⟨Ideal.span {p i},Ideal.prime_of_isPrime (NeZero.ne _) inferInstance⟩

def sourceTuple {J } (G E V : Finset ι) (h : O) (assigned : Fin J→ι) : InitialTuple J :=
  ⟨sourceIdeal p G,sourceIdeal p E,sourceIdeal p V,h,fun i=>sourcePrime p (assigned i)⟩

omit [DecidableEq ι] in
theorem source_prime_dvd (S) (i) (hi : i∈S) :
    (sourcePrime p i).val∣sourceIdeal p S := by
  apply Ideal.dvd_iff_le.mpr
  apply Ideal.span_singleton_le_span_singleton.mpr
  exact Finset.dvd_prod_of_mem p hi

include hp in

theorem sourceTuple_valid (hpr : ∀ i,λ₀^2∣p i-1) {J : ℕ}
    (G E V : Finset ι) (h : O) (assigned : Fin J→ι)
    (hEG : E⊆G) (ha : ∀ i,assigned i∈G∪V) :
    InitialSourceValid (sourceTuple p G E V h assigned) := by
  refine ⟨sourceIdeal_ne_zero p hp G,sourceIdeal_ne_zero p hp V,?_,
    sourceIdeal_dvd p E G hEG,?_⟩
  · change primaryGenerator (sourceIdeal p E)≠0
    rw [sourceIdeal_gen p hp hpr E]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)
  · intro i
    rcases Finset.mem_union.mp (ha i) with hi|hi
    · exact dvd_mul_of_dvd_left (source_prime_dvd p G _ hi) _
    · exact dvd_mul_of_dvd_right (source_prime_dvd p V _ hi) _

include hp in

omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem source_quotient (G E) (hEG : E⊆G) :
    CanonicalQuadraticSieve.idealQuotient (sourceIdeal p E) (sourceIdeal p G)=
      sourceIdeal p (G\E) := by
  apply mul_left_cancel₀ (sourceIdeal_ne_zero p hp E)
  rw [CanonicalQuadraticSieve.idealQuotient_mul (sourceIdeal_dvd p E G hEG), ←sourceIdeal_union p E (G\E) (by exact Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp hj).2 hi)),
    Finset.union_sdiff_of_subset hEG]

theorem sourceIdeal_injective (hinj : Function.Injective (fun i=>Ideal.span {p i})) :
    Function.Injective (sourceIdeal p) := by
  intro S T he
  simp only [sourceIdeal,FiniteGaussPhase.span_finset_prod] at he
  exact FirstCauchyArithmetic.family_product_injective _ hinj he

@[ext] structure Source (J : ℕ) where
  common : Finset ι
  divisor : Finset ι
  overlap : Finset ι
  frequency : O
  assigned : Fin J→ι

def toTuple {J } (x : Source (ι:=ι) J)  :=
  sourceTuple p x.common x.divisor x.overlap x.frequency x.assigned

theorem toTuple_injective (hinj : Function.Injective (fun i=>Ideal.span {p i})) {J } :
    Function.Injective (toTuple p (J:=J)) := by
  intro x y he
  apply Source.ext
  · exact sourceIdeal_injective p hinj (congrArg InitialTuple.common he)
  · exact sourceIdeal_injective p hinj (congrArg InitialTuple.divisor he)
  · exact sourceIdeal_injective p hinj (congrArg InitialTuple.residual he)
  · exact congrArg InitialTuple.frequency he
  · funext i
    apply hinj
    exact congrArg Subtype.val (congrFun (congrArg InitialTuple.assigned he) i)

section
variable {J : ℕ} (u : Oˣ)

def sectorSource (x : Source (ι:=ι) J)  :=
  {x with frequency := u ^5*x.frequency}

omit [DecidableEq ι] in
theorem sectorSource_injective :
    Function.Injective (sectorSource (J:=J) (ι:=ι) u) := by
  intro x y he
  apply Source.ext
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.common) he
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.divisor) he
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.overlap) he
  · exact mul_left_cancel₀ (pow_ne_zero 5 (Units.ne_zero u)) (congrArg Source.frequency he)
  · simpa only [sectorSource] using congrArg (fun z=>z.assigned) he

end

theorem initial_poisson_child_normalized
    (hpr : ∀ i,λ₀^2∣p i-1) (G E V) (Ψ : O →* ℂ)
    (j e t h : O) (he : Ideal.span {e}=sourceIdeal p E)
    (ht : Ideal.span {t}=sourceIdeal p (G\E)) :
    ∃ u : Oˣ, e= u *primaryGenerator (sourceIdeal p E) ∧
      ∀ (H : Finset ι→ℂ) (N : Finset ι),
        secondChildColumn p hp hcop hg Ψ (j*t) (e*∏ i∈V,p i) (e*h) H N =
          secondChildColumn p hp hcop hg Ψ
            (j*primaryGenerator (sourceIdeal p (G\E)))
            (primaryGenerator (sourceIdeal p E*sourceIdeal p V))
            (primaryGenerator (sourceIdeal p E)*(u ^5*h)) H N := by
  have hgE : primaryGenerator (sourceIdeal p E)≠0 := by
    rw [sourceIdeal_gen p hp hpr E]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>hp i)
  obtain ⟨u,hu⟩ := generator_eq_unit_primary (sourceIdeal p E) e he hgE
  refine ⟨u,hu,?_⟩
  intro H N
  rw [show secondChildColumn p hp hcop hg Ψ (j*t) (e*∏ i∈V,p i) (e*h) H N = secondChildColumn p hp hcop hg Ψ (j*primaryGenerator (sourceIdeal p (G\E))) (e*∏ i∈V,p i) (e*h) H N by simp only [secondChildColumn,rowCoprimeMask_mul_eq_of_span_eq (fun i=>Ideal.span {p i}) N j (show Ideal.span {t}=Ideal.span {primaryGenerator (sourceIdeal p (G\E))} by
      rw [ht,sourceIdeal_gen p hp hpr _]
      rfl)],hu,primaryGenerator_mul,sourceIdeal_gen p hp hpr V, mul_assoc (u:O)]
  rw [secondChildColumn_label_transfer]
  congr 1
  ring
