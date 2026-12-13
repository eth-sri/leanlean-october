module

public import OAI.NumberTheory.DirichletL.Descent.SecondPass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialArithmetic
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open MixedCrossSeparation (columnCoefficient)
open SevenEighths.InverseMoment SevenEighths.InverseInitialFibers CompletedGauss
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, λ₀∉⟮p i⟯)

section
variable (Ψ : Eis →* ℂ) (j C d h : Eis) (H : Finset ι→ℂ) (S : Finset ι)

def initialColumn : ℂ :=
  columnCoefficient p hp hcop hg S * Ψ (∏ i∈S,p i) *
    rowCoprimeMask (spans p) S (j*C) *
    star (finiteSquarefreeRow (spans p) hg S d) *
    finiteSquarefreeRow (spans p) hg S h * H S

theorem initialColumn_eq_secondPre :
    initialColumn p hp hcop hg Ψ j C d h H S =
      secondPreColumn p hp hcop hg Ψ (j*C) 1 1 d h H S := by
  simp only [initialColumn,secondPreColumn,ActualEisensteinCubic.finiteSquarefreeRow_one (spans p) hg S,one_pow,mul_one]

end

theorem initial_common_extraction (hpr : ∀ i,λ₀^2∣p i-1)
    (Ψ : Eis →* ℂ) (j t d h : Eis) (H : Finset ι→ℂ)
    (V N : Finset ι) (hVN : Disjoint V N) :
    initialColumn p hp hcop hg Ψ j (d*t) d h H (V∪N) =
      initialColumn p hp hcop hg Ψ j (d*t) d h (fun _=>1) V *
      secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (fun U=>H <| V∪U) N := by
  simp only [initialColumn_eq_secondPre]
  simpa using secondPreColumn_union p hp hcop hg hpr Ψ j t 1 1 d h H V N hVN

theorem initial_marked_child (F V A : Finset ι) (Ψ : Eis →* ℂ) (j t d h : Eis)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (W : ℝ→ℂ) (X : ℝ) :
    (∑ N∈(F\V).powerset,
      secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (fun U=>primeMark slots lists a (A∪V∪U)*
          W (primeProductNorm p (V∪U)/X)) N) =
    ∑ J∈slots.powerset,primeMark J lists a (A∪V)*
      finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (slots\J) (lists ·\A) a W (X/primeProductNorm p V) := by
  simpa only [secondChildSum,one_mul,←Finset.union_assoc] using
    secondChildSum_marked_fixed_pool p hp hcop hg F V A Ψ j t 1 1 d h slots lists a W X

theorem initial_input_row (F : Finset ι) (Ψ : Eis →* ℂ) (j : Eis)
    (H : Finset ι→ℂ) (z : Eis) :
    inputConjugateRow p hg F Ψ j 1 1 H z =
      FirstCauchyArithmetic.supportConjugateSum (spans p) hg F
        (fun S=>Ψ (∏ i∈S,p i)*rowCoprimeMask (spans p) S j*H S) z := by
  unfold inputConjugateRow
  congr 1
  funext S
  simp only [secondInputCoefficient,ActualEisensteinCubic.finiteSquarefreeRow_one (spans p) hg S,one_pow,mul_one]

def sourceIdeal (S : Finset ι) : EisIdeal := ⟮∏ i∈S,p i⟯

include hp in
omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem sourceIdeal_ne_zero (S : Finset ι) : sourceIdeal p S≠0 :=
  Ideal.span_singleton_eq_bot.not.mpr <| Finset.prod_ne_zero_iff.mpr fun i _=>hp i

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem sourceIdeal_union (S T : Finset ι) (hst : Disjoint S T) :
    sourceIdeal p (S∪T)=sourceIdeal p S*sourceIdeal p T := by
  simp only [sourceIdeal,Finset.prod_union hst,Ideal.span_singleton_mul_span_singleton]

include hp in
omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem sourceIdeal_gen (hpr : ∀ i,λ₀^2∣p i-1) (S : Finset ι) :
    primaryGenerator (sourceIdeal p S)=∏ i∈S,p i := by
  apply primaryGenerator_span _ <| Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have he : p i*(∏ j∈S,p j)-1=(p i-1)*(∏ j∈S,p j)+((∏ j∈S,p j)-1) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left (hpr i) _) ih

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem sourceIdeal_dvd (E G : Finset ι) (hEG : E⊆G) : sourceIdeal p E∣sourceIdeal p G := by
  refine ⟨sourceIdeal p (G\E),?_⟩
  rw [←sourceIdeal_union p E (G\E) <| Finset.disjoint_left.mpr fun i hi hj=>Finset.mem_sdiff.mp hj |>.2 hi,
    Finset.union_sdiff_of_subset hEG]

def sourcePrime (i : ι) : SmoothMobiusCorrection.PrimeIdeal :=
  ⟨⟮p i⟯,Ideal.prime_of_isPrime (NeZero.ne _) inferInstance⟩

def sourceTuple {J : ℕ} (G E V : Finset ι) (h : Eis) (assigned : Fin J→ι) : InitialTuple J :=
  ⟨sourceIdeal p G,sourceIdeal p E,sourceIdeal p V,h,fun i=>sourcePrime p <| assigned i⟩

omit [DecidableEq ι] in
theorem source_prime_dvd (S : Finset ι) (i : ι) (hi : i∈S) :
    (sourcePrime p i).val∣sourceIdeal p S := by
  apply Ideal.dvd_iff_le.mpr
  apply Ideal.span_singleton_le_span_singleton.mpr
  exact Finset.dvd_prod_of_mem p hi

include hp in

theorem sourceTuple_valid (hpr : ∀ i,λ₀^2∣p i-1) {J : ℕ}
    (G E V : Finset ι) (h : Eis) (assigned : Fin J→ι)
    (hEG : E⊆G) (ha : ∀ i,assigned i∈G∪V) :
    InitialSourceValid <| sourceTuple p G E V h assigned := by
  refine ⟨sourceIdeal_ne_zero p hp G,sourceIdeal_ne_zero p hp V,?_,
    sourceIdeal_dvd p E G hEG,?_⟩
  · change primaryGenerator (sourceIdeal p E)≠0
    rw [sourceIdeal_gen p hp hpr E]
    exact Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  · intro i
    rcases Finset.mem_union.mp <| ha i with hi|hi
    · exact dvd_mul_of_dvd_left (source_prime_dvd p G (assigned i) hi) _
    · exact dvd_mul_of_dvd_right (source_prime_dvd p V (assigned i) hi) _

include hp in

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem source_quotient (G E : Finset ι) (hEG : E⊆G) :
    CanonicalQuadraticSieve.idealQuotient (sourceIdeal p E) (sourceIdeal p G)=
      sourceIdeal p (G\E) := by
  apply mul_left_cancel₀ <| sourceIdeal_ne_zero p hp E
  rw [CanonicalQuadraticSieve.idealQuotient_mul <| sourceIdeal_dvd p E G hEG,
    ←sourceIdeal_union p E (G\E) <| Finset.disjoint_left.mpr fun i hi hj=>Finset.mem_sdiff.mp hj |>.2 hi,
    Finset.union_sdiff_of_subset hEG]

theorem sourceIdeal_injective (hinj : Function.Injective <| spans p) :
    Function.Injective <| sourceIdeal p := by
  intro S T he
  simp only [sourceIdeal,FiniteGaussPhase.span_finset_prod] at he
  exact FirstCauchyArithmetic.family_product_injective _ hinj he

@[ext] structure Source (J : ℕ) where
  common : Finset ι
  divisor : Finset ι
  overlap : Finset ι
  frequency : Eis
  assigned : Fin J→ι

def toTuple {J : ℕ} (x : Source (ι:=ι) J) : InitialTuple J :=
  sourceTuple p x.common x.divisor x.overlap x.frequency x.assigned

theorem toTuple_injective (hinj : Function.Injective <| spans p) {J : ℕ} :
    Function.Injective <| toTuple p (J:=J) := by
  intro x y he
  have hC := congrArg InitialTuple.common he
  have hD := congrArg InitialTuple.divisor he
  have hV := congrArg InitialTuple.residual he
  have hf := congrArg InitialTuple.frequency he
  have ha := congrArg InitialTuple.assigned he
  apply Source.ext
  · exact sourceIdeal_injective p hinj hC
  · exact sourceIdeal_injective p hinj hD
  · exact sourceIdeal_injective p hinj hV
  · exact hf
  · funext i
    apply hinj
    exact congrArg Subtype.val <| congrFun ha i

section
variable {J : ℕ} (u : Eisˣ)

def sectorSource (x : Source (ι:=ι) J) : Source (ι:=ι) J :=
  {x with frequency := (u : Eis)^5*x.frequency}

omit [DecidableEq ι] in
theorem sectorSource_injective :
    Function.Injective <| sectorSource (J:=J) (ι:=ι) u := by
  intro x y he
  apply Source.ext
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.common) he
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.divisor) he
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.overlap) he
  · exact mul_left_cancel₀ (pow_ne_zero 5 <| Units.ne_zero u) <| congrArg Source.frequency he
  · simpa only [sectorSource] using congrArg (fun z : Source (ι:=ι) J=>z.assigned) he

end

theorem initial_poisson_child_normalized
    (hpr : ∀ i,λ₀^2∣p i-1) (G E V : Finset ι) (Ψ : Eis →* ℂ)
    (j e t h : Eis) (he : ⟮e⟯=sourceIdeal p E)
    (ht : ⟮t⟯=sourceIdeal p (G\E)) :
    ∃ u : Eisˣ, e=(u:Eis)*primaryGenerator (sourceIdeal p E) ∧
      ∀ (H : Finset ι→ℂ) (N : Finset ι),
        secondChildColumn p hp hcop hg Ψ (j*t) (e*∏ i∈V,p i) (e*h) H N =
          secondChildColumn p hp hcop hg Ψ
            (j*primaryGenerator (sourceIdeal p (G\E)))
            (primaryGenerator <| sourceIdeal p E*sourceIdeal p V)
            (primaryGenerator (sourceIdeal p E)*((u:Eis)^5*h)) H N := by
  have hgE : primaryGenerator (sourceIdeal p E)≠0 := by
    rw [sourceIdeal_gen p hp hpr E]
    exact Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  obtain ⟨u,hu⟩ := generator_eq_unit_primary (sourceIdeal p E) e he hgE
  refine ⟨u,hu,?_⟩
  intro H N
  have hts : ⟮t⟯=⟮primaryGenerator (sourceIdeal p (G\E))⟯ := by
    rw [ht,sourceIdeal_gen p hp hpr (G\E)]
    rfl
  have hchange : secondChildColumn p hp hcop hg Ψ (j*t) (e*∏ i∈V,p i) (e*h) H N =
      secondChildColumn p hp hcop hg Ψ (j*primaryGenerator (sourceIdeal p (G\E)))
        (e*∏ i∈V,p i) (e*h) H N := by
    simp only [secondChildColumn,rowCoprimeMask_mul_eq_of_span_eq (spans p) N j hts]
  rw [hchange,hu,primaryGenerator_mul,sourceIdeal_gen p hp hpr V, mul_assoc (u:Eis)]
  apply secondChildColumn_generator_unit

end OAI.SevenEighths.InverseInitialArithmetic
