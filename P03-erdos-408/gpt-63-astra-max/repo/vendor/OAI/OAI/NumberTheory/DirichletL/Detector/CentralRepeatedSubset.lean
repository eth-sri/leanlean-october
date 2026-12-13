module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralSplit
public import OAI.NumberTheory.DirichletL.Detector.RowReflectedAllocation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeCentralRepeatedChoices
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily ProbePhysical

section
variable {k : ℕ} (u : FreeRow) (T : Fin k→Finset PrimeIdeal) (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ)

def activeChoices : Finset (∀j,T j) :=
  Finset.univ.filter fun P=>∀j,repeatedRowPrime u (P j).val ∧
    W j ((P j |>.val.val.absNorm:ℝ)/Y j)≠0

lemma active_card_le_divisors :
    (activeChoices u T W Y).card≤(IdealMobiusDivisorSum.idealDivisors ⟮u.val⟯).card^k := by
  let U := ⟮u.val⟯
  let f : activeChoices u T W Y→(Fin k→IdealMobiusDivisorSum.idealDivisors U) :=
    fun P j=>⟨(P.val j).val.val,(IdealMobiusDivisorSum.mem_idealDivisors (Ideal.span_singleton_eq_bot.not.mpr u.property.1)).mpr
      (((Finset.mem_filter.mp P.property).2 j).1.1)⟩
  have hf : Function.Injective f := by
    intro P Q h
    apply Subtype.ext
    funext j
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun g=>(g j).val) h
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using (Fintype.card_le_of_injective f hf)

end

theorem active_card_subpower (N : ℕ) (eps : ℝ) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀k : ℕ,k≤N → ∀(u : FreeRow) (T : Fin k→Finset PrimeIdeal)
      (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ),
      (activeChoices u T W Y |>.card:ℝ)≤C*𝒩 (⟮u.val⟯:HeckeIdeal)^eps := by
  let δ := eps/(N+1)
  obtain ⟨D,hD,hdiv⟩ := IdealDivisorBound.ideal_divisor_small_power δ <| by dsimp [δ];positivity
  refine ⟨max 1 D^N,by positivity,?_⟩
  intro k hk u T W Y
  have hU := Ideal.span_singleton_eq_bot.not.mpr u.property.1
  have hU1 : (1:ℝ)≤(⟮u.val⟯:HeckeIdeal).absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hU
  have hd := hdiv ⟮u.val⟯ hU
  have hcard : (activeChoices u T W Y |>.card:ℝ)≤
      (IdealMobiusDivisorSum.idealDivisors ⟮u.val⟯ |>.card:ℝ)^k := by
    exact_mod_cast active_card_le_divisors u T W Y
  have hpow :=
    pow_le_pow_left₀ hD.le (le_max_right 1 D) k |>.trans <| pow_le_pow_right₀ (le_max_left 1 D) hk
  have hke : δ*k≤eps := by
    have hn : (k:ℝ)≤N := by exact_mod_cast hk
    have he : δ*(N+1)=eps := by dsimp [δ];field_simp
    nlinarith
  calc
    _ ≤ _ := hcard
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hd k
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [mul_pow]
      congr 1
      rw [←Real.rpow_natCast,←Real.rpow_mul <| by positivity]) <| mul_le_mul hpow (Real.rpow_le_rpow_of_exponent_le hU1 hke)
      (by positivity) <| by positivity

lemma sum_products_restrict {k : ℕ} (η : Character) (u : FreeRow)
    (T : Fin k→Finset PrimeIdeal) (hT : ∀j P,P∈T j→CanonicalQuadraticSieve.Supported P.val)
    (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ) (x w z : ℂ) :
    (∏j,∑P:T j,‖W j ((P.val.val.absNorm:ℝ)/Y j)*(P.val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u P.val (hT j P.val P.property) x w z‖)=
    ∑P∈activeChoices u T W Y,∏j,‖W j ((P j |>.val.val.absNorm:ℝ)/Y j)*(P j |>.val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u (P j).val (hT j (P j).val (P j).property) x w z‖ := by
  rw [Fintype.prod_sum]
  symm
  apply Finset.sum_subset <| Finset.subset_univ _
  intro P _ hp
  have hn : ¬∀j,repeatedRowPrime u (P j).val ∧ W j ((P j |>.val.val.absNorm:ℝ)/Y j)≠0 := by
    simpa only [activeChoices,Finset.mem_filter,Finset.mem_univ,true_and] using hp
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  apply Finset.prod_eq_zero <| Finset.mem_univ j
  by_cases hr : repeatedRowPrime u (P j).val
  · simp [hj hr]
  · simp [centralRepeatedTerm,hr]

end OAI.SevenEighths.ProbeCentralRepeatedChoices

namespace OAI.SevenEighths.ProbeCentralRepeatedProduct
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily ProbePhysical CanonicalQuadraticSieve
open CompletedGauss ProbeRowReflectedAllocation HeckeDeletionBounds HeckeReciprocalGrowth

section
variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (u : FreeRow) (a e eps T : ℝ)

def rowCost : ℝ :=
  ((ProbeRowRadicalConductor.fixedConductorConstant S:ℝ)*(⟮u.val⟯:HeckeIdeal).absNorm)^(a-1/2+6*e)*
    𝒩 (radical (rowCharacter S hS u).modulus)^(6*e+2*eps)*
    (3+T)^2*presentationComplexity (rowCharacter S hS u) T^eps

lemma rowCost_nonneg : 0≤rowCost S hS u a e eps T := by
  unfold rowCost presentationComplexity HeckeLogarithmic.complexity
  positivity

end

lemma repeated_weight_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hη : IsCoprime P.val η.modulus)
    (a e B Y : ℝ) (W : ℝ→ℂ) (x w z : ℂ)
    (hB : 0≤B) (hW : ∀t,‖W t‖≤B)
    (hQ : (480:ℝ)≤P.val.absNorm) (hsmall : 198*(P.val.absNorm:ℝ)^(-10*e)≤1/2)
    (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e) (he1 : e≤1/1000)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50)
    (hr : repeatedRowPrime u P) :
    ‖W ((P.val.absNorm:ℝ)/Y)*(P.val.absNorm:ℂ)^(z-1)*centralRepeatedTerm η u P hs x w z‖≤
      812*B*(P.val.absNorm:ℝ)^z.re*(P.val.absNorm:ℝ)^(-w.re) := by
  have hp : (0:ℝ)<P.val.absNorm := by linarith
  have hb := central_actual_local_bounds η u P hs hη a e x w z hQ hsmall ha ha1 he he1 hx hw hz |>.2.2
  rw [ite_eq_left hr] at hb
  rw [norm_mul,norm_mul,show ‖(P.val.absNorm:ℂ)^(z-1)‖=(P.val.absNorm:ℝ)^(z.re-1) by
    rw [show (P.val.absNorm:ℂ)=((P.val.absNorm:ℝ):ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp]
  calc
    _ ≤ B*(P.val.absNorm:ℝ)^(z.re-1)*(812*(P.val.absNorm:ℝ)^(1-w.re)) := by
      gcongr
      exact hW _
    _ = _ := by
      calc
        _ = 812*B*((P.val.absNorm:ℝ)^(z.re-1)*(P.val.absNorm:ℝ)^(1-w.re)) := by ring
        _ = 812*B*(P.val.absNorm:ℝ)^(z.re-w.re) := by rw [←Real.rpow_add hp];simp
      rw [show z.re-w.re=z.re+(-w.re) by ring,Real.rpow_add hp];ring

theorem selected_repeated_product (e eps : ℝ) (he : 0<e) (he1 : e<1/1000)
    (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals) (hS : ∀P∈S,Prime P)
      (hmax : ∀P∈S,P.IsMaximal),fixedBadPrimes⊆S →
    ∀(u : FreeRow),u.val≠1 → ∀{ι : Type*} [Fintype ι] (η : Character) (twists : ι→Character)
      (T a : ℝ) (i : ℕ),2<T → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS η u twists) (3*(i+1:ℕ)*T)<a+2*e →
    ∀(k : ℕ) (P : Fin k→PrimeIdeal) (hs : ∀j,Supported (P j).val),
      Function.Injective P → (∀j,IsCoprime (P j).val η.modulus) →
      (∀j,(480:ℝ)≤(P j).val.absNorm) →
      (∀j,198*(P j |>.val.absNorm:ℝ)^(-10*e)≤1/2) →
      (∀j,repeatedRowPrime u <| P j) →
    ∀(B : ℝ) (W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ),0≤B → (∀j t,‖W j t‖≤B) →
    ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |w.im|≤(3*i+2:ℕ)*T →
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS u) w‖*
        ∏j,‖W j ((P j |>.val.absNorm:ℝ)/Y j)*(P j |>.val.absNorm:ℂ)^(z-1)*
          centralRepeatedTerm η u (P j) (hs j) x w z‖ ≤
        C*(812*B)^k*rowCost S hS u a e eps ((3*i+2:ℕ)*T)*
          ∏j,(P j |>.val.absNorm:ℝ)^(z.re-1/2) := by
  obtain ⟨C,hC,hbound⟩ := source_calibrated_reflected_allocation e eps he he1 heps
  refine ⟨C,hC,?_⟩
  intro S hS hmax hbad u hu ι _ η twists T a i hT ha ha1 hbin k P hs hdis hη hQ hsmall hr B W Y hB hW x w z hx hw hz hwi
  obtain ⟨ψ,hle,hprim,hmask,hactive,hb⟩ := hbound S hS hmax hbad u hu
  have hdiv (j : Fin k) := actual_multiplicity_divisor u (primaryGenerator (P j).val) <| supported_primeGenerator_prime (P j) <| hs j
  have hspan (j : Fin k) := span_primaryGenerator_of_supported (P j).val <| hs j
  have hb' := hb η twists T a i hT ha ha1 hbin k (fun j=>P j |>.val) (fun j=>P j |>.property) (fun j l h=>hdis <| Subtype.ext h)
    (fun j=>multiplicity (primaryGenerator (P j).val) u.val) (fun j=>hr j |>.2)
    (fun j=>by have hd := hdiv j |>.1;rw [hspan j] at hd;exact hd) w hw hwi
  let q : Fin k→ℝ := fun j=>P j |>.val.absNorm
  have hq (j : Fin k) : 0<q j := by dsimp [q];have := hQ j;linarith
  have hp : (∏j,‖W j (q j/Y j)*(P j |>.val.absNorm:ℂ)^(z-1)*centralRepeatedTerm η u (P j) (hs j) x w z‖)≤
      (812*B)^k*(∏j,q j^z.re)*(∏j,q j^(-w.re)) := by
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow] using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun j (_:j∈Finset.univ)=>norm_nonneg _)
      fun j (_:j∈Finset.univ)=>repeated_weight_bound η u (P j) (hs j) (hη j)
        a e B (Y j) (W j) x w z hB (hW j) (hQ j) (hsmall j) ha ha1 he he1.le hx hw hz <| hr j)
  have hbc :
      ‖star (calibrationForSet S hmax |>.residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS u) w‖*
        ∏j,q j^(-w.re) ≤ C*rowCost S hS u a e eps ((3*i+2:ℕ)*T)*∏j,q j^(-(1/2:ℝ)) := by
    convert hb' using 1 ; dsimp only [rowCost,q] ; ring
  calc
    _ ≤ (812*B)^k*(∏j,q j^z.re)*(‖star (calibrationForSet S hmax |>.residueMonoid u.val)*
        HeckeOrigin.continued (rowCharacter S hS u) w‖*∏j,q j^(-w.re)) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hp <| norm_nonneg _) <| by ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hbc <| by positivity) <| by rw [show (812*B)^k*(∏j,q j^z.re)*(C*rowCost S hS u a e eps ((3*i+2:ℕ)*T)*∏j,q j^(-(1/2:ℝ)))=
      C*(812*B)^k*rowCost S hS u a e eps ((3*i+2:ℕ)*T)*((∏j,q j^z.re)*(∏j,q j^(-(1/2:ℝ)))) by ring,show (∏j,q j^z.re)*(∏j,q j^(-(1/2:ℝ)))=∏j,q j^(z.re-1/2) by
        rw [←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [←Real.rpow_add <| hq j]
        congr 1]

end OAI.SevenEighths.ProbeCentralRepeatedProduct

namespace OAI.SevenEighths.ProbeCentralRepeatedSum
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily ProbePhysical CanonicalQuadraticSieve
open ProbeCentralRepeatedProduct ProbeCentralRepeatedChoices ProbeSelectedPrimeSums

theorem actual_repeated_sum (N : ℕ) (e eps c d B : ℝ)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps)
    (hc : 0<c) (hd : 0<d) (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals) (hS : ∀P∈S,Prime P)
      (hmax : ∀P∈S,P.IsMaximal),fixedBadPrimes⊆S →
    ∀(u : FreeRow),u.val≠1 → ∀{ι : Type*} [Fintype ι] (η : Character) (twists : ι→Character)
      (T0 a : ℝ) (i : ℕ),2<T0 → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS η u twists) (3*(i+1:ℕ)*T0)<a+2*e →
    ∀(k : ℕ),k≤N → ∀(T : Fin k→Finset PrimeIdeal)
      (hs : ∀j P,P∈T j→Supported P.val),
      (∀P:(∀j,T j),Function.Injective fun j=>(P j).val) →
      (∀j P,P∈T j→IsCoprime P.val η.modulus) →
      (∀j P,P∈T j→(480:ℝ)≤P.val.absNorm) →
      (∀j P,P∈T j→198*(P.val.absNorm:ℝ)^(-10*e)≤1/2) →
    ∀(W : Fin k→ℝ→ℂ) (Y : Fin k→ℝ),
      (∀j,1≤Y j) → (∀j,Function.support (W j)⊆Set.Icc c d) → (∀j t,‖W j t‖≤B) →
    ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |w.im|≤(3*i+2:ℕ)*T0 →
      ‖star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS u) w‖*
        (∏j,∑P:T j,‖W j ((P.val.val.absNorm:ℝ)/Y j)*(P.val.val.absNorm:ℂ)^(z-1)*
          centralRepeatedTerm η u P.val (hs j P.val P.property) x w z‖) ≤
        C*rowCost S hS u a e eps ((3*i+2:ℕ)*T0)*
          𝒩 (⟮u.val⟯:HeckeIdeal)^eps*∏j,(Y j)^(-(4/25:ℝ)) := by
  obtain ⟨C,hC,hprod⟩ := selected_repeated_product e eps he he1 heps
  obtain ⟨D,hD,hcount⟩ := active_card_subpower N eps heps
  let A := annularPower c d <| -(4/25:ℝ)
  let E := (max 1 <| 812*B*A)^N
  have hA : 0≤A := annularPower_nonneg c d _ hc
  refine ⟨D*C*E,by positivity,?_⟩
  intro S hS hmax hbad u hu ι _ η twists T0 a i hT0 ha ha1 hbin k hk T hs hdis hη hQ hsmall W Y hY hWS hW x w z hx hw hz hwi
  let R := rowCost S hS u a e eps <| (3*i+2:ℕ)*T0
  let L := ‖star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS u) w‖
  have hR : 0≤R := rowCost_nonneg _ _ _ _ _ _ _
  have hY0 (j : Fin k) := zero_lt_one.trans_le <| hY j
  have hYY : 0≤∏j,(Y j)^(-(4/25:ℝ)) := Finset.prod_nonneg fun j _=>Real.rpow_nonneg (hY0 j).le _
  have hterm (P : ∀j,T j) (hP : P∈activeChoices u T W Y) :
      L*(∏j,‖W j (((P j).val.val.absNorm:ℝ)/Y j)*((P j).val.val.absNorm:ℂ)^(z-1)*
        centralRepeatedTerm η u (P j).val (hs j (P j).val (P j).property) x w z‖)≤
      C*E*R*∏j,(Y j)^(-(4/25:ℝ)) := by
    have hp := (Finset.mem_filter.mp hP).2
    have hb := hprod S hS hmax hbad u hu η twists T0 a i hT0 ha ha1 hbin k
      (fun j=>(P j).val) (fun j=>hs j (P j).val (P j).property) (hdis P)
      (fun j=>hη j (P j).val (P j).property) (fun j=>hQ j (P j).val (P j).property)
      (fun j=>hsmall j (P j).val (P j).property) (fun j=>(hp j).1)
      B W Y hB hW x w z hx hw hz hwi
    have hpow : (∏j,((P j).val.val.absNorm:ℝ)^(z.re-1/2))≤A^k*∏j,(Y j)^(-(4/25:ℝ)) := by
      have hh := Finset.prod_le_prod₀ (s:=Finset.univ) (fun j _=>Real.rpow_nonneg (show (0:ℝ)≤(P j).val.val.absNorm by positivity) <| -(4/25:ℝ))
        fun j (_:j∈Finset.univ)=>annular_rpow c d (Y j) ((P j).val.val.absNorm:ℝ) (-(4/25:ℝ)) hc hd (hY0 j)
          ((le_div_iff₀ (hY0 j)).mp (hWS j (hp j).2).1)
          <| (div_le_iff₀ (hY0 j)).mp (hWS j (hp j).2).2
      norm_num only [hz,show (17/50:ℝ)-1/2=-(4/25:ℝ) by norm_num] at ⊢
      simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hh
    have hEbound : (812*B)^k*A^k≤E := by
      rw [←mul_pow]
      exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 <| 812*B*A) k).trans
        <| pow_le_pow_right₀ (le_max_left 1 _) hk
    calc
      _ ≤ _ := hb
      _ ≤ C*((812*B)^k*A^k)*R*∏j,(Y j)^(-(4/25:ℝ)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left hpow <| by positivity) <| by ring
    gcongr
  rw [sum_products_restrict η u T hs W Y x w z,Finset.mul_sum]
  have hh := Finset.sum_le_sum hterm
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (hcount k hk u T W Y) <| by positivity) <| by ring

end OAI.SevenEighths.ProbeCentralRepeatedSum

namespace OAI.SevenEighths.ProbeCentralRepeatedSubset
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily ProbePhysical CanonicalQuadraticSieve
open ProbeCentralRepeatedProduct ProbeCentralRepeatedSum

theorem actual_repeated_subset (N : ℕ) (e eps c d B : ℝ)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps)
    (hc : 0<c) (hd : 0<d) (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀(S : HeckeIdeals) (hS : ∀P∈S,Prime P)
      (hmax : ∀P∈S,P.IsMaximal),fixedBadPrimes⊆S →
    ∀(u : FreeRow),u.val≠1 → ∀{ι : Type*} [Fintype ι] (η : Character) (twists : ι→Character)
      (T0 a : ℝ) (i : ℕ),2<T0 → 51/100≤a → a≤1 →
      detectorMaximum (sourceDetectorFamily S hS η u twists) (3*(i+1:ℕ)*T0)<a+2*e →
    ∀(T : Fin N→Finset PrimeIdeal) (hs : ∀j P,P∈T j→Supported P.val),
      (∀j l,j≠l → Disjoint (T j) (T l)) →
      (∀j P,P∈T j→IsCoprime P.val η.modulus) →
      (∀j P,P∈T j→(480:ℝ)≤P.val.absNorm) →
      (∀j P,P∈T j→198*(P.val.absNorm:ℝ)^(-10*e)≤1/2) →
    ∀(W : Fin N→ℝ→ℂ) (Y : Fin N→ℝ),
      (∀j,1≤Y j) → (∀j,Function.support (W j)⊆Set.Icc c d) → (∀j t,‖W j t‖≤B) →
    ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |w.im|≤(3*i+2:ℕ)*T0 →
    ∀J : Finset <| Fin N,
      ‖star ((calibrationForSet S hmax).residueMonoid u.val)*HeckeOrigin.continued (rowCharacter S hS u) w‖*
        (∏j:J,∑P:T j.val,‖W j.val ((P.val.val.absNorm:ℝ)/Y j.val)*(P.val.val.absNorm:ℂ)^(z-1)*
          centralRepeatedTerm η u P.val (hs j.val P.val P.property) x w z‖) ≤
        C*rowCost S hS u a e eps ((3*i+2:ℕ)*T0)*
          𝒩 (⟮u.val⟯:HeckeIdeal)^eps*∏j:J,(Y j.val)^(-(4/25:ℝ)) := by
  obtain ⟨C,hC,hmain⟩ := actual_repeated_sum N e eps c d B he he1 heps hc hd hB
  refine ⟨C,hC,?_⟩
  intro S hS hmax hbad u hu ι _ η twists T0 a i hT0 ha ha1 hbin T hs hdis hη hQ hsmall W Y hY hWS hW x w z hx hw hz hwi J
  let k := Fintype.card J
  let E := Fintype.equivFin J
  let idx := fun j=>(E.symm j).val
  have hi : Function.Injective idx := fun j l h=>E.symm.injective <| Subtype.ext h
  have hk : k≤N := by
    dsimp [k]
    simpa only [Fintype.card_coe,Finset.card_univ,Fintype.card_fin] using J.card_le_univ
  have hd' (P : ∀j,T <| idx j) : Function.Injective fun j=>(P j).val := by
    intro j l heq
    change (P j).val=(P l).val at heq
    by_contra hne
    exact Finset.disjoint_left.mp (hdis _ _ fun h=>hne <| hi h) (P j).property <| by simp [*]
  have hb := hmain S hS hmax hbad u hu η twists T0 a i hT0 ha ha1 hbin k hk
    (fun j=>T <| idx j) (fun j P hP=>hs (idx j) P hP) hd'
    (fun j P hP=>hη (idx j) P hP) (fun j P hP=>hQ (idx j) P hP)
    (fun j P hP=>hsmall (idx j) P hP) (fun j=>W <| idx j) (fun j=>Y <| idx j)
    (fun j=>hY <| idx j) (fun j=>hWS <| idx j) (fun j=>hW <| idx j) x w z hx hw hz hwi
  have hleft : (∏j:Fin k,∑P:T (idx j),‖W (idx j) ((P.val.val.absNorm:ℝ)/Y (idx j))*(P.val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u P.val (hs (idx j) P.val P.property) x w z‖)=
      ∏j:J,∑P:T j.val,‖W j.val ((P.val.val.absNorm:ℝ)/Y j.val)*(P.val.val.absNorm:ℂ)^(z-1)*
      centralRepeatedTerm η u P.val (hs j.val P.val P.property) x w z‖ :=
    Fintype.prod_equiv E.symm _ _ fun _=>rfl
  have hright : (∏j:Fin k,(Y <| idx j)^(-(4/25:ℝ)))=∏j:J,(Y j.val)^(-(4/25:ℝ)) :=
    Fintype.prod_equiv E.symm _ _ fun _=>rfl
  rw [hleft,hright] at hb
  exact hb

end OAI.SevenEighths.ProbeCentralRepeatedSubset
