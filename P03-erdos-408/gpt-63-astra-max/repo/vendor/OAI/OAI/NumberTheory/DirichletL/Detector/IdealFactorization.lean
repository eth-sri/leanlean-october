module

public import OAI.NumberTheory.DirichletL.Detector.HighSeries
public import OAI.NumberTheory.DirichletL.Detector.SixthFrequency
public import OAI.NumberTheory.DirichletL.IdealEuler
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve CubicEisenstein

def highSupport (I J K L : EisIdeal) : Prop :=
  Squarefree I ∧ Supported I ∧ Supported J ∧ Supported K ∧ Supported L

lemma highSupport_mul (I J K L I' J' K' L' : EisIdeal) (hcop : IsCoprime I I') :
    highSupport (I*I') (J*J') (K*K') (L*L') ↔
      highSupport I J K L ∧ highSupport I' J' K' L' := by
  simp only [highSupport, squarefree_mul_iff, supported_mul_iff]
  have hc := hcop.isRelPrime
  tauto

lemma span_primaryGenerator_of_supported (I : EisIdeal) (hI : Supported I) :
    ⟮primaryGenerator I⟯=I :=
  primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI) |>.1

lemma primaryGenerator_coprime (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)
    (hcop : IsCoprime I J) : IsCoprime (primaryGenerator I) <| primaryGenerator J := by
  apply Ideal.isCoprime_span_singleton_iff _ _ |>.mp
  rwa [span_primaryGenerator_of_supported I hI,span_primaryGenerator_of_supported J hJ]

section
variable (I J K L : EisIdeal)

lemma completed_block_dvd_cube : I*J^3*K ∣ (I*J*K*L)^3 := by
  refine ⟨I^2*K^2*L^3,?_⟩
  ring

lemma first_block_dvd : I ∣ I*J*K*L := by
  refine ⟨J*K*L,?_⟩
  ring

lemma last_block_dvd : L ∣ I*J*K*L := by
  simp

end

theorem bareIdealHighCoefficient_mul (η : HeckeFamily.Character)
    (I J K L I' J' K' L' : EisIdeal)
    (hcop : IsCoprime (I*J*K*L) <| I'*J'*K'*L') :
    bareIdealHighCoefficient η 1 (I*I') (J*J') (K*K') (L*L') =
      bareIdealHighCoefficient η 1 I J K L * bareIdealHighCoefficient η 1 I' J' K' L' := by
  have hII := hcop.mono (first_block_dvd I J K L) <| first_block_dvd I' J' K' L'
  by_cases h : highSupport I J K L ∧ highSupport I' J' K' L'
  · have hprod := highSupport_mul I J K L I' J' K' L' hII |>.mpr h
    rcases h with ⟨h,h'⟩
    have hsA := supported_mul_iff (I*J^3) K |>.mpr
      ⟨supported_mul_iff I (J^3) |>.mpr ⟨h.2.1,supported_pow h.2.2.1 3⟩,h.2.2.2.1⟩
    have hsB := supported_mul_iff (I'*J'^3) K' |>.mpr
      ⟨supported_mul_iff I' (J'^3) |>.mpr ⟨h'.2.1,supported_pow h'.2.2.1 3⟩,h'.2.2.2.1⟩
    have hab := primaryGenerator_coprime _ _ hsA hsB
      <| hcop.pow_left.pow_right.mono (completed_block_dvd_cube I J K L) <| completed_block_dvd_cube I' J' K' L'
    have hba := primaryGenerator_coprime _ _ h'.2.2.2.2 hsA
      <| hcop.symm.pow_right.mono (last_block_dvd I' J' K' L') <| completed_block_dvd_cube I J K L
    have hab' := primaryGenerator_coprime _ _ h.2.2.2.2 hsB
      <| hcop.pow_right.mono (last_block_dvd I J K L) <| completed_block_dvd_cube I' J' K' L'
    simp only [primaryGenerator_mul,primaryGenerator_pow] at hab hba hab'
    have he := bareSourceCoefficient_product_frequency η I I'
      ⟨h.1,supported_primaryGenerator_ne_zero I h.2.1⟩
      ⟨h'.1,supported_primaryGenerator_ne_zero I' h'.2.1⟩
      ⟨hprod.1,supported_primaryGenerator_ne_zero (I*I') hprod.2.1⟩ hII
      (primaryGenerator J) (primaryGenerator J') (primaryGenerator K) (primaryGenerator K')
      (supported_span_primaryGenerator_iff I |>.mpr h.2.1)
      (supported_span_primaryGenerator_iff I' |>.mpr h'.2.1)
      (supported_span_primaryGenerator_iff J |>.mpr h.2.2.1)
      (supported_span_primaryGenerator_iff J' |>.mpr h'.2.2.1)
      (supported_span_primaryGenerator_iff K |>.mpr h.2.2.2.1)
      (supported_span_primaryGenerator_iff K' |>.mpr h'.2.2.2.1)
      (primaryGenerator_spec I <| supported_primaryGenerator_ne_zero I h.2.1).2
      (primaryGenerator_spec I' <| supported_primaryGenerator_ne_zero I' h'.2.1).2
      (primaryGenerator_spec J <| supported_primaryGenerator_ne_zero J h.2.2.1).2
      (primaryGenerator_spec J' <| supported_primaryGenerator_ne_zero J' h'.2.2.1).2
      (primaryGenerator_spec K <| supported_primaryGenerator_ne_zero K h.2.2.2.1).2
      (primaryGenerator_spec K' <| supported_primaryGenerator_ne_zero K' h'.2.2.2.1).2
      hab (primaryGenerator L) (primaryGenerator L') hba hab'
    unfold highSupport at hprod h h'
    unfold bareIdealHighCoefficient
    rw [dite_eq_left hprod,dite_eq_left h,dite_eq_left h']
    simp only [primaryGenerator_mul,one_mul]
    convert he using 1 ; ring_nf
  · have hprod := mt (highSupport_mul I J K L I' J' K' L' hII).mp h
    unfold highSupport at hprod
    unfold bareIdealHighCoefficient
    rw [dite_eq_right hprod]
    by_cases hi : highSupport I J K L
    · have hj := fun hj=>h ⟨hi,hj⟩
      unfold highSupport at hj
      rw [dite_eq_right hj,mul_zero]
    · unfold highSupport at hi
      rw [dite_eq_right hi,zero_mul]

lemma fullIdealWeight_mul (s : ℂ) (I J : EisIdeal) :
    fullIdealWeight s (I*J)=fullIdealWeight s I*fullIdealWeight s J :=
  IdealEuler.normWeight s |>.map_mul I J

theorem bareIdealHighSummand_mul (η : HeckeFamily.Character) (x w z : ℂ)
    (I J K L I' J' K' L' : EisIdeal)
    (hcop : IsCoprime (I*J*K*L) <| I'*J'*K'*L') :
    bareIdealHighSummand η 1 x w z (I*I') (J*J') (K*K') (L*L') =
      bareIdealHighSummand η 1 x w z I J K L * bareIdealHighSummand η 1 x w z I' J' K' L' := by
  unfold bareIdealHighSummand
  rw [bareIdealHighCoefficient_mul η I J K L I' J' K' L' hcop,
    fullIdealWeight_mul,fullIdealWeight_mul,fullIdealWeight_mul,fullIdealWeight_mul]
  ring

open UniqueFactorizationMonoid

abbrev PrimeIdeal := {P : EisIdeal // Prime P}

def primeValuations (I : EisIdeal) : PrimeIdeal →₀ ℕ :=
  factorization I |>.subtypeDomain Prime

section
variable (v : PrimeIdeal →₀ ℕ)

def idealFromValuations : EisIdeal :=
  v.prod fun P n=>P.val^n

lemma idealFromValuations_ne_zero : idealFromValuations v≠0 := by
  exact Finset.prod_ne_zero_iff.mpr fun P hP=>pow_ne_zero _ P.property.ne_zero

end

@[simp] lemma primeValuations_apply (I : EisIdeal) (P : PrimeIdeal) :
    primeValuations I P=(normalizedFactors I).count P.val := rfl

@[simp] lemma primeValuations_one : primeValuations 1=0 := by
  simp only [primeValuations,factorization_one,Finsupp.subtypeDomain_zero]

lemma primeValuations_mul (I J : EisIdeal) (hI : I≠0) (hJ : J≠0) :
    primeValuations (I*J)=primeValuations I+primeValuations J := by
  simp only [primeValuations,factorization_mul hI hJ,Finsupp.subtypeDomain_add]

@[simp] lemma primeValuations_prime (P : PrimeIdeal) :
    primeValuations P.val=Finsupp.single P 1 := by
  ext Q
  simp only [primeValuations_apply,normalizedFactors_irreducible P.property.irreducible,
    normalize_eq,Multiset.count_singleton,Finsupp.single_apply]
  by_cases h : Q=P
  · subst Q
    simp
  grind

lemma primeValuations_pow (I : EisIdeal) (n : ℕ) :
    primeValuations (I^n)=n • primeValuations I := by
  ext P
  simp

@[simp] lemma idealFromValuations_zero : idealFromValuations 0=1 := rfl

lemma idealFromValuations_add (v w : PrimeIdeal →₀ ℕ) :
    idealFromValuations (v+w)=idealFromValuations v*idealFromValuations w := Finsupp.prod_add_index' (fun _=>pow_zero _) fun _ _ _=>pow_add _ _ _

@[simp] lemma idealFromValuations_single (P : PrimeIdeal) (n : ℕ) :
    idealFromValuations (Finsupp.single P n)=P.val^n := by
  simp [idealFromValuations]

@[simp] theorem primeValuations_idealFromValuations (v : PrimeIdeal →₀ ℕ) :
    primeValuations (idealFromValuations v)=v := by
  induction v using Finsupp.induction with
  | zero => simp only [idealFromValuations_zero,primeValuations_one]
  | @single_add P n v hP hn ih =>
    rw [idealFromValuations_add,primeValuations_mul _ _
      (idealFromValuations_ne_zero _) <| idealFromValuations_ne_zero _,ih]
    simp only [idealFromValuations_single,primeValuations_pow,primeValuations_prime,
      Finsupp.smul_single,smul_eq_mul,mul_one]

@[simp] theorem idealFromValuations_primeValuations (I : EisIdeal) (hI : I≠0) :
    idealFromValuations (primeValuations I)=I := by
  have hs : ∀ P∈factorization I |>.support,Prime P := fun P hP => prime_of_normalized_factor P <| Multiset.mem_toFinset.mp <| by simpa using hP
  unfold idealFromValuations primeValuations
  rw [Finsupp.prod_subtypeDomain_index hs]
  simp only [Finsupp.prod,support_factorization,factorization_eq_count]
  rw [← Finset.prod_multiset_count_of_subset _ _ <| Finset.Subset.refl _]
  exact Ideal.prod_normalizedFactors_eq_self hI

def nonzeroIdealValuationEquiv : {I : EisIdeal // I≠0} ≃ (PrimeIdeal →₀ ℕ) where
  toFun I := primeValuations I.val
  invFun v := ⟨idealFromValuations v,idealFromValuations_ne_zero v⟩
  left_inv I := Subtype.ext <| idealFromValuations_primeValuations I.val I.property
  right_inv := primeValuations_idealFromValuations

lemma primeIdeal_coprime (P Q : PrimeIdeal) (h : P≠Q) : IsCoprime P.val Q.val := by
  let := Ideal.isPrime_of_prime P.property
  let := Ideal.isPrime_of_prime Q.property
  let := Ideal.IsPrime.isMaximal inferInstance P.property.ne_zero
  let := Ideal.IsPrime.isMaximal inferInstance Q.property.ne_zero
  exact Ideal.isCoprime_of_isMaximal fun hh=>h <| Subtype.ext hh

lemma prime_coprime_idealFromValuations (P : PrimeIdeal) (v : PrimeIdeal →₀ ℕ)
    (hP : v P=0) : IsCoprime P.val <| idealFromValuations v := by
  apply IsCoprime.prod_right
  intro Q hQ
  apply IsCoprime.pow_right
  apply primeIdeal_coprime
  intro hh
  subst Q
  exact Finsupp.mem_support_iff.mp hQ hP

def finsuppPairEquiv {α β γ : Type*} [Zero β] [Zero γ] :
    ((α→₀β)×(α→₀γ)) ≃ (α→₀(β×γ)) where
  toFun v := Finsupp.zipWith Prod.mk rfl v.1 v.2
  invFun v := (v.mapRange Prod.fst rfl,v.mapRange Prod.snd rfl)
  left_inv v := by
    apply Prod.ext <;> ext a <;> rfl
  right_inv v := by
    apply Finsupp.ext
    intro a
    exact Prod.eta <| v a

abbrev HighValuation := (ℕ×ℕ)×ℕ×ℕ
abbrev NonzeroIdeal := {I : EisIdeal // I≠0}

def highValuationEquiv : ((NonzeroIdeal×NonzeroIdeal)×NonzeroIdeal×NonzeroIdeal) ≃
    (PrimeIdeal→₀HighValuation) :=
  Equiv.prodCongr
    (Equiv.prodCongr nonzeroIdealValuationEquiv nonzeroIdealValuationEquiv)
    (Equiv.prodCongr nonzeroIdealValuationEquiv nonzeroIdealValuationEquiv) |>.trans
      <| Equiv.prodCongr finsuppPairEquiv finsuppPairEquiv |>.trans finsuppPairEquiv

end OAI.SevenEighths.ProbePhysical
