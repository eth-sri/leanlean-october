module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedEnergy
public import OAI.NumberTheory.DirichletL.Hecke.DetectorCoefficientTransfer
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime
public import OAI.NumberTheory.DirichletL.Detector.RayPhaseAmplitude

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialDetectorSource
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification InverseInitialRawDictionary

section
variable (data : RowData)

def baseCharacter : Character := data.character ⟨1,one_ne_zero⟩

theorem baseCharacter_coeff (I : HeckeIdeal) :
    idealCoeff (baseCharacter data) I=fixedBase data.η data.m data.f I := by
  rw [HeckeRowClosure.idealCoeff_eq_row data.η (baseCharacter data) data.m data.f 1
    <| data.character_spec ⟨1,one_ne_zero⟩,mul_one]
  rfl

theorem base_nonzero_prime (P : HeckeIdeal) (hP : Prime P)
    (hN : (baseCharacter data |>.modulus.absNorm:ℝ)<𝒩 P) :
    fixedBase data.η data.m data.f P≠0 := by
  rw [←baseCharacter_coeff]
  exact HeckeDetectorRelativePrime.idealCoeff_ne_zero_of_coprime _ P hP.ne_zero
    <| ProbeRaySlots.prime_coprime_of_norm_gt (baseCharacter data) ⟨P,hP⟩ hN

end

def primeProfile (V : ℝ→ℂ) (D : ℝ) (ζ : ℂ) (P : HeckeIdeal) : ℂ :=
  V (𝒩 P/D)*((𝒩 P/D:ℝ):ℂ)^(ζ-1)

end OAI.SevenEighths.InverseInitialDetectorSource

namespace OAI.SevenEighths.InverseInitialMarkedDictionary
open scoped Classical
open HeckeFamily HeckeDyadic InverseInitialRawDictionary InverseInitialConjugateEnergy
open InverseInitialPoissonBridge UniqueFactorizationMonoid

variable {ι : Type*}

section
variable (T : Finset ι) (P : ι→HeckeIdeal) (A : ι→ℂ) (η : HeckeIdeal →* ℂ) (χ : Character) (u : HeckeO)
  (hrow : ∀I,idealCoeff χ I=η I*CanonicalRowCompletion.idealRowHom u I) (W : ℝ→ℂ)
  (Z r z σ freq : ℝ) (hZ : 0<Z) (S : HeckeIdeals)
  (hc : ∀I:HeckeIdeal,I≠0 → W (𝒩 I/Z^r)≠0 → I∈S)
include hrow hZ hc

theorem indexed_mark_initial :
    polynomial χ true W (Z^r) σ freq*(Z^(-z/2):ℝ)*
      (∑i∈T,A i*idealCoeff χ (P i))=
      ∑i∈T,A i*originalTotalPolynomial S (P i) η (fun _=>1)
        (twistedProfile W σ freq) Z r z u := by
  rw [inverse_eq_initial_source η χ u hrow W Z r σ freq hZ S hc]
  have hn : ((Z^(-r/2):ℝ):ℂ)*((Z^(-z/2):ℝ):ℂ)=((Z^(-(r+z)/2):ℝ):ℂ) := by
    rw [←Complex.ofReal_mul,←Real.rpow_add hZ]
    congr 2
    ring
  unfold originalTotalPolynomial
  simp only [add_zero,map_one,mul_one,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro I hI
  rw [hrow]
  simp only [heckeIdealCharacter_apply]
  grind

theorem indexed_conjugate_mark_norm (hη : ∀i∈T,A i≠0 → η (P i)≠0) :
    ‖polynomial χ true W (Z^r) σ freq*(Z^(-z/2):ℝ)*
      (∑i∈T,A i*star (CanonicalRowCompletion.idealRowHom u <| P i))‖=
      ‖∑i∈T,star (A i)/η (P i)*originalTotalPolynomial S (P i) η (fun _=>1)
        (twistedProfile W σ freq) Z r z u‖ := by
  have hm : (∑i∈T,star (A i)/η (P i)*idealCoeff χ (P i))=
      star (∑i∈T,A i*star (CanonicalRowCompletion.idealRowHom u <| P i)) := by
    simp only [star_sum,star_mul,star_star]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases ha : A i=0
    · simp [ha]
    · grind
  rw [←indexed_mark_initial T P (fun i=>star (A i)/η (P i)) η χ u hrow W Z r z σ freq hZ S hc,hm]
  simp only [norm_mul,norm_star]

end

theorem conjugate_mark_product [Fintype ι]
    (T : ι→HeckeIdeals) (A : ι→HeckeIdeal→ℂ) (u : HeckeO) :
    (∏i,∑P∈T i,A i P*star (CanonicalRowCompletion.idealRowHom u P))=
      ∑p∈Fintype.piFinset T,(∏i,A i (p i))*
        star (CanonicalRowCompletion.idealRowHom u <| ∏i,p i) := by
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib,map_prod,star_prod]

end OAI.SevenEighths.InverseInitialMarkedDictionary

namespace OAI.SevenEighths.InverseInitialPhysicalSlots
open scoped Classical
open HeckeFamily HeckeInverseAmplification InverseInitialRawDictionary InverseInitialDetectorSource
open InverseInitialMarkedDictionary
variable (M : HeckeIdeal) [NeZero M] (H : Subgroup (HeckeO ⧸ M)ˣ)

section
variable (V : ℝ→ℂ)

def livePrimes (b D : ℝ) : HeckeIdeals :=
  HeckePrimeAnnular.annulusSet b D |>.filter
    (fun P=>Prime P ∧ P∈RayQuotient.identityClass M H) |>.filter
      fun P=>V (𝒩 P/D)≠0

omit [NeZero M] in
theorem livePrime_data (a b D : ℝ) (hD : 0<D)
    (hV : ∀x,V x≠0 → x∈Set.Icc a b) (P : HeckeIdeal) (hp : P∈livePrimes M H V b D) :
    Prime P ∧ P∈RayQuotient.identityClass M H ∧ a*D≤𝒩 P ∧ 𝒩 P≤b*D := by
  obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hp,hr⟩ := Finset.mem_filter.mp hp
  exact ⟨hp,hr,le_div_iff₀ hD |>.mp (hV _ hv).1,div_le_iff₀ hD |>.mp (hV _ hv).2⟩

end

omit [NeZero M] in
theorem amplitude_eq_live (u : HeckeO) (V : ℝ→ℂ) (b Z ell : ℝ) (ζ : ℂ) (hZ : 0<Z) :
    HeckePrimeRow.canonicalPrimeAmplitude M H u V b (Z^ell) ζ=
      ((Z^(-ell/2):ℝ):ℂ)*∑P∈livePrimes M H V b <| Z^ell,
        primeProfile V (Z^ell) ζ P*star (CanonicalRowCompletion.idealRowHom u P) := by
  unfold HeckePrimeRow.canonicalPrimeAmplitude
  rw [normalization_eq Z ell hZ]
  congr 1
  rw [livePrimes]
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P hP
  split_ifs with hv
  · change star (CanonicalRowCompletion.idealRowHom u P)*V _*_ =
      V _*_*star (CanonicalRowCompletion.idealRowHom u P)
    ring
  · simp_all

variable {ι : Type*} [Fintype ι]

theorem slot_normalization (Z : ℝ) (hZ : 0<Z) (ell : ι→ℝ) :
    (∏i,((Z^(-ell i/2):ℝ):ℂ))=((Z^(-(∑i,ell i)/2):ℝ):ℂ) := by
  rw [←Complex.ofReal_prod,←Real.rpow_sum_of_pos hZ]
  congr 2
  simp only [neg_div,Finset.sum_div,Finset.sum_neg_distrib]

omit [NeZero M] in
theorem amplitude_product_eq_tuples (u : HeckeO)
    (V : ι→ℝ→ℂ) (b ell : ι→ℝ) (ζ : ι→ℂ) (Z : ℝ) (hZ : 0<Z) :
    (∏i,HeckePrimeRow.canonicalPrimeAmplitude M H u (V i) (b i) (Z^ell i) (ζ i))=
      ((Z^(-(∑i,ell i)/2):ℝ):ℂ)*
        ∑p∈Fintype.piFinset fun i=>livePrimes M H (V i) (b i) <| Z^ell i,
        (∏i,primeProfile (V i) (Z^ell i) (ζ i) (p i))*
          star (CanonicalRowCompletion.idealRowHom u <| ∏i,p i) := by
  simp_rw [amplitude_eq_live M H _ _ _ _ _ _ hZ]
  rw [Finset.prod_mul_distrib,slot_normalization Z hZ,conjugate_mark_product]

variable (data : RowData) (V : ι→ℝ→ℂ) (a b ell : ι→ℝ) (Z : ℝ) (hZ : 0<Z)
  (hV : ∀i x,V i x≠0 → x∈Set.Icc (a i) (b i))
  (hlarge : ∀i,(baseCharacter data |>.modulus.absNorm:ℝ)<a i*Z^ell i)
  (hsep : ∀i j,i≠j → b i*Z^ell i<a j*Z^ell j ∨
    b j*Z^ell j<a i*Z^ell i)
  (p : ι→HeckeIdeal)
  (hp : p∈Fintype.piFinset
    (fun i=>livePrimes M H (V i) (b i) <| Z^ell i))
include hZ hV hsep hp

omit [NeZero M] in
theorem live_tuple_injective : Function.Injective p := by
  intro i j he
  by_contra hij
  have hi := livePrime_data M H (V i) (a i) (b i) (Z^ell i)
    (Real.rpow_pos_of_pos hZ _) (hV i) (p i) <| Fintype.mem_piFinset.mp hp i
  have hj := livePrime_data M H (V j) (a j) (b j) (Z^ell j)
    (Real.rpow_pos_of_pos hZ _) (hV j) (p j) <| Fintype.mem_piFinset.mp hp j
  rw [he] at hi
  rcases hsep i j hij with h|h <;> linarith [hi.2.2.1,hi.2.2.2,hj.2.2.1,hj.2.2.2]

include hlarge in
omit [NeZero M] in
theorem live_tuple_admissible :
    CanonicalQuadraticSieve.Admissible <| ∏i,p i := by
  have hd i := livePrime_data M H (V i) (a i) (b i) (Z^ell i)
    (Real.rpow_pos_of_pos hZ _) (hV i) (p i) <| Fintype.mem_piFinset.mp hp i
  have hs (i : ι) : CanonicalQuadraticSieve.Supported <| p i := by
    by_contra hn
    exact base_nonzero_prime data (p i) (hd i).1 (hlarge i |>.trans_le (hd i).2.2.1)
      <| fixedBase_zero_unsupported data.η data.m data.f data.lambda_dvd data.two_dvd (p i) hn
  have hi := live_tuple_injective M H V a b ell Z hZ hV hsep p hp
  have hsprod : CanonicalQuadraticSieve.Supported <| ∏i,p i := by
    have hh (S : Finset ι) : CanonicalQuadraticSieve.Supported <| ∏i∈S,p i := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact ⟨one_ne_zero,by intro P hP;simp only [UniqueFactorizationMonoid.normalizedFactors_one,Multiset.notMem_zero] at hP⟩
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi]
        exact CanonicalQuadraticSieve.supported_mul_iff _ _ |>.mpr ⟨hs i,ih⟩
    exact hh Finset.univ
  refine ⟨hsprod.1,?_,?_⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      let := Ideal.isPrime_of_prime (hd i).1 |>.isMaximal (hd i).1.ne_zero
      let := Ideal.isPrime_of_prime (hd j).1 |>.isMaximal (hd j).1.ne_zero
      exact Ideal.isCoprime_of_isMaximal (hi.ne hij) |>.isRelPrime
    · intro i _
      exact hd i |>.1.squarefree
  · intro P hP
    exact hsprod.2 P hP

end OAI.SevenEighths.InverseInitialPhysicalSlots
