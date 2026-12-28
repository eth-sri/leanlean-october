module

public import OAI.NumberTheory.DirichletL.Mellin.SixthPowerAverage

@[expose] public noncomputable section

namespace OAI.SmoothMobiusCorrection

open Filter Finset Complex NumberField UniqueFactorizationMonoid Set

open scoped Classical

section

open IdealMobiusDivisorSum hiding O

open CanonicalRowCompletion (primeValueHom primeValueHom_prime)

abbrev PrimeIdeal := {P : Ideal ActualEisensteinCubic.O // Prime P}

def primeProduct (s : Finset PrimeIdeal)  := ∏ P ∈ s, P.val

section
variable (I : Ideal ActualEisensteinCubic.O)

def primeSet : Finset PrimeIdeal :=
  (primeSupport I).attach.image (fun P => ⟨P.val, support_prime P.property⟩)

@[simp] theorem mem_primeSet (P : PrimeIdeal) :
    P ∈ primeSet I ↔ P.val ∈ primeSupport I := by
  simp only [primeSet, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨Q,hQ⟩
    simpa only [←congrArg Subtype.val hQ] using Q.property
  · intro h
    exact ⟨⟨P.val,h⟩,rfl⟩

end

section
variable (s : Finset PrimeIdeal)

theorem primeProduct_ne_zero : primeProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun P _ => P.property.ne_zero)

theorem factors_primeProduct :
    normalizedFactors (primeProduct s) = s.val.map Subtype.val := by
  simpa only [primeProduct, Finset.prod_eq_multiset_prod] using normalizedFactors_prod_of_prime
        (m := s.val.map (fun P => P.val)) (by
          intro P hP
          obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp hP
          exact Q.property)

theorem primeSet_primeProduct : primeSet (primeProduct s) = s := by
  ext P
  rw [mem_primeSet]
  simp only [primeSupport, factors_primeProduct, Multiset.mem_toFinset,
    Multiset.mem_map, Finset.mem_val]
  grind

end

theorem primeProduct_injective : Function.Injective primeProduct := by
  intro s t h
  simpa only [primeSet_primeProduct] using congrArg primeSet h

theorem primeProduct_primeSet (I) (hI : Squarefree I) :
    primeProduct (primeSet I) = I := by
  unfold primeProduct primeSet
  rw [Finset.prod_image]
  · exact (Finset.prod_attach (primeSupport I) (fun Q => Q)).trans
      (squarefree_support_product_self hI)
  · intro P hP Q hQ he
    grind

variable (w : Ideal ActualEisensteinCubic.O → ℂ)

def mobiusPrimeCoeff (I)  :=
  moebius I * primeValueHom w I

theorem mobiusPrimeCoeff_primeProduct (s) :
    mobiusPrimeCoeff w (primeProduct s) = ∏ P ∈ s, -w P.val := by
  rw [mobiusPrimeCoeff,show (moebius (primeProduct s) : ℂ)=(-1)^s.card by
      rw [(show Squarefree (primeProduct s) by
          rw [squarefree_iff_nodup_normalizedFactors (primeProduct_ne_zero s),factors_primeProduct]
          exact s.nodup.map Subtype.val_injective).moebius_eq,factors_eq_normalizedFactors,
        factors_primeProduct]
      simp]
  simp only [primeProduct,map_prod,primeValueHom_prime _ _ (Subtype.property _)]
  rw [Finset.prod_neg]

theorem mobiusPrimeCoeff_tsum :
    ∑' I : Ideal ActualEisensteinCubic.O, mobiusPrimeCoeff w I =
      ∑' s : Finset PrimeIdeal, ∏ P ∈ s, -w P.val := by
  apply tsum_eq_tsum_of_ne_zero_bij (fun s => primeProduct s.val)
  · exact primeProduct_injective.comp Subtype.val_injective
  · intro I hI
    have hs : Squarefree I := by
      by_contra hs
      exact hI (by simp [mobiusPrimeCoeff,moebius_of_not_squarefree hs])
    exact ⟨⟨primeSet I,show ∏ P ∈ primeSet I, -w P.val ≠ 0 by
        rw [←mobiusPrimeCoeff_primeProduct,primeProduct_primeSet I hs]
        exact hI⟩,primeProduct_primeSet I hs⟩
  · intro s
    exact mobiusPrimeCoeff_primeProduct w s.val

end

section
variable (P : PrimeIdeal)

lemma prime_norm_two_le : 2 ≤ Ideal.absNorm P.val := by
  have h0 : Ideal.absNorm P.val ≠ 0 := fun h => P.property.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm P.val ≠ 1 := by
    intro h
    apply P.property.not_isUnit
    rw [Ideal.absNorm_eq_one_iff.mp h]
    simp
  omega

lemma prime_norm_pos : (0 : ℝ) < Ideal.absNorm P.val := by
  have h := prime_norm_two_le P
  positivity

section
variable (s : ℂ)

def primeNormPower  := (Ideal.absNorm P.val : ℂ)^(-s)

lemma norm_primeNormPower :
    ‖primeNormPower P s‖= Ideal.absNorm P.val ^(-s.re) := Complex.norm_cpow_eq_rpow_re_of_pos (prime_norm_pos P) (-s)

end

end

lemma one_sub_ne_zero {x : ℂ} (hx : ‖x‖<1) : 1-x≠0 := by
  intro h
  simp [show x=1 by grind] at hx

lemma prime_norm_series_summable (σ : ℝ) (hσ : 0<σ) :
    Summable (fun P : PrimeIdeal => (Ideal.absNorm P.val:ℝ)^(-(1+σ))) := by
  apply ((CubicEisenstein.fullIdealWeight_summable_norm (1+σ) (by simp;linarith)).comp_injective
        (i := fun P : PrimeIdeal => P.val) Subtype.val_injective).congr
  intro P
  simp only [Function.comp_def,CubicEisenstein.fullIdealWeight,ite_eq_right P.property.ne_zero]
  simpa  using
    Complex.norm_cpow_eq_rpow_re_of_pos (prime_norm_pos P) (-(1+σ))

section

open ShortDraftHeckeBridge hiding O

open IdealMobiusDivisorSum hiding O

lemma prod_primeSet {M } [CommMonoid M] (I) (f : Ideal ActualEisensteinCubic.O→M) :
    ∏P∈primeSet I,f P.val =∏P∈primeSupport I,f P := by
  unfold primeSet
  rw [Finset.prod_image]
  · exact Finset.prod_attach (primeSupport I) f
  · intro P hP Q hQ he
    grind

end

open ShortDraftHeckeBridge hiding O

variable (a : Ideal ActualEisensteinCubic.O→ℂ)

lemma normFiber_tsum (n) :
    ∑'I : {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=n},a I.val =normFiberCoeff a n := by
  let : Fintype {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=n} :=
    (Ideal.finite_setOfPred_absNorm_eq (S := ActualEisensteinCubic.O) n).fintype
  rw [tsum_fintype]
  symm
  apply Finset.sum_bij (fun I hI => ⟨I,FiniteSFactor.mem_fiber.mp hI⟩)
  · simp
  · simp
  · intro I hI
    exact ⟨I.val,FiniteSFactor.mem_fiber.mpr I.property,rfl⟩
  simp

lemma idealDirichlet_fiber (s) (n) :
    ∑'I : {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=n},a I.val*CubicEisenstein.fullIdealWeight s I.val =
      LSeries.term (normFiberCoeff a) s n := by
  by_cases hn : n=0
  · subst n
    have hz (I : {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=0}) : CubicEisenstein.fullIdealWeight s I.val=0 := by
      simp [CubicEisenstein.fullIdealWeight,Ideal.absNorm_eq_zero_iff.mp I.property]
    simp only [hz,mul_zero,tsum_zero,LSeries.term_zero]
  · have ht (I : {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=n}) :
        CubicEisenstein.fullIdealWeight s I.val=n^(-s) := by
      rw [CubicEisenstein.fullIdealWeight,ite_eq_right (by grind),I.property]
    simp_rw [ht]
    rw [tsum_mul_right,normFiber_tsum,LSeries.term_of_ne_zero hn,Complex.cpow_neg,div_eq_mul_inv]

theorem idealDirichlet_eq_LSeries (ha : ∀I,‖a I‖≤1)
    (s) (hs : 1<s.re) :
    ∑'I : Ideal ActualEisensteinCubic.O,a I*CubicEisenstein.fullIdealWeight s I =LSeries (normFiberCoeff a) s := by
  have hh := (show Summable (fun I : Ideal ActualEisensteinCubic.O => a I*CubicEisenstein.fullIdealWeight s I) by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun I => ?_) (CubicEisenstein.fullIdealWeight_summable_norm s hs)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha I)).hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n => ∑'I : {I : Ideal ActualEisensteinCubic.O // Ideal.absNorm I=n},
    a I.val*CubicEisenstein.fullIdealWeight s I.val) _ at hh
  simp_rw [idealDirichlet_fiber] at hh
  exact hh.tsum_eq.symm
