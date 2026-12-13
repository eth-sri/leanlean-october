module

public import OAI.NumberTheory.DirichletL.Mellin.SixthPowerAverage

@[expose] public noncomputable section

namespace OAI.SmoothMobiusCorrection
open scoped Topology
open Finset Complex
open scoped Classical LSeries.notation ArithmeticFunction.Moebius
open UniqueFactorizationMonoid
open scoped ContDiff

section
open IdealMobiusDivisorSum hiding O
open CanonicalRowCompletion (primeValueHom primeValueHom_prime)

abbrev PrimeIdeal := {P : EisIdeal // Prime P}
def primeProduct (s : Finset PrimeIdeal) : EisIdeal := ∏ P ∈ s, P.val

def primeSet (I : EisIdeal) : Finset PrimeIdeal :=
  primeSupport I |>.attach.image fun P => ⟨P.val, support_prime P.property⟩

@[simp] theorem mem_primeSet (I : EisIdeal) (P : PrimeIdeal) :
    P ∈ primeSet I ↔ P.val ∈ primeSupport I := by
  simp only [primeSet, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · grind
  · intro h
    exact ⟨⟨P.val,h⟩,rfl⟩

section
variable (s : Finset PrimeIdeal)

theorem primeProduct_ne_zero : primeProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P _ => P.property.ne_zero

theorem factors_primeProduct :
    normalizedFactors (primeProduct s) = s.val.map Subtype.val := by
  have h := normalizedFactors_prod_of_prime
    (m := s.val.map fun P => P.val) <| by
      intro P hP
      obtain ⟨Q,hQ,rfl⟩ := Multiset.mem_map.mp hP
      exact Q.property
  exact h

theorem primeSet_primeProduct : primeSet (primeProduct s) = s := by
  ext P
  rw [mem_primeSet]
  simp only [primeSupport, factors_primeProduct, Multiset.mem_toFinset,
    Multiset.mem_map, Finset.mem_val]
  constructor
  · simp
  · grind

end

theorem primeProduct_injective : Function.Injective primeProduct := by
  intro s t h
  simpa only [primeSet_primeProduct] using congrArg primeSet h

theorem primeProduct_squarefree (s : Finset PrimeIdeal) : Squarefree <| primeProduct s := by
  rw [squarefree_iff_nodup_normalizedFactors <| primeProduct_ne_zero s,factors_primeProduct]
  exact s.nodup.map Subtype.val_injective

theorem primeProduct_primeSet (I : EisIdeal) (hI : Squarefree I) :
    primeProduct (primeSet I) = I := by
  unfold primeProduct primeSet
  rw [Finset.prod_image]
  · exact Finset.prod_attach (primeSupport I) (fun Q => Q) |>.trans
      <| squarefree_support_product_self hI
  · intro P hP Q hQ he
    grind

variable (w : EisIdeal → ℂ)

def mobiusPrimeCoeff (I : EisIdeal) : ℂ :=
  (moebius I : ℂ) * primeValueHom w I

theorem mobiusPrimeCoeff_nonsquarefree (I : EisIdeal)
    (hI : ¬Squarefree I) : mobiusPrimeCoeff w I=0 := by
  simp [mobiusPrimeCoeff,moebius_of_not_squarefree hI]

theorem mobiusPrimeCoeff_primeProduct (s : Finset PrimeIdeal) :
    mobiusPrimeCoeff w (primeProduct s) = ∏ P ∈ s, -w P.val := by
  rw [mobiusPrimeCoeff,show (moebius <| primeProduct s : ℂ)=(-1:ℂ)^s.card by
    rw [primeProduct_squarefree s |>.moebius_eq,factors_eq_normalizedFactors,
      factors_primeProduct]
    simp]
  simp only [primeProduct,map_prod,primeValueHom_prime _ _ <| Subtype.property _]
  rw [Finset.prod_neg]

theorem mobiusPrimeCoeff_tsum :
    (∑' I : EisIdeal, mobiusPrimeCoeff w I) =
      ∑' s : Finset PrimeIdeal, ∏ P ∈ s, -w P.val := by
  apply tsum_eq_tsum_of_ne_zero_bij fun s => primeProduct s.val
  · exact primeProduct_injective.comp Subtype.val_injective
  · intro I hI
    have hs : Squarefree I := by
      by_contra hs
      exact hI <| mobiusPrimeCoeff_nonsquarefree w I hs
    have hp : (∏ P ∈ primeSet I, -w P.val) ≠ 0 := by
      rw [←mobiusPrimeCoeff_primeProduct,primeProduct_primeSet I hs]
      exact hI
    exact ⟨⟨primeSet I,hp⟩,primeProduct_primeSet I hs⟩
  · intro s
    exact mobiusPrimeCoeff_primeProduct w s.val

theorem mobiusPrimeCoeff_euler
    (hw : Summable fun P : PrimeIdeal => ‖w P.val‖) :
    (∑' I : EisIdeal, mobiusPrimeCoeff w I) =
      ∏' P : PrimeIdeal, (1-w P.val) := by
  rw [mobiusPrimeCoeff_tsum]
  simpa only [sub_eq_add_neg] using
    tprod_one_add (summable_finsetProd_of_summable_norm <| by simpa using hw) |>.symm

end

section

section
variable (P : PrimeIdeal)

lemma prime_norm_two_le : 2 ≤ Ideal.absNorm P.val := by
  have h0 : Ideal.absNorm P.val ≠ 0 := fun h => P.property.ne_zero <| Ideal.absNorm_eq_zero_iff.mp h
  have h1 : Ideal.absNorm P.val ≠ 1 := by
    intro h
    apply P.property.not_isUnit
    rw [Ideal.absNorm_eq_one_iff.mp h]
    simpa only [Ideal.one_eq_top] using (show IsUnit (1 : EisIdeal) from isUnit_one)
  omega

lemma prime_norm_pos : (0 : ℝ) < Ideal.absNorm P.val := by
  have h := prime_norm_two_le P
  positivity

def primeNormPower (s : ℂ) : ℂ := (Ideal.absNorm P.val : ℂ)^(-s)

lemma norm_primeNormPower (s : ℂ) :
    ‖primeNormPower P s‖=𝒩 P.val^(-s.re) := Complex.norm_cpow_eq_rpow_re_of_pos (prime_norm_pos P) <| -s

end

lemma one_sub_ne_zero {x : ℂ} (hx : ‖x‖<1) : 1-x≠0 := by
  intro h
  simp [sub_eq_zero.mp h |>.symm] at hx

lemma prime_norm_series_summable (σ : ℝ) (hσ : 0<σ) :
    Summable fun P : PrimeIdeal => 𝒩 P.val^(-(1+σ)) := by
  apply CubicEisenstein.fullIdealWeight_summable_norm (1+(σ:ℂ)) (by simp;linarith) |>.comp_injective
    (i := fun P : PrimeIdeal => P.val) Subtype.val_injective |>.congr
  intro P
  simp only [Function.comp_def,CubicEisenstein.fullIdealWeight,ite_eq_right P.property.ne_zero]
  exact (Complex.norm_cpow_eq_rpow_re_of_pos (prime_norm_pos P) <| -(1+(σ:ℂ)))

end

section
open ShortDraftHeckeBridge hiding O
open IdealMobiusDivisorSum hiding O
open CanonicalRowCompletion (primeValueHom primeValueHom_prime)

lemma prod_primeSet {M : Type*} [CommMonoid M] (I : EisIdeal) (f : EisIdeal→M) :
    (∏P∈primeSet I,f P.val)=∏P∈primeSupport I,f P := by
  unfold primeSet
  rw [Finset.prod_image]
  · apply Finset.prod_attach
  · intro P hP Q hQ he
    grind

end
open ShortDraftHeckeBridge hiding O

variable (a : EisIdeal→ℂ)

lemma normFiber_tsum (n : ℕ) :
    (∑'I : {I : EisIdeal // Ideal.absNorm I=n},a I.val)=normFiberCoeff a n := by
  let : Fintype {I : EisIdeal // Ideal.absNorm I=n} :=
    Ideal.finite_setOfPred_absNorm_eq (S := ActualEisensteinCubic.O) n |>.fintype
  rw [tsum_fintype]
  symm
  change (∑I∈FiniteSFactor.fiber n,a I)=_
  apply Finset.sum_bij fun I hI => (⟨I,FiniteSFactor.mem_fiber.mp hI⟩ : {I : EisIdeal // Ideal.absNorm I=n})
  · intro I hI
    exact Finset.mem_univ _
  · intro I hI J hJ he
    exact congrArg Subtype.val he
  · intro I hI
    exact ⟨I.val,FiniteSFactor.mem_fiber.mpr I.property,rfl⟩
  · intro I hI
    rfl

lemma idealDirichlet_fiber (s : ℂ) (n : ℕ) :
    (∑'I : {I : EisIdeal // Ideal.absNorm I=n},a I.val*CubicEisenstein.fullIdealWeight s I.val)=
      LSeries.term (normFiberCoeff a) s n := by
  by_cases hn : n=0
  · subst n
    have hz (I : {I : EisIdeal // Ideal.absNorm I=0}) : CubicEisenstein.fullIdealWeight s I.val=0 := by
      simp [CubicEisenstein.fullIdealWeight,Ideal.absNorm_eq_zero_iff.mp I.property]
    simp [*]
  · have ht (I : {I : EisIdeal // Ideal.absNorm I=n}) :
        CubicEisenstein.fullIdealWeight s I.val=(n:ℂ)^(-s) := by
      rw [CubicEisenstein.fullIdealWeight,ite_eq_right fun h => hn <| by rw [←I.property,h,map_zero],I.property]
    simp_rw [ht]
    rw [tsum_mul_right,normFiber_tsum,LSeries.term_of_ne_zero hn,Complex.cpow_neg,div_eq_mul_inv]

variable (ha : ∀I,‖a I‖≤1) (s : ℂ) (hs : 1<s.re)
include ha hs

lemma idealDirichlet_summable :
    Summable fun I : EisIdeal => a I*CubicEisenstein.fullIdealWeight s I := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun I => ?_) <| CubicEisenstein.fullIdealWeight_summable_norm s hs
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <| ha I

theorem idealDirichlet_eq_LSeries :
    (∑'I : EisIdeal,a I*CubicEisenstein.fullIdealWeight s I)=LSeries (normFiberCoeff a) s := by
  have hh := idealDirichlet_summable a ha s hs |>.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (∑'I : {I : EisIdeal // Ideal.absNorm I=·},
    a I.val*CubicEisenstein.fullIdealWeight s I.val) _ at hh
  simp_rw [idealDirichlet_fiber] at hh
  exact hh.tsum_eq.symm

end OAI.SmoothMobiusCorrection
