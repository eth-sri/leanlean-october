module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSlotGap
public import OAI.NumberTheory.DirichletL.Moments.LiveDomain

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationSource
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationShortening
open CenteredMomentAmplificationAllocation CenteredMomentGaussEnergy
open CenteredMomentSupportedCorrelation CenteredMomentSourceRow

theorem primeRoot_ne_zero (p : Eis) (hp : p ≠ 0) (k : ℕ) : primeRoot p k ≠ 0 := by
  unfold primeRoot
  apply Complex.ofReal_ne_zero.mpr
  apply Real.sqrt_ne_zero'.mpr
  apply pow_pos
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr hp

theorem original_error_shortening {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i, Supported ⟮a i⟯)
    (hap : ∀ i, goodLambda^2 ∣ a i-1) (c : α → ℂ)
    (p : Eis) (hp : Prime p) (hs : Supported ⟮p⟯)
    (hpp : goodLambda^2 ∣ p-1) (n : ℕ) (h : Eis) :
    amplificationError S a ha c (fun i => multiplicity p <| a i) p (n+1) h =
      primeRoot p (n+1)*errorScalar p hp.ne_zero n h*
        gaussPolynomial S
          (fun i => primeRemainder p hp (a i) <| supported_element_ne_zero _ <| ha i)
          (fun i => primeRemainder_supported p hp (a i) <| ha i)
          (fun i => if multiplicity p (a i)=n+1 then
            c i*residualCharacter p (n+1)
              (primeRemainder p hp (a i) <| supported_element_ne_zero _ <| ha i) else 0) h := by
  unfold amplificationError gaussPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  by_cases hv : multiplicity p (a i)=n+1
  · simp only [ite_eq_left hv]
    let r := primeRemainder p hp (a i) <| supported_element_ne_zero _ <| ha i
    have hr := primeRemainder_supported p hp (a i) <| ha i
    have hcop := hp.irreducible.coprime_iff_not_dvd.mpr
      (primeRemainder_spec p hp (a i) <| supported_element_ne_zero _ <| ha i).2
    have hf : a i=p^(n+1)*r := by
      simpa only [hv] using primeRemainder_spec p hp (a i) (supported_element_ne_zero _ <| ha i) |>.1
    have he' : gaussRow (a i) (ha i) h-gaussRow (a i) (ha i) (p^6*h) =
        primeRoot p (n+1)*(errorScalar p hp.ne_zero n h *
          (residualCharacter p (n+1) r*gaussRow r hr h)) := by
      have hh := div_eq_iff (primeRoot_ne_zero p hp.ne_zero <| n+1) |>.mp <| central_error_shortening p r n hs hr hpp
        (primeRemainder_primary p hp hpp (a i) (ha i) <| hap i) hcop h
      simp only [hf,errorScalar]
      exact hh.trans <| by ring
    rw [he']
    ring
  · simp [*]

theorem source_error_shortening (S : EisIdeals) (c : EisIdeal → ℂ)
    (p : Eis) (hp : Prime p) (hs : Supported ⟮p⟯)
    (hpp : goodLambda^2 ∣ p-1) (n : ℕ) (h : Eis) :
    amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      (fun I : supportedColumns S => c I)
      (fun I => multiplicity p <| sourceGenerator S I) p (n+1) h =
      primeRoot p (n+1)*errorScalar p hp.ne_zero n h*
        gaussPolynomial Finset.univ
          (fun I : supportedColumns S => primeRemainder p hp (sourceGenerator S I)
            <| supported_element_ne_zero _ <| sourceGenerator_supported S I)
          (fun I => primeRemainder_supported p hp (sourceGenerator S I) <| sourceGenerator_supported S I)
          (fun I => if multiplicity p (sourceGenerator S I)=n+1 then
            c I*residualCharacter p (n+1)
              (primeRemainder p hp (sourceGenerator S I)
                <| supported_element_ne_zero _ <| sourceGenerator_supported S I) else 0) h := by
  apply original_error_shortening _ _ _ _ _ p hp hs hpp n h
  intro I
  exact primaryGenerator_spec I (supported_primaryGenerator_ne_zero I
    (Finset.mem_filter.mp I.property).2) |>.2

end OAI.SevenEighths.CenteredMomentAmplificationSource

namespace OAI.SevenEighths.CenteredMomentAmplificationSourceDomain
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationAllocation
open CenteredMomentSupportedCorrelation CenteredMomentSourceRow

section
variable (p : Eis) (hp : Prime p)

def residualIdeal (I : EisIdeal) : EisIdeal :=
  if hI : Supported I then ⟮primeRemainder p hp (primaryGenerator I)
    (supported_primaryGenerator_ne_zero I hI)⟯ else 0

theorem residualIdeal_supported (I : EisIdeal) (hI : Supported I) :
    Supported <| residualIdeal p hp I := by
  rw [residualIdeal,dite_eq_left hI]
  exact primeRemainder_supported p hp (primaryGenerator I)
    <| by rw [primary_span_supported I hI];exact hI

theorem residualIdeal_generator (hpp : goodLambda^2 ∣ p-1)
    (I : EisIdeal) (hI : Supported I) :
    primaryGenerator (residualIdeal p hp I) =
      primeRemainder p hp (primaryGenerator I) (supported_primaryGenerator_ne_zero I hI) := by
  rw [residualIdeal,dite_eq_left hI]
  apply primaryGenerator_span
  · apply supported_element_ne_zero
    simpa only [residualIdeal,dite_eq_left hI] using residualIdeal_supported p hp I hI
  · exact primeRemainder_primary p hp hpp (primaryGenerator I)
      (by rw [primary_span_supported I hI];exact hI)
      (primaryGenerator_spec I <| supported_primaryGenerator_ne_zero I hI).2

theorem residualIdeal_reconstruct (I : EisIdeal) (hI : Supported I) :
    ⟮p⟯^(multiplicity p <| primaryGenerator I)*residualIdeal p hp I=I := by
  rw [residualIdeal,dite_eq_left hI,Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton,
    ← (primeRemainder_spec p hp (primaryGenerator I) (supported_primaryGenerator_ne_zero I hI)).1]
  exact primary_span_supported I hI

end

variable (S : EisIdeals) (p : Eis)

def valuationColumns (k : ℕ) : EisIdeals :=
  supportedColumns S |>.filter fun I => multiplicity p (primaryGenerator I)=k

def residualColumns (hp : Prime p) (k : ℕ) : EisIdeals :=
  valuationColumns S p k |>.image <| residualIdeal p hp

theorem valuationColumns_supported (k : ℕ)
    (I : EisIdeal) (hI : I∈valuationColumns S p k) : Supported I :=
  Finset.mem_filter.mp (Finset.mem_filter.mp hI).1 |>.2

variable (hp : Prime p) (k : ℕ)

theorem residualIdeal_injOn :
    Set.InjOn (residualIdeal p hp) <| valuationColumns S p k := by
  intro I hI J hJ he
  have hi := residualIdeal_reconstruct p hp I <| valuationColumns_supported S p k I hI
  have hj := residualIdeal_reconstruct p hp J <| valuationColumns_supported S p k J hJ
  rw [Finset.mem_filter.mp hI |>.2] at hi
  rw [Finset.mem_filter.mp hJ |>.2] at hj
  grind

theorem residualColumns_supported
    (I : EisIdeal) (hI : I∈residualColumns S p hp k) : Supported I := by
  obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hI
  exact residualIdeal_supported p hp J <| valuationColumns_supported S p k J hJ

theorem residual_column_sum (c f : EisIdeal → ℂ) :
    (∑ I∈valuationColumns S p k,c I*f (residualIdeal p hp I))=
      ∑ I∈residualColumns S p hp k,c (⟮p⟯^k*I)*f I := by
  rw [residualColumns,Finset.sum_image <| residualIdeal_injOn S p hp k]
  apply Finset.sum_congr rfl
  intro I hI
  have hi := residualIdeal_reconstruct p hp I <| valuationColumns_supported S p k I hI
  rw [Finset.mem_filter.mp hI |>.2] at hi
  rw [hi]

end OAI.SevenEighths.CenteredMomentAmplificationSourceDomain

namespace OAI.SevenEighths.CenteredMomentAmplificationSourcePolynomial
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationShortening
open CenteredMomentAmplificationSourceDomain CenteredMomentGaussEnergy
open CenteredMomentSupportedCorrelation CenteredMomentSourceRow CenteredMomentLiveDomain

theorem residual_primaryGaussRow (p : Eis) (hp : Prime p)
    (hpp : goodLambda^2 ∣ p-1) (I : EisIdeal) (hI : Supported I) (h : Eis) :
    primaryGaussRow (residualIdeal p hp I) h=
      gaussRow (primeRemainder p hp (primaryGenerator I)
        <| supported_primaryGenerator_ne_zero I hI)
        (primeRemainder_supported p hp (primaryGenerator I)
          <| by rw [primary_span_supported I hI];exact hI) h := by
  simp only [primaryGaussRow,dite_eq_left <| residualIdeal_supported p hp I hI,
    residualIdeal_generator p hp hpp I hI]

variable (S : EisIdeals) (c : EisIdeal → ℂ) (p : Eis) (hp : Prime p)
  (hpp : goodLambda^2 ∣ p-1) (k : ℕ)

theorem supported_residualColumns :
    supportedColumns (residualColumns S p hp k)=residualColumns S p hp k := by
  apply Finset.filter_eq_self.mpr
  apply residualColumns_supported

include hpp in
theorem remainder_polynomial (h : Eis) :
    gaussPolynomial Finset.univ
      (fun I : supportedColumns S => primeRemainder p hp (sourceGenerator S I)
        (supported_element_ne_zero _ (sourceGenerator_supported S I)))
      (fun I => primeRemainder_supported p hp (sourceGenerator S I) (sourceGenerator_supported S I))
      (fun I => if multiplicity p (sourceGenerator S I)=k then
        c I*residualCharacter p k
          (primeRemainder p hp (sourceGenerator S I)
            (supported_element_ne_zero _ (sourceGenerator_supported S I))) else 0) h =
      gaussPolynomial Finset.univ (sourceGenerator (residualColumns S p hp k))
        (sourceGenerator_supported (residualColumns S p hp k))
        (fun I : supportedColumns (residualColumns S p hp k) =>
          c (⟮p⟯^k*I)*residualCharacter p k (primaryGenerator I)) h := by
  let f := fun I => residualCharacter p k (primaryGenerator I)*primaryGaussRow I h
  have he := residual_column_sum S p hp k c f
  have hl : (∑ I∈valuationColumns S p k,c I*f (residualIdeal p hp I))=
      gaussPolynomial Finset.univ
        (fun I : supportedColumns S => primeRemainder p hp (sourceGenerator S I)
          (supported_element_ne_zero _ (sourceGenerator_supported S I)))
        (fun I => primeRemainder_supported p hp (sourceGenerator S I) (sourceGenerator_supported S I))
        (fun I => if multiplicity p (sourceGenerator S I)=k then
          c I*residualCharacter p k
            (primeRemainder p hp (sourceGenerator S I)
              (supported_element_ne_zero _ (sourceGenerator_supported S I))) else 0) h := by
    rw [valuationColumns,Finset.sum_filter]
    unfold gaussPolynomial
    rw [← Finset.sum_coe_sort (supportedColumns S)]
    apply Finset.sum_congr rfl
    intro I hI
    dsimp only [sourceGenerator]
    rw [show f (residualIdeal p hp I)=
      residualCharacter p k (primeRemainder p hp (primaryGenerator I)
        (supported_primaryGenerator_ne_zero I (Finset.mem_filter.mp I.property).2))*
      gaussRow (primeRemainder p hp (primaryGenerator I)
        (supported_primaryGenerator_ne_zero I (Finset.mem_filter.mp I.property).2))
        (primeRemainder_supported p hp (primaryGenerator I)
          (by rw [primary_span_supported I (Finset.mem_filter.mp I.property).2]
              exact Finset.mem_filter.mp I.property |>.2)) h by
      dsimp only [f]
      rw [residualIdeal_generator p hp hpp I (Finset.mem_filter.mp I.property).2,
        residual_primaryGaussRow p hp hpp I (Finset.mem_filter.mp I.property).2 h]]
    split_ifs with hk <;> simp only [hk, ite_true, ite_false, zero_mul]
    ring
  refine hl.symm.trans (he.trans ?_)
  refine Eq.trans ?_ (source_gaussPolynomial (residualColumns S p hp k)
    (fun I => c (⟮p⟯^k*I)*residualCharacter p k (primaryGenerator I)) h).symm
  rw [supported_residualColumns]
  apply Finset.sum_congr rfl
  intro I hI
  ring

end OAI.SevenEighths.CenteredMomentAmplificationSourcePolynomial
