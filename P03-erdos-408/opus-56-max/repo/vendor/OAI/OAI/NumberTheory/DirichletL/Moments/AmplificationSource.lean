module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationAllocation
public import OAI.NumberTheory.DirichletL.Moments.LiveDomain

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentAmplificationSource

open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss CenteredMomentAmplificationGlobal CenteredMomentAmplificationShortening CenteredMomentAmplificationAllocation CenteredMomentGaussEnergy CenteredMomentSupportedCorrelation CenteredMomentSourceRow

local notation "O" => ActualEisensteinCubic.O

theorem primeRoot_ne_zero (p) (hp : p ≠ 0) (k) : primeRoot p k ≠ 0 := by
  unfold primeRoot
  apply Complex.ofReal_ne_zero.mpr
  apply Real.sqrt_ne_zero'.mpr
  apply pow_pos
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hp))

theorem original_error_shortening {α } (S) (a : α → O)
    (ha : ∀ i, Supported (Ideal.span {a i}))
    (hap : ∀ i, goodLambda^2 ∣ a i-1) (c : α → ℂ)
    (p : O) (hp : Prime p) (hs : Supported (Ideal.span {p}))
    (hpp : goodLambda^2 ∣ p-1) (n) (h : O) :
    amplificationError S a ha c (fun i => multiplicity p (a i)) p (n+1) h =
      primeRoot p (n+1)*errorScalar p hp.ne_zero n h *
        gaussPolynomial S
          (fun i => primeRemainder p hp (a i) (supported_element_ne_zero _ (ha i)))
          (fun i => primeRemainder_supported p hp (a i) (ha i))
          (fun i => if multiplicity p (a i)=n+1 then
            c i*residualCharacter p (n+1)
              (primeRemainder p hp (a i) (supported_element_ne_zero _ (ha i))) else 0) h := by
  unfold amplificationError gaussPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  by_cases hv : multiplicity p (a i)=n+1
  · let r := primeRemainder p hp (a i) (supported_element_ne_zero _ (ha i))
    have hr := primeRemainder_supported p hp (a i) (ha i)
    have he' : gaussRow (a i) (ha i) h-gaussRow (a i) (ha i) (p^6*h) =
        primeRoot p (n+1)*(errorScalar p hp.ne_zero n h *
          (residualCharacter p (n+1) r*gaussRow r hr h)) := by
      simp only [show a i=p^(n+1)*r by simpa only [hv] using (primeRemainder_spec p hp (a i) (supported_element_ne_zero _ (ha i))).1,errorScalar]
      exact ((div_eq_iff (primeRoot_ne_zero p hp.ne_zero (n+1))).mp (show (gaussRow (p^(n+1)*r) (supported_mul_elements _ _ (OAI.SevenEighths.CenteredMomentUnequal.supported_power p hs (n+1)) hr) h - gaussRow (p^(n+1)*r) (supported_mul_elements _ _ (OAI.SevenEighths.CenteredMomentUnequal.supported_power p hs (n+1)) hr) (p^6*h)) / primeRoot p (n+1) = (OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal p (OAI.SevenEighths.ProbePhysical.supportedElement_ne_zero p hs) n h - OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal p (OAI.SevenEighths.ProbePhysical.supportedElement_ne_zero p hs) n (p^6*h)) * (residualCharacter p (n+1) r * gaussRow r hr h) by
          have hup := (primeRemainder_primary p hp hpp (a i) (ha i) (hap i))
          have hcop := (hp.irreducible.coprime_iff_not_dvd.mpr (primeRemainder_spec p hp (a i) (supported_element_ne_zero _ (ha i))).2)
          rw [gaussRow_shortening p r _ hs hr hpp hup hcop,
            gaussRow_shortening p r _ hs hr hpp hup hcop, show gaussRow r hr (p^6*h) = gaussRow r hr h by
              unfold gaussRow
              rw [OAI.SevenEighths.CenteredMomentAmplification.gauss_sixth_frequency r hr p h hcop]]
          unfold OAI.SevenEighths.CenteredMomentAmplificationLocal.centralLocal
          rw [← primeRoot_sq p _]
          ring)).trans (by ring)
    grind
  grind

theorem source_error_shortening (S) (c : Ideal O → ℂ)
    (p : O) (hp : Prime p) (hs : Supported (Ideal.span {p}))
    (hpp : goodLambda^2 ∣ p-1) (n) (h : O) :
    amplificationError Finset.univ (sourceGenerator S) (sourceGenerator_supported S)
      (fun I : supportedColumns S => c I)
      (fun I => multiplicity p (sourceGenerator S I)) p (n+1) h =
      primeRoot p (n+1)*errorScalar p hp.ne_zero n h *
        gaussPolynomial Finset.univ
          (fun I : supportedColumns S => primeRemainder p hp (sourceGenerator S I)
            (supported_element_ne_zero _ (sourceGenerator_supported S I)))
          (fun I => primeRemainder_supported p hp (sourceGenerator S I) (sourceGenerator_supported S I))
          (fun I => if multiplicity p (sourceGenerator S I)=n+1 then
            c I*residualCharacter p (n+1)
              (primeRemainder p hp (sourceGenerator S I)
                (supported_element_ne_zero _ (sourceGenerator_supported S I))) else 0) h := by
  apply original_error_shortening _ _ _ _ _ p hp hs hpp n h
  intro I
  exact (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I
    (Finset.mem_filter.mp I.property).2)).2
