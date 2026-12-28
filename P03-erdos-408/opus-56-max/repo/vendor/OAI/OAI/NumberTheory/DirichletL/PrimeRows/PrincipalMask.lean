module

public import OAI.NumberTheory.DirichletL.PrimeRows.Principal
public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedHolomorphic
public import OAI.NumberTheory.DirichletL.Detector.CalibrationSupport

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve

local notation "O" => HeckeFamily.O

variable (S : Finset (Ideal O))

lemma calibration_nonzero_supported (hS : ∀P∈S,P.IsMaximal)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (a : O)
    (ha : (calibrationForSet S hS).residueMonoid a≠0) : Supported (Ideal.span {a}) := by
  have havoid := (calibrationForSet_coprime_iff S hS a).mp ((CubicEisenstein.isUnit_quotient_span_iff _ _).mp ((calibrationForSet S hS).residue.apply_ne_zero_iff.mp ha))
  rw [supported_span_iff]
  constructor
  · intro hd
    exact havoid (Ideal.span {λ₀}) (hbad (Finset.mem_insert_self _ _))
      (Ideal.mem_span_singleton.mpr hd)
  · intro hd
    exact havoid _ (hbad (by simp [CanonicalQuadraticSieve.fixedBadPrimes]))
      (Ideal.mem_span_singleton.mpr hd)

theorem calibrated_row_nonprincipal (hS : ∀P∈S,Prime P)
    (hmax : ∀P∈S,P.IsMaximal) (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S)
    (u) (hu : u.val≠1)
    (hcal : (calibrationForSet S hmax).residueMonoid u.val≠0) :
    (rowCharacter S hS u).residue≠1 := fun hp=>hu
      (by
          obtain ⟨v,hv⟩ := rawRow_principal_supported_isUnit u (calibration_nonzero_supported S hmax hbad u.val hcal) ((HeckeFiniteDeletion.principal_iff_of_mask _ _ (OAI.SevenEighths.HeckeFamily.excludePrimes_mask (rawRow u) S hS)).mp hp)
          by_contra hn
          exact rowCharacter_unit_nonprincipal S hS hbad u v hv.symm (by
              intro he
              subst v
              exact hn hv.symm) hp)
