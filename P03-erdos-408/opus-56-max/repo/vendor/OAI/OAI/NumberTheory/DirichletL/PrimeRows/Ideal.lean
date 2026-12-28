module

public import OAI.NumberTheory.DirichletL.PrimeRows.Unramified
public import OAI.NumberTheory.DirichletL.Detector.SourceExclusions

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler CanonicalRowCompletion CanonicalQuadraticSieve CompletedGauss

def idealUnramifiedCorrection (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  unramifiedClosed P.val.absNorm (actualAPhase η (primaryGenerator P.val))
    (idealCoeff η P.val) (idealRowHom u.val P.val) x w z

theorem localCorrection_unramified_ideal (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hcop : IsCoprime P.val (Ideal.span {u.val}))
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    localCorrection η u P x w z=idealUnramifiedCorrection η u P x w z := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have he := localCorrection_unramified η u p hp hg.1 hg.2 ((primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs)).2) hsp (((Ideal.isCoprime_span_singleton_iff p u.val).mp
        (by grind)).symm) x w z hx hw hz
  rw [show ⟨Ideal.span {p},Ideal.prime_span_singleton_iff.mpr hp⟩=P from Subtype.ext hspan] at he
  unfold actualUnramifiedClosed at he
  rwa [←idealCoeff_span η hp.ne_zero,←idealRowHom_prime u.val (Ideal.span {p}) hg.1,hspan] at he

theorem localCorrection_ramified (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : P.val∣Ideal.span {u.val}) (x w z : ℂ) :
    localCorrection η u P x w z=
      idealRowHighLocalFactor η u.val P.val x w z*(1-CubicEisenstein.fullIdealWeight (6*z) P.val) := by
  simp only [localCorrection,idealRowHom_zero_of_dvd u.val P.property (dvd_refl _) ((Ideal.dvd_iff_le.mp hP) (Ideal.subset_span (by simp))),map_zero,mul_zero,zero_mul,sub_zero,mul_one,div_one]
