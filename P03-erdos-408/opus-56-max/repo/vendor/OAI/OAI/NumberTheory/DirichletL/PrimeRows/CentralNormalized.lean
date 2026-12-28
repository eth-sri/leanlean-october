module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralSlots
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralQuotient

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

theorem actual_central_unramified_normalized (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hn : ¬P.val∣Ideal.span {u.val}) (hη : IsCoprime P.val η.modulus)
    (a e : ℝ) (x w z : ℂ) (hQ : (480:ℝ)≤P.val.absNorm)
    (ha : (51/100:ℝ)≤a) (ha1 : a≤1) (he : 0<e) (he1 : e≤1/1000)
    (hx : x.re=a+16*e) (hw : w.re=1-a-6*e) (hz : z.re=17/50) :
    1/2≤‖idealUnramifiedCorrection η u P x w z‖ ∧
    ‖continuedCompensatedLocal η u P hs x w z
        (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w)) /
      idealUnramifiedCorrection η u P x w z+star (idealRowHom u.val P.val)‖≤
        1440*(P.val.absNorm:ℝ)^(-(51/100:ℝ)) := by
  have heta := PrincipalSignalComparison.idealCoeff_norm_one_of_coprime η P.val P.property.ne_zero hη
  have hv := show ‖idealRowHom u.val P.val‖=1 by
      let p := primaryGenerator P.val
      have hp := supported_primeGenerator_prime P hs
      have hspan := span_primaryGenerator_of_supported P.val hs
      let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
      have hg := supported_prime_data p hp (hspan.symm ▸ hs)
      rw [show idealRowHom u.val P.val=actualSextic (Ideal.span {p}) hg.1 (Ideal.Quotient.mk _ u.val) by rw [←hspan,idealRowHom_prime u.val (Ideal.span {p}) hg.1]]
      exact Complex.norm_eq_one_of_pow_eq_one (actualSextic_unit_six p u.val hg.1 hg.2 ((hp.irreducible.coprime_iff_not_dvd.mpr (by
              intro hd
              apply hn
              rwa [Ideal.dvd_iff_le,←hspan,Ideal.span_singleton_le_span_singleton])).symm)) (by decide)
  have hA := actualAPhase_norm_le_one η (primaryGenerator P.val)
  constructor
  · exact unramifiedClosed_central_lower _ a e _ _ _ x w z hQ ha ha1 he he1 hA heta.le hv.le hx hw hz
  · have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
    rw [continuedCompensatedLocal_unramified η u P hs hn x w z (show ‖coordV P.val.absNorm z‖<1 by
        rw [coordV_norm _ hQ0]
        exact (rpow_le_half _ _ (by linarith) (by linarith)).trans_lt (by norm_num)) (show ‖coordR P.val.absNorm (actualAPhase η (primaryGenerator P.val)) x z‖<1 from (coordR_norm_le _ hQ0 _ x z hA).trans_lt
          ((rpow_le_half _ _ (by linarith) (by grind)).trans_lt (by norm_num)))]
    exact unramifiedSelected_central_quotient _ a e _ _ _ x w z hQ ha ha1 he he1 hA heta hv hx hw hz
