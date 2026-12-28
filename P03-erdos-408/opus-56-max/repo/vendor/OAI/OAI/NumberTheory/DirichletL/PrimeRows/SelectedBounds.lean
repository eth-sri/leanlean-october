module

public import OAI.NumberTheory.DirichletL.PrimeRows.SelectedUnramified
public import OAI.NumberTheory.DirichletL.Detector.SelectedPrimeSums

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

local notation "O" => HeckeFamily.O

lemma continuedCompensatedLocal_ramified_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hP : P.val∣Ideal.span {u.val}) (hQ : (4:ℝ)≤P.val.absNorm)
    (x w z : ℂ) (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤
        385*(P.val.absNorm:ℝ)^ max (1-w.re) 0 := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : Ideal.span {p}=P.val := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}:Ideal O).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported (Ideal.span {p}) := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  rw [continuedCompensatedLocal_ramified η u P hs hP x w z]
  simpa only [hspan] using ramifiedSelected_bound p hp hg.1 hg.2 _ _ _ x w z
        (hspan.symm ▸ hQ) (targetMonoid_norm_le_one η p) (by
            have h := actualAPhase_norm_le_one η p
            rw [←actualACube_sq,norm_pow] at h
            nlinarith)
        (actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 (unitPart_coprime u p hp)) hx hw hz
        (multiplicity p u.val) (multiplicity_lt_six u p hp)

lemma continuedCompensatedLocal_unramified_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hP : ¬P.val∣Ideal.span {u.val}) (hQ : (4:ℝ)≤P.val.absNorm)
    (x w z : ℂ) (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤961 := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan : Ideal.span {p}=P.val := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}:Ideal O).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported (Ideal.span {p}) := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hnot : ¬p∣u.val := by
    intro hd
    apply hP
    rw [Ideal.dvd_iff_le,←hspan,Ideal.span_singleton_le_span_singleton]
    exact hd
  have hu : IsCoprime u.val p := (hp.irreducible.coprime_iff_not_dvd.mpr hnot).symm
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  have hV : ‖coordV P.val.absNorm z‖<1 := by
    exact (first_region_V_half _ hQ z hz).trans_lt (by norm_num)
  have hR : ‖coordR P.val.absNorm (actualAPhase η p) x z‖<1 := by
    apply (coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η p)).trans_lt
    exact (rpow_le_half _ _ hQ (by linarith)).trans_lt (by norm_num)
  rw [continuedCompensatedLocal_unramified η u P hs hP x w z hV hR]
  have hb := show ‖actualUnramifiedSelected η p u.val hg.1 x w z‖≤961 by
      have hQ := (hspan.symm ▸ hQ)
      have hv := Complex.norm_eq_one_of_pow_eq_one (ProbePhysical.actualSextic_unit_six p u.val hg.1 hg.2 hu) (by decide)
      unfold actualUnramifiedSelected
      rcases show HeckeFamily.elementCoeff η p=0 ∨ ‖HeckeFamily.elementCoeff η p‖=1 by
          by_cases h : HeckeFamily.elementCoeff η p=0
          · exact Or.inl h
          · right
            let : Finite (O ⧸ η.modulus) := Ring.HasFiniteQuotients.finiteQuotient η.modulus_ne_bot
            let : Fintype (O ⧸ η.modulus) := Fintype.ofFinite _
            have hu := η.residue.apply_ne_zero_iff.mp h
            obtain ⟨u.val,hu⟩ := hu
            change ‖η.residue (Ideal.Quotient.mk η.modulus p)‖=1
            rw [←hu]
            exact FiniteRayExpansion.norm_char_unit η.residue u.val with heta|heta
      · rw [heta,show actualAPhase η p=0 by simp [actualAPhase,heta]]
        exact (unramifiedSelected_zero_bound _ _ x w z hQ hv.le hw hz).trans (by norm_num)
      · exact unramifiedSelected_bound _ _ _ _ x w z hQ (actualAPhase_norm_le_one η p) heta hv hx hw hz
  have he : idealCoeff η P.val=elementCoeff η p := by rw [←hspan,idealCoeff_span η hp.ne_zero]
  have hv : idealRowHom u.val P.val=actualSextic (Ideal.span {p}) hg.1 (Ideal.Quotient.mk _ u.val) := by
    rw [←hspan,idealRowHom_prime u.val (Ideal.span {p}) hg.1]
  simpa only [actualUnramifiedSelected,hspan,he,hv] using hb

lemma continuedCompensatedLocal_bound (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hQ : (4:ℝ)≤P.val.absNorm)
    (x w z : ℂ) (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤
        961* if P.val∣Ideal.span {u.val} then (P.val.absNorm:ℝ)^ max (1-w.re) 0 else 1 := by
  by_cases hp : P.val∣Ideal.span {u.val}
  · rw [ite_eq_left hp]
    apply (continuedCompensatedLocal_ramified_bound η u P hs hp hQ x w z hx hw hz).trans
    gcongr
    norm_num
  · simpa only [ite_eq_right hp,mul_one] using continuedCompensatedLocal_unramified_bound η u P hs hp hQ x w z hx hw hz
