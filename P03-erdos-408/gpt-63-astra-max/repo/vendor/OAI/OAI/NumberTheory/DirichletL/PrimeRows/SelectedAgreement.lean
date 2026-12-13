module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedCoordinates
public import OAI.NumberTheory.DirichletL.PrimeRows.Agreement
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedActual
public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedRamified

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal)

def continuedCompensatedLocal (hs : Supported P.val)
    (x w z B q : ℂ) : ℂ :=
  ProbeLocal.compensatedReplacement (coordV P.val.absNorm z)
    (coordW P.val.absNorm (idealRowHom u.val P.val) w)
    (coordD P.val.absNorm (idealCoeff η P.val) (idealRowHom u.val P.val) x)
    (continuedMarkedLocal η u P hs x w z) B q

theorem localNormalization_coordinates (x w z : ℂ) :
    localNormalization η u P x w z=
      (1-coordV P.val.absNorm z)*(1-coordW P.val.absNorm (idealRowHom u.val P.val) w)/
        (1-coordD P.val.absNorm (idealCoeff η P.val) (idealRowHom u.val P.val) x) := by
  unfold localNormalization coordV coordW coordD CubicEisenstein.fullIdealWeight
  simp only [P.property.ne_zero,ite_false,Complex.ofReal_natCast]
  simp

end

theorem row_phase_ramified (u : FreeRow) (P : PrimeIdeal) (hP : P.val∣⟮u.val⟯) :
    idealRowHom u.val P.val=0 := by
  exact idealRowHom_zero_of_dvd u.val P.property (dvd_refl _) <| Ideal.dvd_iff_le.mp hP <| Ideal.subset_span <| by simp

variable (η : Character)

section
variable (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)

theorem continuedCompensatedLocal_ramified (hP : P.val∣⟮u.val⟯) (x w z : ℂ) :
    let p := primaryGenerator P.val
    let hp := supported_primeGenerator_prime P hs
    letI : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let hg := supported_prime_data p hp ((span_primaryGenerator_of_supported P.val hs).symm ▸ hs) |>.1
    continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))=
      ramifiedSelected p hp hg (targetMonoid η p) (actualACube η p)
        (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp)
        x w z (multiplicity p u.val) := by
  dsimp only
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported ⟮p⟯ := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have he := ramifiedSelected_eq_replacement p hp hg.1 (targetMonoid η p) (actualACube η p)
    (actualSextic ⟮p⟯ hg.1 <| Ideal.Quotient.mk _ <| unitPart u p hp) x w z <| multiplicity p u.val
  rw [he]
  unfold continuedCompensatedLocal
  rw [row_phase_ramified u P hP]
  simp only [coordW,coordD,zero_mul,mul_zero,star_zero]
  rw [←targetMonoid_primaryGenerator η P.val hs]
  unfold continuedMarkedLocal
  simp only [hspan]
  rfl

section
variable (hn : ¬P.val∣⟮u.val⟯) (x w z : ℂ) (hV : ‖coordV P.val.absNorm z‖<1)
  (hR : ‖coordR P.val.absNorm (actualAPhase η <| primaryGenerator P.val) x z‖<1)
include hn hV hR

theorem continuedMarkedLocal_unramified :
    continuedMarkedLocal η u P hs x w z=
      unramifiedMarked P.val.absNorm (actualAPhase η <| primaryGenerator P.val)
        (idealCoeff η P.val) (idealRowHom u.val P.val) x w z := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported ⟮p⟯ := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hnot : ¬p∣u.val := by
    intro hd
    apply hn
    rw [Ideal.dvd_iff_le,←hspan,Ideal.span_singleton_le_span_singleton]
    exact hd
  have hj := multiplicity_eq_zero_of_not_dvd hnot
  have hb : unitPart u p hp=u.val := by
    have he := unitPart_spec u p hp |>.1
    rw [hj,pow_zero,one_mul] at he
    exact he.symm
  have hu : IsCoprime u.val p := by rw [←hb]; exact unitPart_coprime u p hp
  have hρ := actualSextic_unit_six p u.val hg.1 hg.2 hu
  have hQ0 : (0:ℝ)<Ideal.absNorm ⟮p⟯ :=
    HeckeDyadic.norm_pos ⟨⟮p⟯,Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩
  have hr := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ0 (actualACube η p) x z
  simp only [Complex.ofReal_natCast] at hr
  have hR' : ‖evenRatio (Ideal.absNorm ⟮p⟯) (actualACube η p)
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by
    rw [hr,actualACube_sq,hspan]
    exact hR
  have hv' : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by rw [hspan];exact hV
  have hh := rowClosedMarked_unramified p hp hg.1 hg.2 (targetMonoid η p) (actualACube η p)
    ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) ((Ideal.absNorm ⟮p⟯:ℂ)^(-w))
    (coordV (Ideal.absNorm ⟮p⟯) z) _ hρ hv' hR'
  have hk := coordK_eq_geometric 𝒩 ⟮p⟯ hQ0 (targetMonoid η p) x w
  simp only [Complex.ofReal_natCast] at hk
  have hi : (actualSextic ⟮p⟯ hg.1 <| Ideal.Quotient.mk _ u.val)⁻¹=
      star (actualSextic ⟮p⟯ hg.1 <| Ideal.Quotient.mk _ u.val) :=
    Complex.inv_eq_conj <| Complex.norm_eq_one_of_pow_eq_one hρ <| by decide
  have heta : idealCoeff η P.val=targetMonoid η p :=
    targetMonoid_primaryGenerator η P.val hs |>.symm
  have hphase : idealRowHom u.val P.val=
      actualSextic ⟮p⟯ hg.1 (Ideal.Quotient.mk _ u.val) := by
    conv_lhs => rw [←hspan]
    exact idealRowHom_prime u.val ⟮p⟯ hg.1
  simp only [hspan] at hh hr hk
  unfold continuedMarkedLocal
  change rowClosedMarked p hp hg.1 (targetMonoid η p) (actualACube η p)
    ((P.val.absNorm:ℂ)^(-x)) ((P.val.absNorm:ℂ)^(-w)) (coordV P.val.absNorm z)
    (actualSextic ⟮p⟯ hg.1 <| Ideal.Quotient.mk _ <| unitPart u p hp) (multiplicity p u.val)=_
  rw [hj,hb,hh,hr,←hk,actualACube_sq,heta,hphase]
  simp only [unramifiedMarked,coordD,coordW,div_eq_mul_inv,hi,Complex.ofReal_natCast]
  congr 1; ring

theorem continuedCompensatedLocal_unramified :
    continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))=
      unramifiedSelected P.val.absNorm (actualAPhase η <| primaryGenerator P.val)
        (idealCoeff η P.val) (idealRowHom u.val P.val) x w z := by
  rw [continuedCompensatedLocal,continuedMarkedLocal_unramified η u P hs hn x w z hV hR]
  rfl

end

def finiteLocalCorrection (x w z : ℂ) : ℂ :=
  ProbeLocal.continuedCorrection (coordV P.val.absNorm z)
    (coordW P.val.absNorm (idealRowHom u.val P.val) w)
    (coordD P.val.absNorm (idealCoeff η P.val) (idealRowHom u.val P.val) x)
    <| continuedMarkedLocal η u P hs x w z

theorem continuedCompensatedLocal_eq_difference (x w z B q : ℂ) :
    continuedCompensatedLocal η u P hs x w z B q=
      B*continuedMarkedLocal η u P hs x w z*localNormalization η u P x w z-
        q*finiteLocalCorrection η u P hs x w z := by
  rw [localNormalization_coordinates]
  unfold continuedCompensatedLocal finiteLocalCorrection ProbeLocal.compensatedReplacement ProbeLocal.continuedCorrection
  ring

theorem ramifiedCorrection_eq_marked (x w z : ℂ) :
    ramifiedCorrection η u P hs x w z=
      1+(1-coordV P.val.absNorm z)*continuedMarkedLocal η u P hs x w z := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hg := supported_prime_data p hp (hspan.symm ▸ hs) |>.1
  change ramifiedClosed p hp hg (targetMonoid η p) (actualACube η p)
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp) x w z (multiplicity p u.val)=
    1+(1-coordV P.val.absNorm z)*rowClosedMarked p hp hg (targetMonoid η p) (actualACube η p)
      ((P.val.absNorm:ℂ)^(-x)) ((P.val.absNorm:ℂ)^(-w)) (coordV P.val.absNorm z)
      (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp) (multiplicity p u.val)
  unfold ramifiedClosed
  rw [congrArg Ideal.absNorm hspan]

theorem finiteLocalCorrection_ramified (hP : P.val∣⟮u.val⟯) (x w z : ℂ) :
    finiteLocalCorrection η u P hs x w z=ramifiedCorrection η u P hs x w z := by
  rw [ramifiedCorrection_eq_marked]
  unfold finiteLocalCorrection
  rw [row_phase_ramified u P hP]
  simp only [coordW,coordD,star_zero,mul_zero,zero_mul,ProbeLocal.continuedCorrection,
    sub_zero,mul_one,div_one]

theorem finiteLocalCorrection_unramified (hn : ¬P.val∣⟮u.val⟯) (x w z : ℂ)
    (hV : ‖coordV P.val.absNorm z‖<1)
    (hR : ‖coordR P.val.absNorm (actualAPhase η <| primaryGenerator P.val) x z‖<1) :
    finiteLocalCorrection η u P hs x w z=idealUnramifiedCorrection η u P x w z := by
  rw [finiteLocalCorrection,continuedMarkedLocal_unramified η u P hs hn x w z hV hR]
  rfl

end

theorem initial_marked_geometry (P : PrimeIdeal) (x z : ℂ)
    (hx : 3/2<x.re) (hz : 1/6<z.re) :
    ‖coordV P.val.absNorm z‖<1 ∧
      ‖coordR P.val.absNorm (actualAPhase η <| primaryGenerator P.val) x z‖<1 := by
  have hQ : (1:ℝ)<P.val.absNorm := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1:ℕ)<2) <| SmoothMobiusCorrection.prime_norm_two_le P)
  have hQ0 : (0:ℝ)<P.val.absNorm := by linarith
  constructor
  · rw [coordV_norm _ hQ0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ <| by linarith
  · apply coordR_norm_le _ hQ0 _ x z (actualAPhase_norm_le_one η _) |>.trans_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hQ <| by linarith

variable (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)

theorem finiteLocalCorrection_eq_initial (x w z : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    finiteLocalCorrection η u P hs x w z=localCorrection η u P x w z := by
  by_cases hP : P.val∣⟮u.val⟯
  · rw [finiteLocalCorrection_ramified η u P hs hP]
    exact localCorrection_eq_ramified η u P hs hP x w z hx hw hz |>.symm
  · have hg := initial_marked_geometry η P x z hx hz
    rw [finiteLocalCorrection_unramified η u P hs hP x w z hg.1 hg.2]
    exact localCorrection_unramified_ideal η u P hs (supported_prime_coprime P hs u.val hP)
      x w z hx hw hz |>.symm

theorem continuedCompensatedLocal_eq_initial (x w z B q : ℂ)
    (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    continuedCompensatedLocal η u P hs x w z B q=compensatedLocalCorrection η u P x w z B q := by
  rw [continuedCompensatedLocal_eq_difference,
    continuedMarkedLocal_eq_initial η u P hs x w z hx hw hz,
    finiteLocalCorrection_eq_initial η u P hs x w z hx hw hz]
  unfold compensatedLocalCorrection markedLocalCorrection
  ring

end OAI.SevenEighths.ProbeHighRowFamily
