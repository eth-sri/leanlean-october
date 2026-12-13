module

public import OAI.NumberTheory.DirichletL.PrimeRows.Euler
public import OAI.NumberTheory.DirichletL.Detector.HighRowsRegion
public import OAI.NumberTheory.DirichletL.Detector.SourceExclusions

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow CanonicalRowCompletion
open CompletedGauss ConcretePrimeRowBridge

section
variable (η : Character) (u : FreeRow) (p : HeckeO) (hp : Prime p)
  [(⟮p⟯:HeckeIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)

theorem localCorrection_coordinates (x w z : ℂ) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    let rho := actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ u.val
    localCorrection η u ⟨⟮p⟯,Ideal.prime_span_singleton_iff.mpr hp⟩ x w z=
      idealRowHighLocalFactor η u.val ⟮p⟯ x w z *
        (1-coordV Q z)*(1-coordW Q rho w)/(1-coordD Q (targetMonoid η p) rho x) := by
  dsimp only
  have hP0 : (⟮p⟯:HeckeIdeal)≠0 := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  unfold localCorrection coordV coordW coordD
  simp only [CubicEisenstein.fullIdealWeight,hP0,ite_false,Complex.ofReal_natCast]
  rw [idealCoeff_span η hp.ne_zero,idealRowHom_prime u.val ⟮p⟯ hg]
  rw [show -(6*z)=(-6 : ℂ)*z by ring]
  rfl

theorem localCorrection_unramified
    (hc : ringChar (HeckeO ⧸ ⟮p⟯)≠2) (hprimary : goodLambda^2∣p-1)
    (hs : CanonicalQuadraticSieve.Supported ⟮p⟯) (hu : IsCoprime u.val p)
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    localCorrection η u ⟨⟮p⟯,Ideal.prime_span_singleton_iff.mpr hp⟩ x w z=
      actualUnramifiedClosed η p u.val hg x w z := by
  rw [localCorrection_coordinates η u p hp hg,
    idealRowHighLocalFactor_unramified η p hp hg hc hprimary hs u.val hu x w z hx hw hz]
  have hgeom := row_initial_geometric η p hp hg hc u.val hu x w z hx hw hz
  dsimp only at hgeom
  have hV := one_sub_ne_zero_of_norm_lt_one _ hgeom.1
  have hW := one_sub_ne_zero_of_norm_lt_one _ hgeom.2.2.1
  have hD := one_sub_ne_zero_of_norm_lt_one _ hgeom.2.2.2
  unfold actualUnramifiedClosed
  change _=unramifiedClosed _ _ (targetMonoid η p) _ x w z
  field_simp

end
open CanonicalQuadraticSieve

variable (η : Character) (u : FreeRow) (P : PrimeIdeal)

def idealUnramifiedCorrection (x w z : ℂ) : ℂ :=
  unramifiedClosed P.val.absNorm (actualAPhase η <| primaryGenerator P.val)
    (idealCoeff η P.val) (idealRowHom u.val P.val) x w z

theorem localCorrection_unramified_ideal
    (hs : Supported P.val) (hcop : IsCoprime P.val ⟮u.val⟯)
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    localCorrection η u P x w z=idealUnramifiedCorrection η u P x w z := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hprimary := primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs) |>.2
  have he := localCorrection_unramified η u p hp hg.1 hg.2 hprimary hsp (Ideal.isCoprime_span_singleton_iff p u.val |>.mp
    <| by rw [hspan]; exact hcop).symm x w z hx hw hz
  have hP : (⟨⟮p⟯,Ideal.prime_span_singleton_iff.mpr hp⟩ : PrimeIdeal)=P := Subtype.ext hspan
  rw [hP] at he
  unfold actualUnramifiedClosed at he
  rw [←idealCoeff_span η hp.ne_zero,←idealRowHom_prime u.val ⟮p⟯ hg.1,hspan] at he
  exact he

theorem localCorrection_ramified (hP : P.val∣⟮u.val⟯) (x w z : ℂ) :
    localCorrection η u P x w z=
      idealRowHighLocalFactor η u.val P.val x w z*(1-CubicEisenstein.fullIdealWeight (6*z) P.val) := by
  have hu : u.val∈P.val := Ideal.dvd_iff_le.mp hP <| Ideal.subset_span <| by simp
  simp only [localCorrection,idealRowHom_zero_of_dvd u.val P.property (dvd_refl _) hu,map_zero,mul_zero,zero_mul,sub_zero,mul_one,div_one]

end OAI.SevenEighths.ProbeHighRowFamily
