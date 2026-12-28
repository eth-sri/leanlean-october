module

public import OAI.NumberTheory.DirichletL.PrimeRows.Ideal
public import OAI.NumberTheory.DirichletL.Detector.HighRowsRamified
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

local notation "O" => HeckeFamily.O

def ramifiedCorrection (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)
    (x w z : ℂ) : ℂ :=
  let p := primaryGenerator P.val
  let hp := supported_primeGenerator_prime P hs
  letI : (Ideal.span {p}:Ideal O).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let hsp : Supported (Ideal.span {p}) := (span_primaryGenerator_of_supported P.val hs).symm ▸ hs
  let hg := (supported_prime_data p hp hsp).1
  ramifiedClosed p hp hg (targetMonoid η p) (actualACube η p)
    (actualSextic (Ideal.span {p}) hg (Ideal.Quotient.mk _ (unitPart u p hp)))
    x w z (multiplicity p u.val)

theorem localCorrection_eq_ramified (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hs : Supported P.val) (hPu : P.val∣Ideal.span {u.val})
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    localCorrection η u P x w z=ramifiedCorrection η u P hs x w z := by
  let p := primaryGenerator P.val
  have hp := supported_primeGenerator_prime P hs
  have hspan := span_primaryGenerator_of_supported P.val hs
  let : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hgeom := row_initial_geometric η p hp hg.1 hg.2 (unitPart u p hp)
    (unitPart_coprime u p hp) x w z hx hw hz
  rw [localCorrection_ramified η u P hPu,←hspan,
    idealRowHighLocalFactor_canonical η u p hp hg.1 hg.2 ((primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs)).2) hsp]
  have he := show sourceRowSeries p hp hg.1 (targetMonoid η p) (actualACube η p) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) ⋯) ((Ideal.Quotient.mk (Ideal.span {p})) (OAI.SevenEighths.ProbeHighRowFamily.unitPart u p hp))) x w z (multiplicity p u.val)*(1-coordV (Ideal.absNorm (Ideal.span {p})) z)= ramifiedClosed p hp hg.1 (targetMonoid η p) (actualACube η p) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) ⋯) ((Ideal.Quotient.mk (Ideal.span {p})) (OAI.SevenEighths.ProbeHighRowFamily.unitPart u p hp))) x w z (multiplicity p u.val) by
      have hV := hgeom.1
      rw [sourceRowSeries_eq_closed p hp hg.1 hg.2 (targetMonoid η p) (actualACube η p) ((OAI.CompletedGauss.actualSextic (Ideal.span {p}) ⋯) ((Ideal.Quotient.mk (Ideal.span {p})) (OAI.SevenEighths.ProbeHighRowFamily.unitPart u p hp))) x w z (actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 (unitPart_coprime u p hp)) hV (by
            have he := evenRatio_eq_coordR _ (show (0 : ℝ)<Ideal.absNorm (Ideal.span {p}) from HeckeDyadic.norm_pos ⟨Ideal.span {p},Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩) (actualACube η p) x z
            simp only [Complex.ofReal_natCast] at he
            grind) hgeom.2.2.1 (multiplicity p u.val) (multiplicity_lt_six u p hp),ite_eq_right (ne_of_gt (multiplicity_pos_of_dvd (Ideal.span_singleton_le_span_singleton.mp
              (by rw [hspan]; exact Ideal.dvd_iff_le.mp hPu))
              (FiniteMultiplicity.of_prime_left hp u.property.1))),add_zero]
      unfold ramifiedClosed
      have hn := one_sub_ne_zero_of_norm_lt_one _ hV
      field_simp
  have hP0 : Ideal.span {p} ≠0 := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  convert he using 1
  · simp only [sourceRowSeries,CubicEisenstein.fullIdealWeight,
      hP0,ite_false,Complex.ofReal_natCast,coordV]
    grind
  · rfl

def ramifiedPrimes (S : Finset (Ideal O)) (u : FreeRow) : Finset PrimeIdeal :=
  (SmoothMobiusCorrection.primeSet (Ideal.span {u.val})).filter (fun P => P.val∉S)
