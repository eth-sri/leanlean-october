module

public import OAI.NumberTheory.DirichletL.PrimeRows.Ideal
public import OAI.NumberTheory.DirichletL.Detector.HighRowsHolomorphic
public import OAI.NumberTheory.DirichletL.Hecke.DeletionReciprocal

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow
open CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)

def ramifiedCorrection (x w z : ℂ) : ℂ :=
  let p := primaryGenerator P.val
  let hp := supported_primeGenerator_prime P hs
  letI : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let hsp : Supported ⟮p⟯ := (span_primaryGenerator_of_supported P.val hs).symm ▸ hs
  let hg := supported_prime_data p hp hsp |>.1
  ramifiedClosed p hp hg (targetMonoid η p) (actualACube η p)
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ <| unitPart u p hp)
    x w z (multiplicity p u.val)

theorem localCorrection_eq_ramified (hPu : P.val∣⟮u.val⟯)
    (x w z : ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    localCorrection η u P x w z=ramifiedCorrection η u P hs x w z := by
  let p := primaryGenerator P.val
  have hp : Prime p := supported_primeGenerator_prime P hs
  have hspan : ⟮p⟯=P.val := span_primaryGenerator_of_supported P.val hs
  let : (⟮p⟯:HeckeIdeal).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  have hsp : Supported ⟮p⟯ := hspan.symm ▸ hs
  have hg := supported_prime_data p hp hsp
  have hprimary := primaryGenerator_spec P.val (supported_primaryGenerator_ne_zero P.val hs) |>.2
  have hdiv : p∣u.val := Ideal.span_singleton_le_span_singleton.mp
    <| by rw [hspan]; exact Ideal.dvd_iff_le.mp hPu
  have hj0 : multiplicity p u.val≠0 := ne_of_gt <| multiplicity_pos_of_dvd hdiv
    <| FiniteMultiplicity.of_prime_left hp u.property.1
  have hρ := actualSextic_unit_six p (unitPart u p hp) hg.1 hg.2 <| unitPart_coprime u p hp
  have hgeom := row_initial_geometric η p hp hg.1 hg.2 (unitPart u p hp)
    (unitPart_coprime u p hp) x w z hx hw hz
  dsimp only at hgeom
  have hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) (actualACube η p)
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) <| coordV (Ideal.absNorm ⟮p⟯) z‖<1 := by
    have hpos : (0 : ℝ)<Ideal.absNorm ⟮p⟯ :=
      HeckeDyadic.norm_pos ⟨⟮p⟯,Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero⟩
    have he := evenRatio_eq_coordR _ hpos (actualACube η p) x z
    simp only [Complex.ofReal_natCast] at he
    rw [he]
    exact hgeom.2.1
  rw [localCorrection_ramified η u P hPu,←hspan,
    idealRowHighLocalFactor_canonical η u p hp hg.1 hg.2 hprimary hsp]
  have he := sourceRowSeries_ramified p hp hg.1 hg.2 (targetMonoid η p) (actualACube η p) _ x w z hρ hgeom.1 hR
    hgeom.2.2.1 (multiplicity p u.val) hj0 <| multiplicity_lt_six u p hp
  have hP0 : (⟮p⟯:HeckeIdeal)≠0 := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  convert he using 1
  · simp only [sourceRowSeries,CubicEisenstein.fullIdealWeight,
      hP0,ite_false,Complex.ofReal_natCast,coordV]
    rw [show -(6*z)=(-6 : ℂ)*z by ring]
  · rfl

end

def ramifiedPrimes (S : HeckeIdeals) (u : FreeRow) : Finset PrimeIdeal :=
  SmoothMobiusCorrection.primeSet ⟮u.val⟯ |>.filter fun P => P.val∉S

def unramifiedFactor (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  if P.val∣⟮u.val⟯ then 1 else idealUnramifiedCorrection η u P x w z

def unramifiedProduct (S : HeckeIdeals) (η : Character) (u : FreeRow) (x w z : ℂ) : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val∉S},unramifiedFactor η u P.val x w z

theorem unramifiedFactor_defect (η : Character) (u : FreeRow) (P : PrimeIdeal)
    (hP : 4≤P.val.absNorm) (x w z : ℂ)
    (hx : (7/8 : ℝ)≤x.re) (hw : (9/10 : ℝ)≤w.re) (hz : (4/25 : ℝ)≤z.re) :
    ‖unramifiedFactor η u P x w z-1‖≤globalPrimeDefectBound P := by
  unfold unramifiedFactor
  split_ifs
  · simpa using globalPrimeDefectBound_nonneg P
  · apply unramifiedClosed_open_region_bound
    · exact_mod_cast hP
    · exact actualAPhase_norm_le_one η _
    · exact idealCoeff_norm_le_one η _
    · exact idealRowHom_norm u.val _
    · exact hx
    · exact hw
    · exact hz

theorem unramifiedProduct_multipliable (S : HeckeIdeals) (hS : CorrectionTail S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (7/8 : ℝ)≤x.re) (hw : (9/10 : ℝ)≤w.re) (hz : (4/25 : ℝ)≤z.re) :
    Multipliable fun P : {P : PrimeIdeal // P.val∉S} =>unramifiedFactor η u P.val x w z := by
  let F := fun P : {P : PrimeIdeal // P.val∉S} => unramifiedFactor η u P.val x w z
  let B := fun P : {P : PrimeIdeal // P.val∉S} => globalPrimeDefectBound P.val
  have hB (P) : ‖F P-1‖≤B P :=
    unramifiedFactor_defect η u P.val (hS.norm_four P.val P.property) x w z hx hw hz
  refine ⟨Complex.exp (∑' P,Complex.log (F P)),?_⟩
  apply (log_summable_of_defect F B hS.summable hB hS.half |>.of_norm.hasSum.cexp).congr
  intro T
  apply Finset.prod_congr rfl
  intro P hP
  exact Complex.exp_log <| factor_ne_zero_of_defect _ <| hB P |>.trans <| hS.half P

lemma actualACube_norm_le (η : Character) (p : HeckeO) : ‖actualACube η p‖≤1 := by
  have h := actualAPhase_norm_le_one η p
  rw [←actualACube_sq,norm_pow] at h
  nlinarith [norm_nonneg (actualACube η p)]

variable (S : HeckeIdeals) (hS : SourceExclusions S) (η : Character) (u : FreeRow)
  (x w z : ℂ)

def ramifiedProduct : ℂ :=
  ∏ P∈ramifiedPrimes S u |>.attach,ramifiedCorrection η u P.val
    (outside_prime_supported S hS.bad P.val (Finset.mem_filter.mp P.property).2) x w z

def continuedCorrection : ℂ :=
  ramifiedProduct S hS η u x w z*unramifiedProduct S η u x w z

end OAI.SevenEighths.ProbeHighRowFamily
