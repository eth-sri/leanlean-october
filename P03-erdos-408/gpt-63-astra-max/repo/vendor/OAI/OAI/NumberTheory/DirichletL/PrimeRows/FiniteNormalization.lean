module

public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedLocal
public import OAI.NumberTheory.DirichletL.PrimeRows.Euler

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily ProbePhysical

section
variable (S : HeckeIdeals)

def markExclusions (T : Finset PrimeIdeal) : HeckeIdeals :=
  S∪T.image Subtype.val

theorem markExclusions_prime (hS : ∀P∈S,Prime P)
    (T : Finset PrimeIdeal) : ∀P∈markExclusions S T,Prime P := by
  intro P hP
  rcases Finset.mem_union.mp hP with hP|hP
  · exact hS P hP
  grind

@[simp] theorem mem_markExclusions (T : Finset PrimeIdeal) (P : PrimeIdeal) :
    P.val∈markExclusions S T ↔ P.val∈S ∨ P∈T := by
  simp only [markExclusions,Finset.mem_union,Finset.mem_image]
  constructor
  · grind
  grind

end
open scoped ComplexConjugate
open HeckeInverseAmplification CanonicalRowCompletion

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ)

def localNormalization : ℂ :=
  (1-CubicEisenstein.fullIdealWeight (6*z) P.val)*
    (1-idealRowHom u.val P.val*CubicEisenstein.fullIdealWeight w P.val)/
    (1-idealCoeff η P.val*starRingEnd ℂ (idealRowHom u.val P.val)*CubicEisenstein.fullIdealWeight x P.val)

def markedLocalCorrection : ℂ :=
  idealRowMarkedLocalFactor η u.val P x w z*localNormalization η u P x w z

theorem localCorrection_eq_normalization :
    localCorrection η u P x w z=idealRowHighLocalFactor η u.val P.val x w z*
      localNormalization η u P x w z := by
  unfold localCorrection localNormalization
  ring

end

variable (S : HeckeIdeals)

lemma lift_outside_hasProd (f : PrimeIdeal→ℂ) (a : ℂ)
    (h : HasProd (fun P : {P : PrimeIdeal // P.val∉S}=>f P.val) a) :
    HasProd (fun P : PrimeIdeal=>if P.val∈S then 1 else f P) a := by
  convert (hasProd_subtype_iff_mulIndicator (s:={P : PrimeIdeal | P.val∉S}) (f:=f) |>.mp h) using 1
  funext P
  simp only [Set.mulIndicator,Set.mem_ofPred_eq]
  split_ifs <;> simp_all

variable (hS : ∀P∈S,Prime P)

section
variable (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (η : Character) (u : FreeRow)
  (x w z : ℂ)

include hbad in
theorem localNormalization_hasProd
    (hx : 1<x.re) (hw : 1<w.re) (hz : 1<(6*z).re) :
    HasProd (fun P : PrimeIdeal=>if P.val∈S then 1 else localNormalization η u P x w z)
      <| (LFunction (fixedSourcePrincipal S hS) <| 6*z)⁻¹*
        (LFunction (rowCharacter S hS u) w)⁻¹*LFunction (targetRow η u |>.excludePrimes S hS) x := by
  apply lift_outside_hasProd
  have hZ := fixedSourcePrincipal_hasProd S hS (6*z) hz |>.inv₀
    <| LFunction_ne_zero_of_one_lt_re (fixedSourcePrincipal S hS) hz
  have hW := rowCharacter_hasProd S hS hbad u w hw |>.inv₀
    <| LFunction_ne_zero_of_one_lt_re (rowCharacter S hS u) hw
  simpa only [localNormalization,inv_inv,div_eq_mul_inv] using hZ.mul hW |>.mul <| targetRow_hasProd S hS hbad η u x hx

def globalNormalization : ℂ :=
  (LFunction (fixedSourcePrincipal S hS) <| 6*z)⁻¹*
    (LFunction (rowCharacter S hS u) w)⁻¹*LFunction (targetRow η u |>.excludePrimes S hS) x

end

variable (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (T : Finset PrimeIdeal)
  (hT : ∀P∈T,P.val∉S) (η : Character) (u : FreeRow) (x w z : ℂ)
include hbad hT

theorem globalNormalization_finite_split
    (hx : 1<x.re) (hw : 1<w.re) (hz : 1<(6*z).re) :
    globalNormalization S hS η u x w z=
      globalNormalization (markExclusions S T) (markExclusions_prime S hS T) η u x w z*
        ∏P∈T,localNormalization η u P x w z := by
  have hleft := localNormalization_hasProd S hS hbad η u x w z hx hw hz
  have hbase := localNormalization_hasProd (markExclusions S T) (markExclusions_prime S hS T)
    (hbad.trans Finset.subset_union_left) η u x w z hx hw hz
  let R := fun P : PrimeIdeal=>if P∈T then localNormalization η u P x w z else 1
  have hR : HasProd R <| ∏P∈T,localNormalization η u P x w z := by
    simpa only [R,Finset.prod_ite_mem,Finset.inter_self] using (hasProd_prod_of_ne_finset_one (s:=T) (f:=R)
      (L:=SummationFilter.unconditional PrimeIdeal) fun P hP=>ite_eq_right hP)
  apply hleft.unique
  convert hbase.mul hR using 1
  · funext P
    by_cases hP : P∈T
    · simp only [ite_eq_right <| hT P hP,mem_markExclusions,hP,or_true,ite_true,R,ite_eq_left hP,one_mul]
    · simp only [mem_markExclusions,hP,or_false,R,ite_eq_right hP,mul_one]
  · rfl

theorem finite_replacement_normalized
    (g : PrimeIdeal→ℂ) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    (markedIdealHighSeries (markExclusions S T) 1 η u.val x w z*∏P∈T,g P)*
      globalNormalization S hS η u x w z=
      globalCorrection (markExclusions S T) η u x w z*
        ∏P∈T,g P*localNormalization η u P x w z := by
  rw [globalNormalization_finite_split S hS hbad T hT η u x w z (by linarith) (by linarith) <| by norm_num [Complex.mul_re];linarith,
    globalCorrection,(localCorrection_hasProd (markExclusions S T) (markExclusions_prime S hS T)
      (hbad.trans Finset.subset_union_left) η u x w z hx hw hz).tprod_eq,
    Finset.prod_mul_distrib,globalNormalization]
  ring

end OAI.SevenEighths.ProbeHighRowFamily
