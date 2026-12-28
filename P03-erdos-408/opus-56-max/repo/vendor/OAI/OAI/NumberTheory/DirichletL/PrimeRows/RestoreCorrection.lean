module

public import OAI.NumberTheory.DirichletL.PrimeRows.FirstProduct
public import OAI.NumberTheory.DirichletL.PrimeRows.Agreement
public import OAI.NumberTheory.DirichletL.PrimeRows.MarkedExclusions

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalQuadraticSieve

local notation "O" => HeckeFamily.O

def supportedCorrection (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  if hs : Supported P.val then
    if P.val∣Ideal.span {u.val} then ramifiedCorrection η u P hs x w z
    else idealUnramifiedCorrection η u P x w z
  else 1

def excludedCorrection (S : Finset (Ideal O)) (η : Character) (u : FreeRow)
    (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  if P.val∈S then 1 else supportedCorrection η u P x w z

theorem continuedCorrection_first_hasProd (eps : ℝ) (S : Finset (Ideal O))
    (hS : SourceExclusions S) (htail : FirstTail eps S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hw : -(1/100:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    HasProd (fun P : PrimeIdeal=>excludedCorrection S η u P x w z)
      (continuedCorrection S hS η u x w z) := (Subtype.val_injective.hasProd_iff (fun P hP=>by
    simp [excludedCorrection,show P.val∈S by
        by_contra hn
        exact hP ⟨⟨P,hn⟩,rfl⟩])).mp (by
        convert (ramifiedFactor_hasProd S hS η u x w z).mul
              (unramifiedProduct_first_multipliable eps S htail η u x w z hx hz hw hxw).hasProd using 1
        · funext P
          simp only [excludedCorrection,ite_eq_right P.property,supportedCorrection,dite_eq_left (outside_prime_supported S hS.bad P.val P.property),
            ramifiedFactor,unramifiedFactor]
          grind
        · rfl)

theorem continuedCorrection_restore (eps : ℝ) (S : Finset (Ideal O))
    (hS : SourceExclusions S) (htail : FirstTail eps S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (x w z : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hz : (17/50:ℝ)≤z.re)
    (hw : -(1/100:ℝ)≤w.re) (hxw : 1+eps≤x.re+w.re) :
    continuedCorrection S hS η u x w z=
      continuedCorrection (markExclusions S T) (markedSourceExclusions S hS T) η u x w z*
        ∏P∈T,supportedCorrection η u P x w z := by
  apply (continuedCorrection_first_hasProd eps S hS htail η u x w z hx hz hw hxw).unique
  convert (continuedCorrection_first_hasProd eps (markExclusions S T)
        (markedSourceExclusions S hS T) (marked_firstTail eps S htail T)
        η u x w z hx hz hw hxw).mul (by
      simpa  using hasProd_prod_of_ne_finset_one (s:=T)
            (f:=fun P=>if P∈T then supportedCorrection η u P x w z else 1)
            (L:=SummationFilter.unconditional PrimeIdeal) (fun P hP=>ite_eq_right hP)) using 1
  funext P
  simp only [excludedCorrection,mem_markExclusions]
  grind
