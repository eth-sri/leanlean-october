module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferencePaddedEnergy
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferencePrimeGates
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceShift

public section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseMarkedReference

open HeckeFamily HeckeInverseAmplification InverseInitialDetectorSource InverseInitialRawDictionary InverseInitialPhysicalSlots InverseInitialConjugateEnergy InverseInitialEnergyCallerWindow DetectorDictionaryInverseRawInitialGates Filter

local notation "O"=>HeckeFamily.O

theorem deletedSelectedSource_tuple {ι }[Fintype ι](data)
    (M)[NeZero M](H)(W)(V:ι→ℝ→ℂ)
    (U r bW)(b ell)(ζ)(u):
    deletedSelectedSource data M H W V U r 0 0 bW b ell ζ u=
      ∑x:Tuple (fun i=>livePrimes M H (V i) (b i) (U^ ell i)),
        (∏i,star (primeProfile (V i) (U^ ell i) (ζ i) (x i).val)/
          idealCoeff (deletedBase data) (x i).val)*
        originalTotalPolynomial (originalSource U r bW) (∏i,(x i).val)
          (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1) W U r (∑i,ell i) u := by
  rw [sum_tuple_original (fun i=>livePrimes M H (V i) (b i) (U^ ell i))
    (fun x=>(∏i,star (primeProfile (V i) (U^ ell i) (ζ i) (x i))/
      idealCoeff (deletedBase data) (x i))*
      originalTotalPolynomial (originalSource U r bW) (∏i,x i)
        (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1) W U r (∑i,ell i) u)]
  unfold deletedSelectedSource
  apply Finset.sum_congr rfl
  intro x hx
  simp only [star_prod,map_prod,Finset.prod_div_distrib]
  rw [show twistedProfile W 0 0=W by
      funext t
      simp [twistedProfile,HeckeDyadic.shift]]
  rfl
