module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralProduct
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedBin
public import OAI.NumberTheory.DirichletL.PrimeRows.DiskControl
public import OAI.NumberTheory.DirichletL.PrimeRows.FirstContinuation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical HeckeReciprocalGrowth

section
variable (S : Finset (Ideal O)) (hS : SourceExclusions S)

def centralRemainingScalar
    (η) (u) (x w z)  :=
  LFunction (fixedSourcePrincipal S hS.prime) (6*z)*
    HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x*
    continuedCorrection S hS η u x w z

lemma centralRowScalar_split
    (hmax : ∀P∈S,P.IsMaximal) (η) (u) (x w z) :
    centralRowScalar S hS hmax η u x w z=
      star ((calibrationForSet S hmax).residueMonoid u.val)*
        HeckeOrigin.continued (rowCharacter S hS.prime u) w *
      centralRemainingScalar S hS η u x w z := by
  unfold centralRowScalar centralRemainingScalar
  ring

end

theorem centralRemainingScalar_bound (e eps : ℝ)
    (he : 0<e) (he' : e<1/1000) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀(S : Finset (Ideal O)) (hS : SourceExclusions S),FirstTail (4*e) S →
      ∀(η : Character) (u : FreeRow) {ι : Type*} [Fintype ι] (ψ : ι→Character)
      (B a H : ℝ) (i : ℕ),2<B → 51/100≤a → a≤1 → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |x.im|≤H →
      ‖centralRemainingScalar S hS η u x w z‖≤C*
        (Ideal.span {u.val}:Ideal O).absNorm ^eps*
        presentationComplexity ((targetRow η u).excludePrimes S hS.prime) H ^eps := by
  obtain ⟨Ch,hCh,hh⟩ := continuedCorrection_first_subpower eps heps
  obtain ⟨Cr,hCr,hr⟩ := buffered_rectangle_reciprocal_bound e eps he he' heps
  let L : ℝ := HeckeReciprocalBound.bound 2
  have hL : 0≤L := by dsimp [L,HeckeReciprocalBound.bound];positivity
  refine ⟨(L+1)*Cr*Ch,by positivity,?_⟩
  intro S hS hfirst η u ι _ ψ B a H i hB ha ha1 hH hbin x w z hx hw hz hxi
  have hrec := hr _ B a H i hB ha ha1 hH hbin
    (Sum.inl false) x (by linarith) (by linarith) hxi
  simp only [sourceDetectorFamily_denominator] at hrec
  unfold centralRemainingScalar
  rw [norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (show ‖LFunction (fixedSourcePrincipal S hS.prime) (6*z)‖≤L+1 from (HeckeStripActual.LFunction_norm_le _ (by norm_num : (1:ℝ)<2)
        (by simp only [Complex.mul_re];rw [hz];norm_num)).trans (by linarith)) hrec (norm_nonneg _) (by linarith)) (hh _ S hS hfirst η u x w z
              (by rw [hx];linarith) (by rw [hw];linarith) (by rw [hz]) (by rw [hx,hw];linarith)) (norm_nonneg _)
    (mul_nonneg (by linarith) (mul_nonneg hCr.le (Real.rpow_nonneg (by
      unfold presentationComplexity HeckeLogarithmic.complexity;positivity) _)))).trans
  linarith
