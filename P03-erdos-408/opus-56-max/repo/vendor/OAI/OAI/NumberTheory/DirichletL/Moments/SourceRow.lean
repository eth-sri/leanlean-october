module

public import OAI.NumberTheory.DirichletL.Moments.HeckeExpansion
public import OAI.NumberTheory.DirichletL.Moments.RowNorm

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSourceRow

open CenteredMomentHeckeExpansion CenteredMomentRowNorm HeckeFamily CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss

local notation "O" => ActualEisensteinCubic.O

section
variable (η : Character) (m A z : O) (t : ℝ)

theorem rowWeight_split (I) :
    rowWeight η m A z t I = rowWeight η m A 1 t I*idealRowHom z I := by
  change idealCoeff η I*idealRowHom (m^6*(A*z)) I * Ideal.absNorm I ^(Complex.I*t) =
    idealCoeff η I*idealRowHom (m^6*(A*1)) I * Ideal.absNorm I ^(Complex.I*t) *idealRowHom z I
  rw [mul_one,← mul_assoc,idealRowHom_argument_mul]
  ring

theorem rowWeight_zero_of_not_supported
    (hmLam : goodLambda ∣ m) (hm2 : 2 ∣ m) (I : Ideal O) (hI : ¬Supported I) :
    rowWeight η m A z t I=0 := by
  by_cases h0 : I=0
  · grind
  let n := idealGenerator I
  have hs := span_idealGenerator I
  have hz := rowTwist_zero_of_not_supported (HeckeRowClosure.elementHom η) m 1 (A*z) n
    hmLam hm2 (hs ▸ hI)
  rw [show rowTwist (HeckeRowClosure.elementHom η) m 1 (A*z) n = idealCoeff η I*idealRowHom (m^6*(A*z)) I by
      change elementCoeff η n*idealRowHom (m^6*1^4*(A*z)) (Ideal.span {n})=_
      rw [one_pow,mul_one,hs,← idealCoeff_span η (idealGenerator_ne_zero I h0),hs]] at hz
  change idealCoeff η I*idealRowHom (m^6*(A*z)) I * Ideal.absNorm I ^(Complex.I*t)=0
  grind

end

def supportedColumns (S : Finset (Ideal O)) : Finset (Ideal O) := S.filter Supported

theorem primary_span_supported (I : Ideal O) (hI : Supported I) : Ideal.span {primaryGenerator I}=I := (primaryGenerator_spec I (by
      simpa only [span_idealGenerator] using (PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff (idealGenerator I)).mpr
            ((supported_span_iff _).mp (by
                rwa [span_idealGenerator])).1)).1

section
variable (S : Finset (Ideal O)) (I : supportedColumns S)

def sourceGenerator : O := primaryGenerator I

theorem sourceGenerator_supported :
    Supported (Ideal.span {sourceGenerator S I}) := by
  have hI := (Finset.mem_filter.mp I.property).2
  rwa [sourceGenerator,primary_span_supported I hI]

end

variable (η : Character) (m A : O)

theorem finite_hecke_sum_eq_rowPolynomial (z) (t)
    (hmLam : goodLambda ∣ m) (hm2 : 2 ∣ m)
    (S) (c : Ideal O → ℂ) :
    ∑ I∈S,c I*rowWeight η m A z t I =
      rowPolynomial Finset.univ (sourceGenerator S)
        (fun I : supportedColumns S => c I*rowWeight η m A 1 t I) z := by
  have he : ∑ I∈S,c I*rowWeight η m A z t I =
      ∑ I∈supportedColumns S,c I*rowWeight η m A z t I := by
    symm
    apply Finset.sum_filter_of_ne
    grind [rowWeight_zero_of_not_supported]
  rw [he,← Finset.sum_coe_sort (supportedColumns S) (fun I => c I*rowWeight η m A z t I)]
  unfold rowPolynomial
  apply Finset.sum_congr rfl
  intro I hI
  rw [sourceGenerator,primary_span_supported I (Finset.mem_filter.mp I.property).2,rowWeight_split]
  ring

variable (t : ℝ)

def finiteHeckeEnergy
    (S) (c : Ideal O → ℂ) (W : 𝓢(ℝ,ℂ)) (K)  :=
  ∑' z : O, (‖∑ I∈S,c I*rowWeight η m A z t I‖^2:ℝ) *
    W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)

theorem finiteHeckeEnergy_eq
    (hmLam : goodLambda ∣ m) (hm2 : 2 ∣ m)
    (S) (c) (W) (K) :
    finiteHeckeEnergy η m A t S c W K =
      rowEnergy Finset.univ (sourceGenerator S)
        (fun I => c I*rowWeight η m A 1 t I) W K := by
  unfold finiteHeckeEnergy rowEnergy
  simp_rw [finite_hecke_sum_eq_rowPolynomial η m A _ t hmLam hm2 S c]
