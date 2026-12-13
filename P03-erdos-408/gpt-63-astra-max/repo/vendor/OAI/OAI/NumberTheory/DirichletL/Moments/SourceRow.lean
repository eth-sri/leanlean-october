module

public import OAI.NumberTheory.DirichletL.Moments.DivisorEnergy
public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceRow
open scoped Classical SchwartzMap
open CenteredMomentHeckeExpansion CenteredMomentRowNorm HeckeFamily CanonicalRowCompletion
open CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss

section
variable (η : Character) (m A z : Eis) (t : ℝ)

theorem rowWeight_split (I : EisIdeal) :
    rowWeight η m A z t I = rowWeight η m A 1 t I*idealRowHom z I := by
  change idealCoeff η I*idealRowHom (m^6*(A*z)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t) =
    idealCoeff η I*idealRowHom (m^6*(A*1)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)*idealRowHom z I
  rw [mul_one,← mul_assoc,idealRowHom_argument_mul]
  ring

theorem rowWeight_zero_of_not_supported
    (hmLam : goodLambda ∣ m) (hm2 : (2:Eis) ∣ m) (I : EisIdeal) (hI : ¬Supported I) :
    rowWeight η m A z t I=0 := by
  by_cases h0 : I=0
  · rw [h0,map_zero]
  let n := idealGenerator I
  have hn := idealGenerator_ne_zero I h0
  have hs := span_idealGenerator I
  have hz := rowTwist_zero_of_not_supported (HeckeRowClosure.elementHom η) m 1 (A*z) n
    hmLam hm2 <| hs ▸ hI
  have he : rowTwist (HeckeRowClosure.elementHom η) m 1 (A*z) n =
      idealCoeff η I*idealRowHom (m^6*(A*z)) I := by
    change elementCoeff η n*idealRowHom (m^6*1^4*(A*z)) ⟮n⟯=_
    rw [one_pow,mul_one,hs,← idealCoeff_span η hn,hs]
  rw [he] at hz
  change idealCoeff η I*idealRowHom (m^6*(A*z)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=0
  rw [hz,zero_mul]

end

def supportedColumns (S : EisIdeals) : EisIdeals := S.filter Supported

theorem primary_span_supported (I : EisIdeal) (hI : Supported I) : ⟮primaryGenerator I⟯=I := by
  have hn : primaryGenerator I ≠ 0 := by
    have hg := PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff (idealGenerator I) |>.mpr
      (supported_span_iff _ |>.mp <| by rw [span_idealGenerator]; exact hI).1
    simpa only [span_idealGenerator] using hg
  exact primaryGenerator_spec I hn |>.1

section
variable (S : EisIdeals) (I : supportedColumns S)

def sourceGenerator : Eis := primaryGenerator I

theorem sourceGenerator_supported :
    Supported ⟮sourceGenerator S I⟯ := by
  have hI := Finset.mem_filter.mp I.property |>.2
  rw [sourceGenerator,primary_span_supported I hI]
  exact hI

end

variable (η : Character)

theorem finite_hecke_sum_eq_rowPolynomial (m A z : Eis) (t : ℝ)
    (hmLam : goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
    (S : EisIdeals) (c : EisIdeal → ℂ) :
    (∑ I∈S,c I*rowWeight η m A z t I) =
      rowPolynomial Finset.univ (sourceGenerator S)
        (fun I : supportedColumns S => c I*rowWeight η m A 1 t I) z := by
  rw [show (∑ I∈S,c I*rowWeight η m A z t I) =
      ∑ I∈supportedColumns S,c I*rowWeight η m A z t I by
    symm
    apply Finset.sum_filter_of_ne
    intro I hI hn
    by_contra hs
    exact hn <| by rw [rowWeight_zero_of_not_supported η m A z t hmLam hm2 I hs,mul_zero],← Finset.sum_coe_sort (supportedColumns S) fun I => c I*rowWeight η m A z t I]
  unfold rowPolynomial
  apply Finset.sum_congr rfl
  intro I hI
  rw [sourceGenerator,primary_span_supported I (Finset.mem_filter.mp I.property).2,rowWeight_split]
  ring

variable (m A : Eis) (t : ℝ) (hmLam : goodLambda ∣ m) (hm2 : (2:Eis) ∣ m) (S : EisIdeals)
  (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ)

def finiteHeckeEnergy : ℂ :=
  ∑' z : Eis,((‖∑ I∈S,c I*rowWeight η m A z t I‖^2:ℝ):ℂ)*
    W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)

include hmLam hm2 in
theorem finiteHeckeEnergy_eq :
    finiteHeckeEnergy η m A t S c W K =
      rowEnergy Finset.univ (sourceGenerator S)
        (fun I : supportedColumns S => c I*rowWeight η m A 1 t I) W K := by
  unfold finiteHeckeEnergy rowEnergy
  simp_rw [finite_hecke_sum_eq_rowPolynomial η m A _ t hmLam hm2 S c]

end OAI.SevenEighths.CenteredMomentSourceRow
