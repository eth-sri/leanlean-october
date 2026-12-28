module

public import OAI.NumberTheory.DirichletL.Moments.Initial
public import OAI.NumberTheory.DirichletL.Moments.Cauchy

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentRowNorm

open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentFourier CenteredMomentSupportedCorrelation CenteredMomentCommonSupport

local notation "O" => ActualEisensteinCubic.O

section
variable (a b : O) (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b}))

def pairResidue (x)  :=
  supportedModulusCharacter a ha (frequencyReduction a (a * b) (dvd_mul_right a b) x) *
    star (supportedModulusCharacter b hb
      (frequencyReduction b (a * b) (dvd_mul_left b a) x))

@[simp] theorem pairResidue_mk (z : O) :
    pairResidue a b ha hb (Ideal.Quotient.mk _ z) =
      idealRowHom z (Ideal.span {a}) * star (idealRowHom z (Ideal.span {b})) := by
  simp only [pairResidue, frequencyReduction_mk, supportedModulusCharacter_mk]

def pairFourier (h : O)  :=
  ∑' x : Residue (a * b), pairResidue a b ha hb x *
    quotientTrace (a * b) (mul_ne_zero (supported_element_ne_zero a ha)
      (supported_element_ne_zero b hb)) (Ideal.Quotient.mk _ h * x)

end

theorem row_pair_summable (a b : O) (ha : Supported (Ideal.span {a}))
    (hb : Supported (Ideal.span {b})) (W : 𝓢(ℝ, ℂ)) (K) (hK : 0 < K) :
    Summable (fun z : O =>
      idealRowHom z (Ideal.span {a}) * star (idealRowHom z (Ideal.span {b})) *
        W (‖eisEmbedding z‖ ^ 2 / K)) := by
  let := finite_quotient_span (mul_ne_zero (supported_element_ne_zero a ha)
    (supported_element_ne_zero b hb))
  let : Fintype (Residue (a * b)) := Fintype.ofFinite _
  simpa  using actual_eisenstein_periodic_summable (scaledRadialTest W K hK)
        (Ideal.Quotient.mk (Ideal.span {a * b})) (pairResidue a b ha hb)

variable {α : Type*} (S : Finset α) (a : α → O) (c : α → ℂ)

def rowPolynomial (z)  :=
  ∑ i ∈ S, c i * idealRowHom z (Ideal.span {a i})

def rowEnergy
    (W : 𝓢(ℝ, ℂ)) (K)  :=
  ∑' z : O, (‖rowPolynomial S a c z‖ ^ 2 : ℝ) *
    W (‖eisEmbedding z‖ ^ 2 / K)

theorem rowPolynomial_norm_sq (z) :
    (‖rowPolynomial S a c z‖ ^ 2 : ℝ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        (idealRowHom z (Ideal.span {a i}) * star (idealRowHom z (Ideal.span {a j}))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [rowPolynomial, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Complex.star_def]
  rw [Finset.sum_comm]
  grind

theorem rowEnergy_expand
    (ha : ∀ i, Supported (Ideal.span {a i}))
    (W) (K) (hK : 0 < K) :
    rowEnergy S a c W K =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        ∑' z : O, idealRowHom z (Ideal.span {a i}) *
          star (idealRowHom z (Ideal.span {a j})) * W (‖eisEmbedding z‖ ^ 2 / K) := by
  have hs (i j : α) := (row_pair_summable _ (a j) (ha i) (ha j) W K hK).mul_left
    (c i * star (c j))
  simp only [mul_assoc] at hs
  simp only [rowEnergy, rowPolynomial_norm_sq, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum (fun i _ => (hasSum_sum (fun j _ => (hs i j).hasSum)).summable)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Summable.tsum_finsetSum (fun j _ => hs i j)]
  simp only [tsum_mul_left]
