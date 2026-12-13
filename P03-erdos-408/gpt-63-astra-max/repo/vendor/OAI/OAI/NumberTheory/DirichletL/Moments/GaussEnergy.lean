module

public import OAI.NumberTheory.DirichletL.Moments.Smooth

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCauchy
open scoped Classical SchwartzMap
open MeasureTheory CenteredMomentSmooth FourierBridge

theorem bounded_row_cauchy {κ : Type*} (rows : Finset κ)
    (w A B : κ → ℂ) (hw : ∀ k ∈ rows, ‖w k‖ ≤ 1) :
    ‖∑ k ∈ rows, w k * A k * B k‖ ≤
      Real.sqrt (∑ k ∈ rows, ‖A k‖ ^ 2) * Real.sqrt (∑ k ∈ rows, ‖B k‖ ^ 2) := le_trans
    (norm_sum_le _ _)
    <| le_trans
      (Finset.sum_le_sum fun k hk => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) <| hw k hk) <| norm_nonneg _)
      <| Real.sum_mul_le_sqrt_mul_sqrt rows _ _

def leftColumn {α : Type*} (S : Finset α) (c : α → ℂ)
    (V : ℝ → ℂ) (u : α → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, c i * columnPhase V (u i) t

def rightColumn {β : Type*} (T : Finset β) (d : β → ℂ)
    (V : ℝ → ℂ) (v : β → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ T, star (d j) * columnPhase V (v j) t

lemma paired_columns_integrable {α β : Type*}
    (b : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ) (ρ x : ℝ)
    (S : Finset α) (T : Finset β) (c : α → ℂ) (d : β → ℂ)
    (u : α → ℝ) (v : β → ℝ) (z : ℂ) :
    Integrable fun t : ℝ => z * (rowPhase V ρ x t *
      leftColumn S c (V 2) u t * rightColumn T d (V 3) v t * b t) := by
  have hi := integrable_finsetSum S fun i _ => integrable_finsetSum T
    fun j _ => separated_integrable b V ρ x (u i) (v j) <| z * c i * star (d j)
  convert hi using 1
  funext t
  simp only [leftColumn, rightColumn, Finset.mul_sum, Finset.sum_mul, separatedKernel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem common_density_cauchy {κ α β : Type*}
    (b : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (rows : Finset κ) (S : Finset α) (T : Finset β)
    (c : κ → α → ℂ) (d : κ → β → ℂ) (u : α → ℝ) (v : β → ℝ)
    (ρ x : κ → ℝ) (η : κ → ℂ)
    (hη : ∀ k ∈ rows, ‖η k‖ ≤ 1)
    (hV₀ : ∀ k ∈ rows, ‖V 0 <| ρ k‖ ≤ 1) (hV₁ : ∀ k ∈ rows, ‖V 1 <| x k‖ ≤ 1)
    (E : ℝ) (_hE : 0 ≤ E) (J : ℕ)
    (henergy : ∀ t : ℝ,
      Real.sqrt (∑ k ∈ rows, ‖leftColumn S (c k) (V 2) u t‖ ^ 2) *
        Real.sqrt (∑ k ∈ rows, ‖rightColumn T (d k) (V 3) v t‖ ^ 2) ≤ E * (1 + ‖t‖) ^ J) :
    ‖∑ k ∈ rows, η k * ∫ t : ℝ, rowPhase V (ρ k) (x k) t *
      leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t‖ ≤
      E * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ := by
  have hrow (k : κ) (hk : k ∈ rows) (t : ℝ) : ‖η k * rowPhase V (ρ k) (x k) t‖ ≤ 1 := by
    rw [norm_mul, rowPhase, norm_mul, norm_mul, norm_mul, logPhase_norm, logPhase_norm, mul_one, mul_one]
    exact mul_le_of_le_one_left (by positivity) (hη k hk) |>.trans
      <| mul_le_of_le_one_left (norm_nonneg _) (hV₀ k hk) |>.trans <| hV₁ k hk
  have hpoint (t : ℝ) :
      ‖∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t *
        leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t)‖ ≤
        E * ((1 + ‖t‖) ^ J * ‖b t‖) := by
    have hs := bounded_row_cauchy rows (fun k => η k * rowPhase V (ρ k) (x k) t)
      (fun k => leftColumn S (c k) (V 2) u t) (fun k => rightColumn T (d k) (V 3) v t)
      fun k hk => hrow k hk t
    have he : (∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t *
        leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t)) =
        (∑ k ∈ rows, η k * rowPhase V (ρ k) (x k) t *
          leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t) * b t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right (hs.trans <| henergy t) (norm_nonneg _) |>.trans_eq <| by ring
  calc
    _ ≤ ∫ t : ℝ, E * ((1 + ‖t‖) ^ J * ‖b t‖) :=
      le_of_eq_of_le (by
      congr 1
      rw [integral_finsetSum _ fun k _ =>
        paired_columns_integrable b V (ρ k) (x k) S T (c k) (d k) u v <| η k]
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_const_mul]) <| norm_integral_le_of_norm_le (JointLogSeparation.weighted_schwartz_integrable b J |>.const_mul E) <| Filter.Eventually.of_forall hpoint
    _ = _ := integral_const_mul _ _

theorem whole_kernel_row_estimate (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {κ α β : Type*} (rows : Finset κ) (S : Finset α) (T : Finset β)
        (c : κ → α → ℂ) (d : κ → β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : κ → ℝ) (η : κ → ℂ),
      (∀ k ∈ rows, ‖η k‖ ≤ 1) →
      (∀ k ∈ rows, ‖V 0 <| ρ k‖ ≤ 1) → (∀ k ∈ rows, ‖V 1 <| x k‖ ≤ 1) →
      ∀ E : ℝ, 0 ≤ E →
      (∀ t : ℝ, Real.sqrt (∑ k ∈ rows, ‖leftColumn S (c k) (V 2) u t‖ ^ 2) *
        Real.sqrt (∑ k ∈ rows, ‖rightColumn T (d k) (V 3) v t‖ ^ 2) ≤ E * (1 + ‖t‖) ^ J) →
      (1 + R) ^ A * ‖∑ k ∈ rows, η k *
        (∑ i ∈ S, ∑ j ∈ T, c k i * star (d k j) *
          wholeKernel W V R (ρ k) (x k) (u i) (v j))‖ ≤ C * E := by
  obtain ⟨C, hC, hs⟩ := whole_product_pair_separation W V M hM hV A J
  refine ⟨C, hC, ?_⟩
  intro R hR κ α β rows S T c d u v ρ x η hη hV₀ hV₁ E hE he
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  have hid (k : κ) := hb S T (c k) (d k) u v (ρ k) <| x k
  simp_rw [hid]
  have hcs := common_density_cauchy b V rows S T c d u v ρ x η hη hV₀ hV₁ E hE J he
  change (1 + R) ^ A * ‖∑ k ∈ rows, η k * ∫ t : ℝ,
    rowPhase V (ρ k) (x k) t * leftColumn S (c k) (V 2) u t *
      rightColumn T (d k) (V 3) v t * b t‖ ≤ _
  exact le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hcs <| by positivity) <| by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hm hE) <| mul_comm _ _

end OAI.SevenEighths.CenteredMomentCauchy

namespace OAI.SevenEighths.CenteredMomentRowNorm
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentFourier
open CenteredMomentSupportedCorrelation CenteredMomentCommonSupport

section
variable (a b : Eis) (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
include ha hb

def pairResidue (x : Residue <| a * b) : ℂ :=
  supportedModulusCharacter a ha (frequencyReduction a (a * b) (dvd_mul_right a b) x) *
    star (supportedModulusCharacter b hb
      <| frequencyReduction b (a * b) (dvd_mul_left b a) x)

@[simp] theorem pairResidue_mk (z : Eis) :
    pairResidue a b ha hb (Ideal.Quotient.mk _ z) =
      idealRowHom z ⟮a⟯ * star (idealRowHom z ⟮b⟯) := rfl

def pairFourier (h : Eis) : ℂ :=
  ∑' x : Residue (a * b), pairResidue a b ha hb x *
    quotientTrace (a * b) (mul_ne_zero (supported_element_ne_zero a ha)
      <| supported_element_ne_zero b hb) (Ideal.Quotient.mk _ h * x)

theorem row_pair_summable (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    Summable fun z : Eis =>
      idealRowHom z ⟮a⟯ * star (idealRowHom z ⟮b⟯) *
        W (‖eisEmbedding z‖ ^ 2 / K) := by
  let := finite_quotient_span <| mul_ne_zero (supported_element_ne_zero a ha)
    <| supported_element_ne_zero b hb
  let : Fintype <| Residue <| a * b := Fintype.ofFinite _
  have h := actual_eisenstein_periodic_summable (scaledRadialTest W K hK)
    (Ideal.Quotient.mk ⟮a * b⟯) <| pairResidue a b ha hb
  simpa using h

end

variable {α : Type*} (S : Finset α) (a : α → Eis) (c : α → ℂ)

def rowPolynomial (z : Eis) : ℂ :=
  ∑ i ∈ S, c i * idealRowHom z ⟮a i⟯

def rowEnergy (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑' z : Eis, ((‖rowPolynomial S a c z‖ ^ 2 : ℝ) : ℂ) *
    W (‖eisEmbedding z‖ ^ 2 / K)

theorem rowPolynomial_norm_sq (z : Eis) :
    ((‖rowPolynomial S a c z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        (idealRowHom z ⟮a i⟯ * star (idealRowHom z ⟮a j⟯)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [rowPolynomial, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rowEnergy_expand (ha : ∀ i, Supported ⟮a i⟯)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    rowEnergy S a c W K =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        ∑' z : Eis, idealRowHom z ⟮a i⟯ *
          star (idealRowHom z ⟮a j⟯) * W (‖eisEmbedding z‖ ^ 2 / K) := by
  have hs (i j : α) := row_pair_summable (a i) (a j) (ha i) (ha j) W K hK |>.mul_left
    <| c i * star (c j)
  simp only [mul_assoc] at hs
  simp only [rowEnergy, rowPolynomial_norm_sq, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum fun i _ => hasSum_sum (fun j _ => hs i j |>.hasSum) |>.summable]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Summable.tsum_finsetSum fun j _ => hs i j]
  simp only [tsum_mul_left]

end OAI.SevenEighths.CenteredMomentRowNorm

namespace OAI.SevenEighths.CenteredMomentGaussEnergy
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CanonicalQuadraticSieve
open CenteredMomentFourier CenteredMomentPoisson CenteredMomentCommonSupport
open CenteredMomentSupportedCorrelation

def gaussRow (a : Eis) (ha : Supported ⟮a⟯) (z : Eis) : ℂ :=
  ProbePhysical.sexticGauss a (supported_element_ne_zero a ha) z /
    (Real.sqrt 𝒩 ⟮a⟯ : ℂ)

theorem gaussRow_pair_summable (a b : Eis) (ha : Supported ⟮a⟯)
    (hb : Supported ⟮b⟯) (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    Summable fun z : Eis => gaussRow a ha z * star (gaussRow b hb z) *
      W (‖eisEmbedding z‖ ^ 2 / K) := by
  let := finite_quotient_span <| mul_ne_zero (supported_element_ne_zero a ha)
    <| supported_element_ne_zero b hb
  let : Fintype <| Residue <| a * b := Fintype.ofFinite _
  let P := fun x =>
    normalizedResidueGauss a (supported_element_ne_zero a ha)
      (supportedModulusCharacter a ha) (frequencyReduction a (a * b) (dvd_mul_right a b) x) *
    star (normalizedResidueGauss b (supported_element_ne_zero b hb)
      (supportedModulusCharacter b hb) <| frequencyReduction b (a * b) (dvd_mul_left b a) x)
  simpa only [P, frequencyReduction_mk, normalizedResidueGauss,
    residueGauss_supported_mk, scaledRadialTest_apply, gaussRow] using (actual_eisenstein_periodic_summable (scaledRadialTest W K hK)
      (Ideal.Quotient.mk ⟮a * b⟯) P)

variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i, Supported ⟮a i⟯)
  (c : α → ℂ)

def gaussPolynomial (z : Eis) : ℂ :=
  ∑ i ∈ S, c i * gaussRow (a i) (ha i) z

def gaussEnergy (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑' z : Eis, ((‖gaussPolynomial S a ha c z‖ ^ 2 : ℝ) : ℂ) *
    W (‖eisEmbedding z‖ ^ 2 / K)

theorem gaussPolynomial_norm_sq (z : Eis) :
    ((‖gaussPolynomial S a ha c z‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        (gaussRow (a i) (ha i) z * star (gaussRow (a j) (ha j) z)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [gaussPolynomial, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

variable (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K)
include hK

theorem gaussEnergy_expand :
    gaussEnergy S a ha c W K =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        ∑' z : Eis, gaussRow (a i) (ha i) z * star (gaussRow (a j) (ha j) z) *
          W (‖eisEmbedding z‖ ^ 2 / K) := by
  have hs (i j : α) := gaussRow_pair_summable (a i) (a j) (ha i) (ha j) W K hK |>.mul_left
    <| c i * star (c j)
  simp only [mul_assoc] at hs
  simp only [gaussEnergy, gaussPolynomial_norm_sq, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum fun i _ => hasSum_sum (fun j _ => hs i j |>.hasSum) |>.summable]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Summable.tsum_finsetSum fun j _ => hs i j]
  simp only [tsum_mul_left]

theorem gaussEnergy_summable :
    Summable fun z : Eis => ((‖gaussPolynomial S a ha c z‖ ^ 2 : ℝ) : ℂ) *
      W (‖eisEmbedding z‖ ^ 2 / K) := by
  have hs (i j : α) := gaussRow_pair_summable (a i) (a j) (ha i) (ha j) W K hK |>.mul_left
    <| c i * star (c j)
  simp only [mul_assoc] at hs
  simp only [gaussPolynomial_norm_sq, Finset.sum_mul, mul_assoc]
  exact hasSum_sum (fun i _ =>
    (hasSum_sum fun j _ => hs i j |>.hasSum)) |>.summable

theorem finite_energy_le_gaussEnergy (rows : Finset Eis)
    (hW : ∀ z : Eis, 0 ≤ (W <| ‖eisEmbedding z‖ ^ 2 / K).re)
    (hmajor : ∀ z ∈ rows, 1 ≤ (W <| ‖eisEmbedding z‖ ^ 2 / K).re) :
    (∑ z ∈ rows, ‖gaussPolynomial S a ha c z‖ ^ 2) ≤
      (gaussEnergy S a ha c W K).re := by
  have hs := Complex.hasSum_re (gaussEnergy_summable S a ha c W K hK).hasSum
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hs
  exact le_trans (by
      apply Finset.sum_le_sum
      intro z hz
      exact le_mul_of_one_le_right (sq_nonneg _) <| hmajor z hz)
    <| sum_le_hasSum rows (fun z _ => mul_nonneg (sq_nonneg _) <| hW z) hs

theorem gaussEnergy_poisson :
    gaussEnergy S a ha c W K =
      ∑ i ∈ S, ∑ j ∈ S, c i * star (c j) *
        ((K : ℂ) / ((Real.sqrt 𝒩 ⟮a i⟯ : ℂ) *
          (Real.sqrt 𝒩 ⟮a j⟯ : ℂ)) *
          ∑' h : Eis, actualCorrelation (a i) (a j) (ha i) (ha j) (-h) *
            paperRadialFourier W
              (K * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding <| a i * a j‖ ^ 2)) := by
  rw [gaussEnergy_expand S a ha c W K hK]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [gaussRow]
  rw [sextic_gauss_pair_poisson (a i) (a j) (ha i) (ha j) W K hK]

end OAI.SevenEighths.CenteredMomentGaussEnergy
