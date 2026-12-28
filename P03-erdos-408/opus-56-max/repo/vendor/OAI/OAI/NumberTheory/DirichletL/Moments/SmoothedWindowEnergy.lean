module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy

public section

namespace OAI

open MeasureTheory

open scoped SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentSmoothedWindowEnergy

open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy HeckeFamily FourierBridge

local notation "O" => ActualEisensteinCubic.O

variable {α : Type*}

section
variable (S : Finset α) (a : α → O) (ha : ∀ i,Supported (Ideal.span {a i})) (c : α → ℂ) (U : 𝓢(ℝ,ℂ)) (K : ℝ) (hK : 0<K)
include hK

theorem gaussEnergy_hasSum_re :
    HasSum (fun z => ‖gaussPolynomial S a ha c z‖^2*
      (U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re) (gaussEnergy S a ha c U K).re := by
  have hs := Complex.hasSum_re (gaussEnergy_summable S a ha c U K hK).hasSum
  simpa only [gaussEnergy,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hs

theorem finite_weighted_le_gaussEnergy
    (hU : ∀ z : O,0≤(U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re) (rows) :
    ∑ z∈rows,‖gaussPolynomial S a ha c z‖^2*(U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re ≤
      (gaussEnergy S a ha c U K).re :=
  sum_le_hasSum rows (fun z _ => mul_nonneg (sq_nonneg _) (hU z)) (gaussEnergy_hasSum_re S a ha c U K hK)

end

variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (J : ℕ) (S : Finset α) (a : α → O) (ha : ∀ i,Supported (Ideal.span {a i})) (β : α → ℂ) (τ : Character) (t θ X : ℝ) (hX : 0<X) (U : 𝓢(ℝ,ℂ)) (K : ℝ) (hK : 0<K) (hU : ∀ z : O,0≤(U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re) (E : ℝ) (hE : 0≤E)
include hX hK hU hE

theorem smoothed_window_energy_from_shifted
    (henergy : ∀ w,(gaussEnergy S a ha
      (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i})) U K).re≤E*(1+‖w‖)^(2*J)) :
    (gaussEnergy S a ha (fun i => β i*heightCoeff τ t (Ideal.span {a i})*
      CenteredMomentSmooth.columnPhase V (Real.log (Ideal.absNorm (Ideal.span {a i}) /X)) θ) U K).re≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  let u := fun z : O => (U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re
  let c := fun i => β i*heightCoeff τ t (Ideal.span {a i})*
    CenteredMomentSmooth.columnPhase V (Real.log (Ideal.absNorm (Ideal.span {a i}) /X)) θ
  have hnorm (z : O) (x : ℂ) : ‖ Real.sqrt (u z) *x‖^2=u z*‖x‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (hU z)]
  have hfin (rows : Finset O) : ∑ z∈rows,‖gaussPolynomial S a ha c z‖^2*u z ≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
    let φ := fun z : rows => fun w : ℝ => (Real.sqrt (u z):ℂ)*
      (logPhase (θ-w) (Real.log X)*gaussPolynomial S a ha
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i})) z)
    have hi (z : rows) : Integrable (fun w => columnDensity V hVc hVs w*φ z w) := by
      have h := (show Integrable (fun w : ℝ => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)* gaussPolynomial S a ha (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i})) z) by
          have hi (i : α) := ((height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX).const_mul (β i)).mul_const
            (gaussRow (a i) (ha i) z)
          convert integrable_finsetSum S (fun i _ => hi i) using 1
          funext w
          simp only [gaussPolynomial,Finset.mul_sum]
          grind).const_mul (Real.sqrt (u z):ℂ)
      grind
    have hb (w : ℝ) : ∑ z : rows,‖φ z w‖^2 ≤E*((1+‖w‖)^J)^2 := by
      simp only [φ]
      simp_rw [hnorm]
      simp only [norm_mul,logPhase_norm,one_mul,← pow_mul]
      rw [Finset.sum_coe_sort rows (fun z : O => u z*‖gaussPolynomial S a ha
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i})) z‖^2)]
      simpa only [mul_comm,Nat.mul_comm] using
        (finite_weighted_le_gaussEnergy S a ha _ U K hK hU rows).trans (henergy w)
    have hh := finite_weighted_integral_energy (columnDensity V hVc hVs) φ
      (fun w => (1+‖w‖)^J) (by intro w;positivity) E hE (columnDensity_moments V hVc hVs J) hi hb
    have he (z : rows) : ∫ w : ℝ,columnDensity V hVc hVs w*φ z w =
        (Real.sqrt (u z):ℂ)*gaussPolynomial S a ha c z := by
      rw [show gaussPolynomial S a ha c z=_ from (show gaussPolynomial S a ha (fun i => β i*heightCoeff τ t (Ideal.span {a i})* OAI.SevenEighths.CenteredMomentSmooth.columnPhase V (Real.log ((Ideal.absNorm (Ideal.span {a i}):ℝ)/X)) θ) z= ∫ w : ℝ,columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)* gaussPolynomial S a ha (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i})) z by
          have hi (i : α) : Integrable (fun w => β i*
              (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
                heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i}))*gaussRow (a i) (ha i) z) :=
            ((height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX).const_mul _).mul_const _
          unfold gaussPolynomial
          calc
            _ = ∑ i∈S,∫ w : ℝ,β i*
              (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
                heightCoeff τ (t+2*Real.pi*(w-θ)) (Ideal.span {a i}))*gaussRow (a i) (ha i) z := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [integral_mul_const,integral_const_mul,← height_column_integral V hVc hVs τ _ (ha i).1 t θ X hX]
              ring
            _ = _ := by
              rw [← integral_finsetSum _ (fun i _ => hi i)]
              apply integral_congr_ae
              filter_upwards [] with w
              simp only [Finset.mul_sum]
              grind),
        ← integral_const_mul]
      grind
    simp only [he,hnorm] at hh
    rw [Finset.sum_coe_sort rows (fun z => u z*‖gaussPolynomial S a ha c z‖^2)] at hh
    grind
  rw [← (gaussEnergy_hasSum_re S a ha c U K hK).tsum_eq]
  exact Real.tsum_le_of_sum_le (fun z => mul_nonneg (sq_nonneg _) (hU z)) hfin

theorem smoothed_window_energy_from_height
    (henergy : ∀ v,(gaussEnergy S a ha
      (fun i => β i*heightCoeff τ v (Ideal.span {a i})) U K).re≤E*(1+‖v‖)^(2*J)) :
    (gaussEnergy S a ha (fun i => β i*heightCoeff τ t (Ideal.span {a i})*
      CenteredMomentSmooth.columnPhase V (Real.log (Ideal.absNorm (Ideal.span {a i}) /X)) θ) U K).re≤
      E*heightCost t θ^(2*J) *(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  apply smoothed_window_energy_from_shifted V hVc hVs J S a ha β τ t θ X hX U K hK hU
    (E*heightCost t θ^(2*J)) (mul_nonneg hE (pow_nonneg (heightCost_pos t θ).le _))
  intro w
  calc
    _ ≤ _ := henergy _
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_height_shift t θ w) _) hE
    _ = _ := by rw [mul_pow,mul_assoc]
