module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy
public import OAI.NumberTheory.DirichletL.Moments.SourceAllocationEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy
open scoped Classical SchwartzMap ContDiff
open MeasureTheory CanonicalQuadraticSieve CenteredMomentGaussEnergy
open CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy HeckeFamily FourierBridge

variable {α : Type*}

section
variable (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯) (c : α → ℂ)
  (U : 𝒮ℂ) (K : ℝ) (hK : 0<K)
include hK

theorem gaussEnergy_hasSum_re :
    HasSum (fun z : Eis => ‖gaussPolynomial S a ha c z‖^2*
      (U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) (gaussEnergy S a ha c U K).re := by
  simpa only [gaussEnergy,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using (Complex.hasSum_re (gaussEnergy_summable S a ha c U K hK).hasSum)

theorem finite_weighted_le_gaussEnergy
    (hU : ∀ z : Eis,0≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) (rows : Finset Eis) :
    (∑ z∈rows,‖gaussPolynomial S a ha c z‖^2*(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)≤
      (gaussEnergy S a ha c U K).re :=
  sum_le_hasSum rows (fun z _ => mul_nonneg (sq_nonneg _) <| hU z) <| gaussEnergy_hasSum_re S a ha c U K hK

end

variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (J : ℕ) (S : Finset α)
  (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯) (β : α → ℂ) (τ : Character) (t θ X : ℝ)
  (hX : 0<X) (U : 𝒮ℂ) (K : ℝ) (hK : 0<K)
  (hU : ∀ z : Eis,0≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) (E : ℝ) (hE : 0≤E)
include hX hK hU hE

theorem smoothed_window_energy_from_shifted
    (henergy : ∀ w : ℝ,(gaussEnergy S a ha
      (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) U K).re≤E*(1+‖w‖)^(2*J)) :
    (gaussEnergy S a ha (fun i => β i*heightCoeff τ t ⟮a i⟯*
      CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) U K).re≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  let u := fun z : Eis => U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K) |>.re
  let c := fun i => β i*heightCoeff τ t ⟮a i⟯*
    CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ
  have hnorm (z : Eis) (x : ℂ) : ‖(Real.sqrt <| u z:ℂ)*x‖^2=u z*‖x‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _,mul_pow,
      Real.sq_sqrt <| hU z]
  have hfin (rows : Finset Eis) : (∑ z∈rows,‖gaussPolynomial S a ha c z‖^2*u z)≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
    let φ := fun z : rows => fun w : ℝ => (Real.sqrt <| u z:ℂ)*
      (logPhase (θ-w) (Real.log X)*gaussPolynomial S a ha
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z)
    have hi (z : rows) : Integrable fun w => columnDensity V hVc hVs w*φ z w := by
      convert (gauss_column_integrable S a ha β τ t θ X hX V hVc hVs z |>.const_mul (Real.sqrt <| u z:ℂ)) using 1
      funext w
      dsimp only [φ]
      ring
    have hb (w : ℝ) : (∑ z : rows,‖φ z w‖^2)≤E*((1+‖w‖)^J)^2 := by
      simp only [φ]
      simp_rw [hnorm]
      simp only [norm_mul,logPhase_norm,one_mul,← pow_mul]
      rw [Finset.sum_coe_sort rows fun z => u z*‖gaussPolynomial S a ha
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z‖^2]
      simpa only [mul_comm,Nat.mul_comm] using
        finite_weighted_le_gaussEnergy S a ha _ U K hK hU rows |>.trans <| henergy w
    have hh := finite_weighted_integral_energy (columnDensity V hVc hVs) φ
      (fun w => (1+‖w‖)^J) (by intro w;positivity) E hE (columnDensity_moments V hVc hVs J) hi hb
    have he (z : rows) : (∫ w : ℝ,columnDensity V hVc hVs w*φ z w)=
        (Real.sqrt <| u z:ℂ)*gaussPolynomial S a ha c z := by
      rw [show gaussPolynomial S a ha c z=_ from gauss_column_integral S a ha β τ t θ X hX V hVc hVs z,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [φ]
      ring
    simp only [he,hnorm] at hh
    rw [Finset.sum_coe_sort rows fun z => u z*‖gaussPolynomial S a ha c z‖^2] at hh
    simpa only [mul_comm] using hh
  rw [← gaussEnergy_hasSum_re S a ha c U K hK |>.tsum_eq]
  exact Real.tsum_le_of_sum_le (fun z => mul_nonneg (sq_nonneg _) <| hU z) hfin

theorem smoothed_window_energy_from_height
    (henergy : ∀ v : ℝ,(gaussEnergy S a ha
      (fun i => β i*heightCoeff τ v ⟮a i⟯) U K).re≤E*(1+‖v‖)^(2*J)) :
    (gaussEnergy S a ha (fun i => β i*heightCoeff τ t ⟮a i⟯*
      CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) U K).re≤
      E*heightCost t θ^(2*J)*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  apply smoothed_window_energy_from_shifted V hVc hVs J S a ha β τ t θ X hX U K hK hU
    (E*heightCost t θ^(2*J)) <| mul_nonneg hE <| pow_nonneg (heightCost_pos t θ).le _
  intro w
  exact le_trans
    (henergy _)
    <| le_of_le_of_eq
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_height_shift t θ w) _) hE)
      <| by rw [mul_pow,mul_assoc]

end OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy

namespace OAI.SevenEighths.CenteredMomentSourceSmoothedAllocation
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentSmoothedWindowEnergy
open CenteredMomentSourceAllocationEnergy

theorem smoothed_allocation_energy {α γ : Type*} [Fintype γ]
    (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯)
    (b : γ → ℂ) (d : γ → α → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (gaussEnergy S a ha (∑ B,b B*d B ·) W K).re≤
      (Fintype.card γ:ℝ)*∑ B,‖b B‖^2*(gaussEnergy S a ha (d B) W K).re := by
  have hs := gaussEnergy_hasSum_re S a ha (∑ B,b B*d B ·) W K hK
  rw [← hs.tsum_eq]
  apply Real.tsum_le_of_sum_le fun z => mul_nonneg (sq_nonneg _) <| hW z
  intro rows
  calc
    _ ≤ ∑ z∈rows,(Fintype.card γ:ℝ)*∑ B,‖b B‖^2*
        (‖gaussPolynomial S a ha (d B) z‖^2*(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) := by
      apply Finset.sum_le_sum
      intro z hz
      have h := mul_le_mul_of_nonneg_right
        (CubicEisenstein.norm_sum_sq_le_card Finset.univ
          fun B => b B*gaussPolynomial S a ha (d B) z) <| hW z
      rw [gaussPolynomial_allocation]
      simpa only [Finset.card_univ,norm_mul,mul_pow,Finset.sum_mul,mul_assoc] using h
    _ = (Fintype.card γ:ℝ)*∑ B,‖b B‖^2*
        ∑ z∈rows,‖gaussPolynomial S a ha (d B) z‖^2*(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
      apply Finset.sum_le_sum
      intro B hB
      exact mul_le_mul_of_nonneg_left
        (finite_weighted_le_gaussEnergy S a ha (d B) W K hK hW rows) <| sq_nonneg _

end OAI.SevenEighths.CenteredMomentSourceSmoothedAllocation
