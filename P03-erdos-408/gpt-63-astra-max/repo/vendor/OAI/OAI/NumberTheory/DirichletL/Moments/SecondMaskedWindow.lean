module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveEnergy
public import OAI.NumberTheory.DirichletL.Moments.LogDyadic
public import OAI.NumberTheory.DirichletL.Moments.NonprincipalGate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentConjugateWindow
open scoped Classical ContDiff
open FourierBridge CenteredMomentSmooth

theorem star_logPhase (t u : ℝ) : star (logPhase t u)=logPhase (-t) u := by
  simp only [logPhase,Complex.star_def,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem star_columnPhase (V : ℝ → ℂ) (u t : ℝ) :
    star (columnPhase V u t)=columnPhase (fun x => star <| V x) u (-t) := by
  rw [columnPhase,star_mul,star_logPhase,columnPhase,mul_comm]
  congr 1
  simp only [rootWindow,Complex.star_def,map_div₀,Complex.conj_ofReal]

end OAI.SevenEighths.CenteredMomentConjugateWindow

namespace OAI.SevenEighths.CenteredMomentSecondWindowSource
open scoped Classical ContDiff
open CenteredMomentSmooth CenteredMomentLogDyadic CenteredMomentConjugateWindow

theorem star_logAnnulus (x : ℝ) : star (logAnnulus x)=logAnnulus x := by
  simp only [logAnnulus,Complex.star_def,Complex.conj_ofReal]

theorem star_logAnnulus_column (u t : ℝ) :
    star (columnPhase logAnnulus u t)=columnPhase logAnnulus u (-t) := by
  rw [star_columnPhase]
  simp only [star_logAnnulus]

end OAI.SevenEighths.CenteredMomentSecondWindowSource

namespace OAI.SevenEighths.CenteredMomentSecondWindowBudget
open scoped Classical ContDiff
open MeasureTheory CenteredMomentLogDyadic CenteredMomentHeckeColumnWindow
open CenteredMomentHeckeWindowEnergy

def profileMoment (J : ℕ) : ℝ :=
  ∫ w : ℝ,(1+‖w‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth w‖

theorem profileMoment_nonneg (J : ℕ) : 0≤profileMoment J :=
  integral_nonneg fun w=>by positivity

def heightEnvelope (t : ℝ) : ℝ := (1+‖t‖+2*Real.pi)*(1+2*Real.pi)
theorem heightEnvelope_pos (t : ℝ) : 0<heightEnvelope t := by unfold heightEnvelope;positivity

theorem heightCost_le_envelope (t θ : ℝ) : heightCost t θ≤heightEnvelope t*(1+‖θ‖) := by
  have hh : 1+‖t‖+2*Real.pi*‖θ‖≤(1+‖t‖+2*Real.pi)*(1+‖θ‖) := by
    nlinarith [norm_nonneg t,norm_nonneg θ,Real.pi_pos]
  convert (mul_le_mul_of_nonneg_right hh <| show 0≤1+2*Real.pi by positivity) using 1 <;> simp only [heightCost,heightEnvelope] ; ring

variable (J : ℕ)

def windowBudget (t E : ℝ) : ℝ := Real.sqrt E*heightEnvelope t^J*profileMoment J

theorem windowBudget_nonneg (t E : ℝ) : 0≤windowBudget J t E :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) <| pow_nonneg (heightEnvelope_pos _).le _)
    <| profileMoment_nonneg _

variable (t θ E : ℝ) (hE : 0≤E)
include hE

theorem shifted_window_budget :
    E*heightCost t θ^(2*J)*profileMoment J^2≤
      (windowBudget J t E*(1+‖θ‖)^J)^2 := le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (heightCost_pos _ _).le (heightCost_le_envelope t θ) _) hE)
        <| sq_nonneg _) <| by
      rw [show 2*J=J*2 by omega,pow_mul]
      simp only [windowBudget,mul_pow,Real.sq_sqrt hE]
      ring

theorem conjugate_shifted_window_budget :
    E*heightCost t (-θ)^(2*J)*profileMoment J^2≤
      (windowBudget J t E*(1+‖θ‖)^J)^2 := by
  simpa using shifted_window_budget J t (-θ) E hE

end OAI.SevenEighths.CenteredMomentSecondWindowBudget

namespace OAI.SevenEighths.CenteredMomentSecondMaskedWindow
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondSectorEnergy CenteredMomentSecondSectorColumns CenteredMomentSecondScaled
open CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy CenteredMomentRestrictedEnergy
open CenteredMomentRestrictedWindow CenteredMomentRestrictedSource CenteredMomentChildAssembly
open CenteredMomentSmooth CenteredMomentFirstSectors RayFourExpansion CenteredMomentLogDyadic
open CenteredMomentSourceRow

variable (η τ : Character) (χ : RayCharacter) (A : Eis) (C : EisIdeal) (hC : Supported C)
  (hτ : ∀I:EisIdeal,Supported I → IsCoprime C I → ∀t:ℝ,
    heightCoeff τ t I=heightCoeff η t I*idealRowHom A I*rayCharacter χ (primaryGenerator I))
  (S : EisIdeals) (β : EisIdeal→ℂ) (L : EisIdeal)
include hτ

theorem masked_divisor_coefficient (t : ℝ)
    (I : sectorPool C hC.1 S) :
    divisorCoefficient L (sectorElement C hC.1 S)
      (movingCoefficient A (sectorElement C hC.1 S)
        fun J:sectorPool C hC.1 S=>β (C*J)*heightCoeff η t J) χ I=
      (if L∣(I:EisIdeal) then β <| C*I else 0)*heightCoeff τ t I := by
  rw [divisorCoefficient,movingCoefficient,sectorElement_span,
    hτ I (sectorPool_supported C hC.1 S I) (Finset.mem_filter.mp I.property).2 t]
  dsimp only [sectorElement]
  split_ifs <;> ring

theorem masked_child_energy (t : ℝ)
    (keep : Eis→Prop) (Φ : 𝒮ℂ) (H : ℝ) :
    restrictedEnergy keep Finset.univ (sectorElement C hC.1 S)
      (divisorCoefficient L (sectorElement C hC.1 S)
        (movingCoefficient A (sectorElement C hC.1 S)
          fun J:sectorPool C hC.1 S=>β (C*J)*heightCoeff η t J) χ) Φ H=
    sourceRestrictedEnergy keep (residualPool C hC.1 S)
      (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0) (heightCoeff τ t) Φ H := by
  rw [funext <| masked_divisor_coefficient η τ χ A C hC hτ S β L t]
  unfold restrictedEnergy sourceRestrictedEnergy
  apply tsum_congr
  intro z
  rw [sector_rowPolynomial S (fun I=>(if L∣I then β <| C*I else 0)*heightCoeff τ t I) C hC z]
  grind

theorem original_window_from_masked_source (keep : Eis→Prop)
    (t θ X : ℝ) (hX : 0<X) (J : ℕ)
    (Φ : 𝒮ℂ) (H : ℝ) (hH : 0<H)
    (hΦ : ∀z:Eis,0≤(Φ <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/H).re)
    (E : ℝ) (hE : 0≤E)
    (hsource : ∀v:ℝ,sourceRestrictedEnergy keep (residualPool C hC.1 S)
      (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0)
      (heightCoeff τ v) Φ H≤E*(1+‖v‖)^(2*J)) :
    restrictedEnergy keep Finset.univ (sectorElement C hC.1 S)
      (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
        (movingCoefficient A (sectorElement C hC.1 S) fun I=>β (C*I)*heightCoeff η t I) χ I*
        columnPhase logAnnulus (Real.log <| 𝒩 (I:EisIdeal)/X) θ) Φ H≤
      E*heightCost t θ^(2*J)*(∫w:ℝ,(1+‖w‖)^J*
        ‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth w‖)^2 := by
  have hc := funext <| masked_divisor_coefficient η τ χ A C hC hτ S β L t
  change restrictedEnergy keep Finset.univ (sectorElement C hC.1 S)
    (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
      (movingCoefficient A (sectorElement C hC.1 S) fun I=>β (C*I)*heightCoeff η t I) χ I*_) Φ H≤_
  rw [hc]
  have hh := restricted_window_energy_from_height keep logAnnulus logAnnulus_compact logAnnulus_smooth J
    Finset.univ (sectorElement C hC.1 S) (sectorElement_supported C hC.1 S)
    (fun I:sectorPool C hC.1 S=>if L∣(I:EisIdeal) then β <| C*I else 0)
    τ t θ X hX Φ H hH hΦ E hE ?_
  · simpa only [sectorElement_span] using hh
  intro v
  have hs := hsource v
  rw [←masked_child_energy η τ χ A C hC hτ S β L v keep Φ H,
    funext <| masked_divisor_coefficient η τ χ A C hC hτ S β L v] at hs
  simpa only [sectorElement_span] using hs

end OAI.SevenEighths.CenteredMomentSecondMaskedWindow
