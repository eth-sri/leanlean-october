module

public import OAI.NumberTheory.DirichletL.Hecke.IdealBridge
public import OAI.NumberTheory.DirichletL.Hecke.MellinIdentity
public import OAI.NumberTheory.DirichletL.ThetaRegularity
public import OAI.NumberTheory.DirichletL.PeriodicThetaRegularity

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrimitive
open HeckeFamily
variable (c : O) [NeZero c]

theorem span_ne_bot : Ideal.span ({c} : Set O) ≠ ⊥ := by
  simpa using NeZero.ne c

instance : Fintype <| O ⧸ ⟮c⟯ := by
  letI : Finite <| O ⧸ ⟮c⟯ := Ring.HasFiniteQuotients.finiteQuotient <| span_ne_bot c
  exact Fintype.ofFinite _

section
variable (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
  (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk ⟮c⟯ (u : O)) = 1)
include hu

def character : Character :=
  Character.ofResidue ⟮c⟯ (span_ne_bot c) χ hu

omit [NeZero c] in
theorem inverse_unit_trivial :
    ∀ u : Oˣ, χ⁻¹ (Ideal.Quotient.mk ⟮c⟯ (u : O)) = 1 := by
  intro u
  rw [MulChar.inv_apply_eq_inv', hu, inv_one]

end

def scale : ℝ := GaussianTheta.parameter c 1
theorem scale_pos : 0 < scale c := GaussianTheta.parameter_pos c 1 zero_lt_one

omit [NeZero c] in
theorem parameter_eq_scale_mul (t : ℝ) : GaussianTheta.parameter c t = scale c * t := by
  unfold scale GaussianTheta.parameter
  ring

variable (χ : MulChar (O ⧸ ⟮c⟯) ℂ)
  (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk ⟮c⟯ (u : O)) = 1)

theorem gaussianTheta_eq (t : ℝ) :
    GaussianTheta.theta c χ t = HeckeTheta.theta (coefficients <| character c χ hu)
      (scale c * t) := by
  unfold GaussianTheta.theta HeckeTheta.theta
  rw [← coordinateEquiv.tsum_eq]
  apply tsum_congr
  intro n
  rw [periodicCoeff_eq_elementCoeff]
  change χ (Ideal.Quotient.mk ⟮c⟯ <| coordinateElement n.1 n.2) *
      GaussianTheta.gaussian (GaussianTheta.parameter c t)
        (ConcreteTraceCRT.eisEmbedding <| coordinateElement n.1 n.2) = _
  congr 1
  unfold GaussianTheta.gaussian
  rw [Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_pow, ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,
    ← normForm_eq_absNorm_span, parameter_eq_scale_mul]
  push_cast
  ring

variable (hp : FiniteFourier.IsPrimitiveOnIdeals χ)

def pair : WeakFEPair ℂ :=
  PeriodicThetaRegularity.primitivePair
    (coefficients <| character c χ hu)
    (coefficients <| character c χ⁻¹ <| inverse_unit_trivial c χ hu)
    (scale c) (scale_pos c) (TraceCharacter.normalizedGauss c χ)
    (GaussianTheta.theta_root_nonzero c χ hp) <| by
      intro t ht
      have h := GaussianTheta.theta_inversion c χ hp t ht
      rw [gaussianTheta_eq c χ hu,
        gaussianTheta_eq c χ⁻¹ <| inverse_unit_trivial c χ hu] at h
      simpa only [mul_one_div] using h

@[simp] theorem pair_f (t : ℝ) :
    (pair c χ hu hp).f t = GaussianTheta.theta c χ t :=
  gaussianTheta_eq c χ hu t |>.symm

@[simp] theorem pair_g (t : ℝ) :
    (pair c χ hu hp).g t = GaussianTheta.theta c χ⁻¹ t :=
  gaussianTheta_eq c χ⁻¹ (inverse_unit_trivial c χ hu) t |>.symm

def completedL (s : ℂ) : ℂ :=
  (pair c χ hu hp).Λ s / 6

variable {s : ℂ}

theorem pair_completed_eq_right (hs : 1 < s.re) :
    (pair c χ hu hp).Λ s = (scale c : ℂ) ^ (-s) *
      HeckeTheta.completed (coefficients <| character c χ hu) s := by
  let w := coefficients <| character c χ hu
  calc
    _ = (scale c : ℂ) ^ (-s) * mellin (fun t => HeckeTheta.theta w t - w (0,0)) s :=
      Eq.trans (pair c χ hu hp |>.hasMellin hs).2.symm <| mellin_comp_mul_left (fun t => HeckeTheta.theta w t - w (0,0)) s <| scale_pos c
    _ = _ := by
      congr 1
      rw [← HeckeTheta.pair_hasMellin w hs |>.2]
      unfold mellin
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [HeckeTheta.theta_eq_pair w ht, HeckeTheta.pair_f₀]

variable (h0 : s ≠ 0) (h1 : s ≠ 1)
include h0 h1

theorem pair_completed_eq :
    (pair c χ hu hp).Λ s = (scale c : ℂ) ^ (-s) *
      HeckeTheta.completed (coefficients <| character c χ hu) s :=
  HeckeMellinIdentity.scaled_eq (pair c χ hu hp)
    (HeckeTheta.pair <| coefficients <| character c χ hu) rfl (HeckeTheta.pair_k _)
    (scale c) (scale_pos c) (fun _ hs => pair_completed_eq_right c χ hu hp hs) h0 h1

theorem symm_completed_eq :
    (pair c χ hu hp).symm.Λ s =
      (pair c χ⁻¹ (inverse_unit_trivial c χ hu) hp.inv).Λ s := by
  apply HeckeMellinIdentity.eq_of_f (pair c χ hu hp).symm
    (pair c χ⁻¹ (inverse_unit_trivial c χ hu) hp.inv) rfl rfl _ rfl h0 h1
  intro t _
  rfl

theorem completedL_functional_equation :
    completedL c χ hu hp (1-s) = TraceCharacter.normalizedGauss c χ *
      completedL c χ⁻¹ (inverse_unit_trivial c χ hu) hp.inv s := by
  have h := pair c χ hu hp |>.functional_equation s
  change (pair c χ hu hp).Λ (1-s) = TraceCharacter.normalizedGauss c χ *
    (pair c χ hu hp).symm.Λ s at h
  rw [symm_completed_eq c χ hu hp h0 h1] at h
  unfold completedL
  rw [h]
  ring

theorem completedL_eq_gamma_mul_LFunction (hΓ : Complex.Gamma s ≠ 0) :
    completedL c χ hu hp s = (scale c : ℂ)^(-s) * (Real.pi : ℂ)^(-s) *
      Complex.Gamma s * LFunction (character c χ hu) s := by
  unfold completedL
  rw [pair_completed_eq c χ hu hp h0 h1]
  unfold LFunction continuedLattice HeckeTheta.latticeL
  simp only [Complex.cpow_neg]
  field_simp

end OAI.SevenEighths.HeckePrimitive
