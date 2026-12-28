module

public import OAI.NumberTheory.DirichletL.Moments.PlainGlobalActual
public import OAI.NumberTheory.DirichletL.Moments.CoreFloor
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.CenteredMomentPlainGlobalEnergy

open HeckeFamily HeckeDyadic CenteredMomentCoreFloor CenteredMomentPositiveSummability

open CenteredMomentRadialEligibleEnergy (Radial)

open QuadraticInitialBound ConcreteTraceCRT CenteredMomentHeckeTwist CenteredMomentTwist CenteredMomentDetectorDictionary HeckeInverseAmplification CenteredMomentHeckeHeight CenteredMomentLattice CenteredMomentHeckeCancellation CenteredMomentAbsoluteEnergy

local notation "O"=>HeckeFamily.O

theorem plain_height_norm (χ)(W)(a b)(ha:0<a)
    (hs:Function.support W⊆Set.Icc a b)(hW:ContDiff ℝ ∞ W)(t X)(hX:0<X):
    ‖(Real.sqrt X:ℂ)⁻¹*twistedIdealSum χ W t X‖=
      ‖polynomial χ false W X 0 t‖ :=by
  have hp: normPowerProfile W a b ha hs hW t =twistProfile W 0 t:=by
    funext x
    rw [normPowerProfile_apply]
    unfold twistProfile HeckeDyadic.shift
    simp only [Complex.ofReal_zero,zero_sub,neg_neg]
    ring
  rw [twistedIdealSum_scale χ W a b ha hs hW t X hX, show idealSum χ (normPowerProfile W a b ha hs hW t) X= twistedIdealSum χ (normPowerProfile W a b ha hs hW t) 0 X by simp [idealSum,twistedIdealSum], show (Real.sqrt X:ℂ)⁻¹*(X^(Complex.I*t)* twistedIdealSum χ (normPowerProfile W a b ha hs hW t) 0 X)= X^(Complex.I*t)*polynomial χ false W X 0 t by
      rw [←polynomial_twistProfile,←hp,plain_zero_height _ _ X hX]
      ring,norm_mul,norm_real_imaginary_power X t hX,one_mul]

theorem zero_row_norm (η χ)(mask A z:O)
    (hrow:∀n,elementCoeff χ n=CanonicalRowCompletion.rowTwist (HeckeRowClosure.elementHom η) mask 1 (A*z) n)
    (W₁ W₂)(a b)(ha:0<a)(hs₁:Function.support W₁⊆Set.Icc a b)
    (hs₂:Function.support W₂⊆Set.Icc a b)(hW₁:ContDiff ℝ ∞ W₁)(hW₂:ContDiff ℝ ∞ W₂)
    (t X₁ X₂)(hX₁:0<X₁)(hX₂:0<X₂):
    ‖zeroRow η mask A z t W₁ W₂ X₁ X₂‖=
      ‖polynomial χ false W₁ X₁ 0 t‖*‖polynomial χ false W₂ X₂ 0 t‖ :=by
  unfold zeroRow
  rw [rowTwistedSum_eq η χ mask A z hrow,rowTwistedSum_eq η χ mask A z hrow,
    Real.sqrt_mul hX₁.le,Complex.ofReal_mul,mul_inv_rev, show (Real.sqrt X₂:ℂ)⁻¹*(Real.sqrt X₁:ℂ)⁻¹* (twistedIdealSum χ W₁ t X₁*twistedIdealSum χ W₂ t X₂)= (Real.sqrt X₁:ℂ)⁻¹*twistedIdealSum χ W₁ t X₁ * ((Real.sqrt X₂:ℂ)⁻¹*twistedIdealSum χ W₂ t X₂) by ring,norm_mul,plain_height_norm χ W₁ a b ha hs₁ hW₁ t X₁ hX₁,
    plain_height_norm χ W₂ a b ha hs₂ hW₂ t X₂ hX₂]

theorem radial_bound_on_keep (F:O→ℂ)(r:Radial)(B)(hB:0≤B)
    (hF:∀z,r.keep z→‖F z‖≤B):
    (∑'z:O,if r.keep z then ‖F z‖^2*(r.profile (‖eisEmbedding z‖^2/r.scale)).re else 0)≤
      diagonalControl r.profile*max 1 r.scale*B^2 :=by
  have hs:=bounded_radial_summable _ B (show ∀z,‖(if r.keep z then F z else 0)‖≤B by
      intro z
      by_cases h:r.keep z
      · grind
      · simpa only [ite_eq_right h,norm_zero] using hB) r.keep r.profile r.scale r.scale_pos
  rw [show (fun z=>if r.keep z then ‖(if r.keep z then F z else 0)‖^2*(r.profile (‖eisEmbedding z‖^2/r.scale)).re else 0)= fun z=>if r.keep z then ‖F z‖^2*(r.profile (‖eisEmbedding z‖^2/r.scale)).re else 0 by grind] at hs
  have hh:=hs.tsum_le_tsum (g:=fun z=>B^2*‖r.profile (‖eisEmbedding z‖^2/r.scale)‖) (fun z=>by
    split_ifs with hk
    · exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF z hk) 2) (norm_nonneg _))
    · positivity) ((radial_norm_summable r.profile r.scale r.scale_pos).mul_left (B^2))
  rw [tsum_mul_left] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (radial_weight_lattice_bound_all r.profile r.scale r.scale_pos) (sq_nonneg B)).trans_eq (by ring))
