module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedEnergy
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport
public import OAI.NumberTheory.DirichletL.Moments.MobiusHarmonicMass
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildInput
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstDivisorSupport

open HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstPhysicalSource CenteredMomentFirstAmplificationChoice CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentGaussEnergy CenteredMomentSecondDivisorSupport CenteredMomentHeckeColumnWindow

local notation "O"=>ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (s : OriginalData ι) (D : Ideal O) (hD : Supported D) (H : ℝ) (hβ : ∀I,s.beta I≠0→(I.absNorm:ℝ)≤H) (L : Ideal O) (hL : H/(D.absNorm:ℝ)<L.absNorm) (τ : Character) (t : ℝ)
include H hβ hL

lemma common_coefficient_zero (I : supportedColumns (residualPool D hD.1 s.columns)) :
    (if IsCoprime D I ∧ L∣ I then s.beta (D*I) else 0)*heightCoeff τ t I=0 := by
  split_ifs with hi
  · have hz : s.beta (D*I)=0 := by
      by_contra hn
      exact (not_le_of_gt hL) (live_right_divisor_norm D I L hD.1
        (Finset.mem_filter.mp I.property).2.1 s.beta H hβ hn hi.2)
    grind
  simp

theorem commonEnergy_zero (W) (K) :
    commonEnergy s D hD τ t L W K=0 := by
  unfold commonEnergy gaussEnergy gaussPolynomial
  simp only [common_coefficient_zero s D hD H hβ L hL τ t,zero_mul,
    Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2≠0),Complex.ofReal_zero,tsum_zero]
