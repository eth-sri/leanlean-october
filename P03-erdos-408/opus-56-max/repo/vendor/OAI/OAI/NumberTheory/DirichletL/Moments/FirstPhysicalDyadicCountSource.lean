module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalDyadicCount
public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstTailScale
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalAmplitudePair

public section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicCount

open CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentSectorLocalization CenteredMomentSourceInputFirstTailUniform

local notation "O"=>ActualEisensteinCubic.O

lemma local_frequency_radius_cap (I J)(E:Finset (CommonIndex I J))
    (K V Z B ξ)(hK:0<K)(hV:0≤V)(hZ:1≤Z)
    (hVcap:V≤Z^B)(hKcap:K⁻¹≤Z^B):
    frequencyRadius (firstNominalScale I J (∏P∈E,P.val) K V) Z ξ≤Z^(3*B+ξ/2) := by
  have hz := zero_lt_one.trans_le hZ
  unfold frequencyRadius
  calc
    _≤_:=mul_le_mul_of_nonneg_right
      ((first_nominal_scale_le I J E K V hK).trans (show V^2/K≤Z^(3*B) by
          rw [div_eq_mul_inv]
          apply (mul_le_mul (pow_le_pow_left₀ hV hVcap 2) hKcap
            (inv_nonneg.mpr hK.le) (by positivity)).trans_eq
          rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_add hz]
          ring)) (Real.rpow_nonneg hz.le _)
    _=_:=by rw [←Real.rpow_add hz]

open CenteredMomentCommonRadialData CenteredMomentOriginalCommonHarmonic CenteredMomentExceptionalAmplitudePair

lemma input_radius_cap {ι }[Fintype ι][DecidableEq ι]
    (hi:ι→ℝ)(b₁ b₂ B Z:ℝ)(s)
    (hhi:∀i,|s.hi i|≤hi i)(hb₁:|s.b₁|≤b₁)(hb₂:|s.b₂|≤b₂)
    (hZ:1≤Z)(hfixed:(∏i,hi i)*b₁*b₂≤Z)
    (hV:volume s.toData≤Z^B):sourceRadius s≤Z^(B+1) := by
  rw [show sourceRadius s=(∏i,s.hi i)*s.b₁*s.b₂*volume s.toData by
      unfold sourceRadius volume
      ring]
  have hprod:|∏i,s.hi i|≤∏i,hi i:=by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _=>abs_nonneg _) (fun i _=>hhi i)
  have hb₁0:0≤b₁:=by grind
  have hp0:0≤∏i,hi i:=by grind
  have hbound:|(∏i,s.hi i)*s.b₁*s.b₂|≤(∏i,hi i)*b₁*b₂:=by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul hprod hb₁ (abs_nonneg _) hp0) hb₂
      (abs_nonneg _) (mul_nonneg hp0 hb₁0)
  calc
    _≤_:=mul_le_mul (by grind) hV (volume_pos s.toData).le (zero_le_one.trans hZ)
    _=_:=by rw [Real.rpow_add_one (ne_of_gt (zero_lt_one.trans_le hZ))];ring
