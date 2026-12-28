module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceReflection

public section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors

open CenteredMomentEnergyState

local notation "O"=>HeckeFamily.O

lemma divisor_norm {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (D:Finset (Ideal O))(hD:D∈(CompletedGauss.primeSupport s.puncture).powerset):
    1≤((∏P∈D,P).absNorm:ℝ) ∧ (∏P∈D,P).absNorm ≤Z^Bmask :=by
  have hs := Finset.mem_powerset.mp hD
  refine ⟨by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (IdealMobiusDivisorSum.support_product_ne_zero hs)),?_⟩
  apply le_trans _ s.puncture_bound
  exact_mod_cast Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr s.puncture_ne_zero))
    (map_dvd Ideal.absNorm (IdealMobiusDivisorSum.support_product_dvd s.puncture_ne_zero hs))

lemma divided_scale_power (Z Y N)(hZ:1<Z)(hY:0<Y)(hN:0<N):
    Z^(Real.logb Z Y-Real.logb Z N)=Y/N :=by
  rw [Real.rpow_sub (zero_lt_one.trans hZ),
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hY,
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hN]

theorem divisor_reflection_range {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(L Y)(hwidth:s.width≤L)(hY:1≤Y)
    (D:Finset (Ideal O))(hD:D∈(CompletedGauss.primeSupport s.puncture).powerset):
    let a:=Real.logb Z Y-Real.logb Z ((∏P∈D,P).absNorm:ℝ);
    -Bmask≤a ∧ s.width≤ L+Bmask +a ∧
      Z^a=Y/ (∏P∈D,P).absNorm :=by
  dsimp only
  obtain ⟨hn,hcap⟩:=divisor_norm s D hD
  have hlogN:Real.logb Z ((∏P∈D,P).absNorm)≤Bmask:=
    (Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hn)).mpr hcap
  have hlogY:=Real.logb_nonneg hZ hY
  grind [divided_scale_power]
