module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowBands

public section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceGeometry

open CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceDivisors

local notation "O"=>HeckeFamily.O

theorem actual_deleted_gates {Z Bmask bΦ }(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(hB:0≤Bmask)(Mcap L X₁ X₂ xi)
    (hwidth:s.width≤Mcap)(hL:Mcap+Bmask+xi≤L)
    (hX₁:0<X₁)(hX₂:0<X₂)(hxi:0≤xi)(hxiM:xi≤s.width/6)
    (hlarge:s.width/4≤Real.logb Z (X₁*X₂))
    (D₁ D₂:Finset (Ideal O))
    (hD₁:D₁∈(CompletedGauss.primeSupport s.puncture).powerset)
    (hD₂:D₂∈(CompletedGauss.primeSupport s.puncture).powerset):
    let short:=s.width/4-Real.logb Z ((∏P∈D₁,P).absNorm);
    let along:=Real.logb Z (X₁*X₂)-s.width/4-Real.logb Z ((∏P∈D₂,P).absNorm);
    Z^short=comparisonFirst Z s.width/ (∏P∈D₁,P).absNorm ∧
    Z^along=comparisonSecond Z s.width X₁ X₂/ (∏P∈D₂,P).absNorm ∧
    short≤s.width/4 ∧ short≤L ∧ -Bmask≤along ∧
    s.width≤Mcap+Bmask+along ∧ max 0 (s.width-along+xi)≤L ∧
    (along≤L ∧ length Z (Z^short)+length Z (Z^along)≤5*s.width/6 ∨
      0<along ∧ max 0 (s.width-along+xi)+length Z (Z^short)≤5*s.width/6) :=by
  dsimp only
  have hZ0 := zero_lt_one.trans hZ
  obtain ⟨hn₁,hc₁⟩:=divisor_norm s D₁ hD₁
  obtain ⟨hn₂,hc₂⟩:=divisor_norm s D₂ hD₂
  have hl₁:=Real.logb_nonneg hZ hn₁
  have hl₂:=Real.logb_nonneg hZ hn₂
  have hu₂:Real.logb Z ((∏P∈D₂,P).absNorm)≤Bmask:=
    (Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hn₂)).mpr hc₂
  have hM:=s.width_nonneg
  refine ⟨by
      rw [Real.rpow_sub hZ0,Real.rpow_logb hZ0 hZ.ne' (zero_lt_one.trans_le hn₁)]
      rfl,by
      rw [Real.rpow_sub hZ0,Real.rpow_sub hZ0,
        Real.rpow_logb hZ0 hZ.ne' (mul_pos hX₁ hX₂),
        Real.rpow_logb hZ0 hZ.ne' (zero_lt_one.trans_le hn₂)]
      rfl,by linarith,by linarith,by linarith,by linarith,
    max_le (by linarith) (by linarith),?_⟩
  have hlen (v:ℝ):length Z (Z^v)=max 0 v:=by
    rcases le_total 0 v with hv|hv
    · rw [length, max_eq_right (Real.one_le_rpow hZ.le hv),
        Real.logb_rpow hZ0 hZ.ne',max_eq_right hv]
    · rw [length,max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hZ.le hv),
        Real.logb_one,max_eq_left hv]
  grind
