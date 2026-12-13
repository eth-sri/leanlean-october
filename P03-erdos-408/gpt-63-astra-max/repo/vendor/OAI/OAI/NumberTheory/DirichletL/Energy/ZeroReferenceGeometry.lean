module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowChild

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceGeometry
open scoped Classical
open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands
open CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceDivisors

lemma low_or_reflected (M short along xi:ℝ)(hM:0≤M)(hs:short≤M/4)(_hxi:0≤xi)
    (hxiM:xi≤M/6):
    max 0 short+max 0 along≤5*M/6 ∨
      0<along ∧ max 0 (M-along+xi)+max 0 short≤5*M/6:=by
  grind

theorem actual_deleted_gates {Z Bmask bΦ:ℝ}(s:NaturalState Z Bmask bΦ)
    (hZ:1<Z)(hB:0≤Bmask)(Mcap L X₁ X₂ xi:ℝ)
    (hwidth:s.width≤Mcap)(hL:Mcap+Bmask+xi≤L)
    (hX₁:0<X₁)(hX₂:0<X₂)(hxi:0≤xi)(hxiM:xi≤s.width/6)
    (hlarge:s.width/4≤Real.logb Z (X₁*X₂))
    (D₁ D₂:HeckeIdeals)
    (hD₁:D₁∈(CompletedGauss.primeSupport s.puncture).powerset)
    (hD₂:D₂∈(CompletedGauss.primeSupport s.puncture).powerset):
    let short:=s.width/4-Real.logb Z 𝒩 (∏P∈D₁,P);
    let along:=Real.logb Z (X₁*X₂)-s.width/4-Real.logb Z 𝒩 (∏P∈D₂,P);
    Z^short=comparisonFirst Z s.width/𝒩 (∏P∈D₁,P) ∧
    Z^along=comparisonSecond Z s.width X₁ X₂/𝒩 (∏P∈D₂,P) ∧
    short≤s.width/4 ∧ short≤L ∧ -Bmask≤along ∧
    s.width≤Mcap+Bmask+along ∧ max 0 (s.width-along+xi)≤L ∧
    (along≤L ∧ length Z (Z^short)+length Z (Z^along)≤5*s.width/6 ∨
      0<along ∧ max 0 (s.width-along+xi)+length Z (Z^short)≤5*s.width/6):=by
  dsimp only
  have hZ0 :=zero_lt_one.trans hZ
  obtain ⟨hn₁,hc₁⟩:=divisor_norm s D₁ hD₁
  obtain ⟨hn₂,hc₂⟩:=divisor_norm s D₂ hD₂
  have hl₁:=Real.logb_nonneg hZ hn₁
  have hl₂:=Real.logb_nonneg hZ hn₂
  have hu₂ :=
    Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hn₂) |>.mpr hc₂
  have hM:=s.width_nonneg
  have hL0:0≤L:=by linarith
  have he₁:Z^(s.width/4-Real.logb Z 𝒩 (∏P∈D₁,P))=
      comparisonFirst Z s.width/𝒩 (∏P∈D₁,P):=by
    rw [Real.rpow_sub hZ0,Real.rpow_logb hZ0 hZ.ne' <| zero_lt_one.trans_le hn₁]
    rfl
  refine ⟨he₁,by
    rw [Real.rpow_sub hZ0,Real.rpow_sub hZ0,
      Real.rpow_logb hZ0 hZ.ne' <| mul_pos hX₁ hX₂,
      Real.rpow_logb hZ0 hZ.ne' <| zero_lt_one.trans_le hn₂]
    rfl,by linarith,by linarith,by linarith,by linarith,
    max_le hL0 <| by linarith,?_⟩
  have hlen (v:ℝ):length Z (Z^v)=max 0 v:=by
    rcases le_total 0 v with hv|hv
    · rw [length, max_eq_right <| Real.one_le_rpow hZ.le hv,
        Real.logb_rpow hZ0 hZ.ne',max_eq_right hv]
    · rw [length,max_eq_left <| Real.rpow_le_one_of_one_le_of_nonpos hZ.le hv,
        Real.logb_one,max_eq_left hv]
  grind

end OAI.SevenEighths.CenteredMomentEnergyZeroReferenceGeometry
