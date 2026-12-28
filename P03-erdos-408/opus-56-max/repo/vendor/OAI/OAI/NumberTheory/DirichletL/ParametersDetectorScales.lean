module

public import OAI.NumberTheory.DirichletL.ParametersSlotLengths

public section

namespace OAI.SevenEighths.Parameters

theorem exists_detector_scales (R rmin mesh dmin loss ellMin allowance J : ℝ)
    (hR : 0≤R) (hr : 0<rmin) (hm : 0<mesh) (hd : 0<dmin)
    (hl : 0<loss) (hell : 0<ellMin) (ha : 0<allowance) (hJ : 0≤J) :
    ∃ε e κ cost τ : ℝ,
      0<ε ∧ ε≤1/1000 ∧ ε<rmin*mesh ∧ ε≤allowance ∧
      0<e ∧ e<1/1000 ∧ e≤ellMin/4 ∧ e≤allowance ∧
      0<κ ∧ κ≤1 ∧ 0<cost ∧
      12*e*(22+2)+8*κ+2*cost≤ε/2 ∧
      8*e*R+κ≤ε ∧
      0<τ ∧ τ<dmin/2 ∧ 4*τ<dmin*cost ∧
      2*τ*(1+J)≤loss ∧ ∀eps : ℝ,0≤eps → eps≤1 → τ*(2+4*eps)<loss := by
  let ε := min (allowance/2) (min (rmin*mesh/2) (1/2000))
  have hεa : ε≤allowance/2 := min_le_left _ _
  have hεr : ε≤rmin*mesh/2 := by grind
  have hε1 : ε≤1/2000 := by grind
  let e := min (ε/(10000*(1+R))) (min (ellMin/4) (allowance/2))
  have he : 0<e := by positivity
  have hep : e*(10000*(1+R))≤ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have heR : 0≤e*R := mul_nonneg he.le hR
  let κ := ε/1000
  let cost := ε/1000
  have hk : 0<κ := by positivity
  have hc : 0<cost := by omega
  let τ := min (dmin*cost/16) (min (dmin/4) (loss/(4*(1+J+6))))
  have ht : 0<τ := by positivity
  have htc : τ≤dmin*cost/16 := min_le_left _ _
  have htd : τ≤dmin/4 := by grind
  have htJ : τ*(4*(1+J+6))≤loss := (le_div_iff₀ (by positivity)).mp (by grind)
  have hprod : 0≤τ*J := mul_nonneg ht.le hJ
  refine ⟨ε,e,κ,cost,τ,by positivity,by linarith,by nlinarith,by linarith,
    he,by nlinarith,by grind,by linarith,hk,?_,hc,?_,?_,ht,by linarith,?_,?_,?_⟩
  · grind
  · grind
  · grind
  · grind
  · nlinarith
  · intro eps heps heps1
    nlinarith [mul_le_mul_of_nonneg_left heps1 ht.le]
