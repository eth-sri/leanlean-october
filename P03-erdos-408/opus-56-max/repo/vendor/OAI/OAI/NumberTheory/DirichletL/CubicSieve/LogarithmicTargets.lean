module

public import OAI.NumberTheory.DirichletL.Eisenstein.GreenIdentity

@[expose] public noncomputable section

namespace OAI

open Complex ShortDraftLatticeCount Set

namespace CubicEisenstein

variable (s : ℂ)

section
variable (r : CuspCosets) (j : Fin 3) (p : SpatialCoordinates)

def smoothFirstCoefficient  :=
  smoothSummand s r p*s* rowLogD (embeddedRow r) p j

def smoothSecondCoefficient  :=
  smoothSummand s r p*(s^2* rowLogD (embeddedRow r) p j ^2+s* rowLogDD (embeddedRow r) p j)

end

lemma spatial_summable_derivative_bounds (hs : 2<s.re)
    (p) (hv : 0<p 2) :
    ∃ U, IsOpen U ∧ p∈U ∧
      ∃ M₀ M₁ M₂,
      Summable M₀ ∧ Summable M₁ ∧ Summable M₂ ∧
      ∀q∈U, 0<q 2 ∧ ∀r,
        ‖smoothSummand s r q‖≤M₀ r ∧ ∀j,
        ‖smoothFirstCoefficient s r j q‖≤M₁ r ∧
        ‖smoothSecondCoefficient s r j q‖≤M₂ r := by
  let deltaLoss : ℝ := p 2/2
  have hδ : 0<deltaLoss := by positivity
  let path := clampedCoordinates deltaLoss hδ
  let C := rowBound (coordinateSection (path p))+1
  let U : Set SpatialCoordinates := {q | deltaLoss<q 2 ∧ rowBound (coordinateSection (path q))<C}
  obtain ⟨M,hM,hMnonneg,hbound⟩ := coordinate_summable_majorant C s.re s.re (by
      linarith [rowBound_pos (coordinateSection (path p))]) hs hs
  let c₁ := ‖s‖*(1/deltaLoss)
  let c₂ := ‖s‖^2*(1/deltaLoss)^2 + ‖s‖*(7/deltaLoss^2)
  refine ⟨U,(isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_coordinate_rowBound.comp (continuous_clampedCoordinates deltaLoss hδ)) continuous_const),by grind,M,fun r => M r*c₁,fun r => M r*c₂,hM,hM.mul_right _,hM.mul_right _,?_⟩
  intro q hq
  have hpos := lt_trans hδ hq.1
  refine ⟨hpos,fun r => ?_⟩
  have hm : ‖smoothSummand s r q‖≤M r := by
    rw [smoothSummand_eq_clamped s r q deltaLoss hδ hq.1.le]
    exact hbound (path q,s) hq.2.le le_rfl le_rfl r
  have hfrac : 1 / q 2 ≤ 1/deltaLoss := one_div_le_one_div_of_le hδ hq.1.le
  have hfrac₂ : 7 / q 2 ^2 ≤ 7/deltaLoss^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hδ)
    nlinarith [hq.1]
  refine ⟨hm,fun j => ?_⟩
  rw [show smoothFirstCoefficient s r j q=deriv (axisSlice (smoothSummand s r) q j) (q j) by
      unfold axisSlice smoothSummand
      rw [deriv_const_mul_field]
      have hd := (row_axis_hasDerivAt s (embeddedRow r) (embeddedRow_ne_zero r) q hpos j).deriv
      unfold axisSlice at hd
      rw [hd]
      unfold smoothFirstCoefficient smoothSummand
      ring, show smoothSecondCoefficient s r j q=deriv (deriv (axisSlice (smoothSummand s r) q j)) (q j) by
      unfold axisSlice smoothSummand
      rw [deriv_const_mul_field',deriv_const_mul_field]
      have hd := (row_axis_hasDerivAt_deriv s (embeddedRow r) (embeddedRow_ne_zero r) q hpos j).deriv
      unfold axisSlice at hd
      rw [hd]
      unfold smoothSecondCoefficient smoothSummand
      ring]
  constructor
  · apply (norm_smooth_axis_deriv s r q hpos j).trans
    apply mul_le_mul hm _ (by positivity) (hMnonneg r)
    exact mul_le_mul_of_nonneg_left hfrac (norm_nonneg s)
  · apply (norm_smooth_axis_deriv2 s r q hpos j).trans
    apply mul_le_mul hm _ (by positivity) (hMnonneg r)
    dsimp [c₂]
    gcongr
