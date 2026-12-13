module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)

section
variable (Z M ell A t V j eta : ℝ) (d : BlockIndex)

def actualCellRowExponent : ℝ :=
  childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta

def actualCellRowRadius : ℝ :=
  Z^actualCellRowExponent Z M ell A t V j eta d

end

theorem actual_cell_radius_nonnegative_on_keys {ι : Type*} [DecidableEq ι]
    (p : ι→Eis) [MaximalSpans p]
    {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
    (Z M ell A t V j eta : ℝ) (hZ : 1<Z)
    (hrows : ∀d,∀x∈cell p source d,x.second.frequency∈nonzeroChildFrequencyBall (actualSecondMultiplier p x)
      (actualCellRowRadius Z M ell A t V j eta d)) :
    ∀d∈keys p source,0≤actualCellRowExponent Z M ell A t V j eta d := by
  intro d hd
  obtain ⟨x,hx⟩ := mem_keys_iff p source d |>.mp hd
  exact Real.rpow_le_rpow_left_iff hZ |>.mp <| by simpa only [Real.rpow_zero,actualCellRowRadius] using (actual_second_row_radius_one p (cell p source d)
    (actualCellRowRadius Z M ell A t V j eta d) ⟨x,hx⟩ <| hrows d)

end OAI.SevenEighths.InverseMoment
