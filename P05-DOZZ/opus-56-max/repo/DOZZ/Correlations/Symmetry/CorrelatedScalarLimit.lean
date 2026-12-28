module

public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace DOZZ.Proofs

/-- Logarithm has Lipschitz constant one when both arguments are at least one. -/
theorem abs_log_sub_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  have bound {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
      Real.log u - Real.log v ≤ |u - v| := by
    have hvp  := lt_of_lt_of_le zero_lt_one hv
    calc
      _ ≤ _ := (Real.log_div (lt_of_lt_of_le zero_lt_one hu).ne' hvp.ne').symm.trans_le (Real.log_le_sub_one_of_pos (by positivity))
      _ ≤ _ := Eq.trans_le (by field_simp) ((div_le_div_of_nonneg_right (le_abs_self _) hvp.le).trans (div_le_self (abs_nonneg _) hv))
  grind

/-- Uniform first-order pin correction on the unit insertion disk, including centers
at norm two. This is the quantitative covariance correction in source `boundY`. -/
theorem offCenter_pin_potential_bound {z u : ℂ} (hz : 2 ≤ ‖z‖) (hu : ‖u‖ ≤ 1) :
    |Real.log ‖z + u‖ - Real.log ‖z‖| ≤ ‖u‖ := by
  apply (abs_log_sub_le (by grind [norm_sub_norm_le, sub_add_cancel_left, norm_neg]) (by linarith)).trans
  grind [add_sub_cancel_left, abs_norm_sub_norm_le]

/-- Correlated real differences preserve convergence in probability. -/
theorem tendstoInMeasure_sub_same_space {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι} {f g : ι → Ω → ℝ} {F G : Ω → ℝ} (hf : TendstoInMeasure P f l F) (hg : TendstoInMeasure P g l G) :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => F ω - G ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hhalf  := half_pos hε
  have ht : Tendsto (fun i => P {ω | ε / 2 ≤ ‖f i ω - F ω‖} +
      P {ω | ε / 2 ≤ ‖g i ω - G ω‖}) l (𝓝 0) := by
    simpa using (hf _ hhalf).add (hg _ hhalf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht fun _ => bot_le
  intro i
  exact LE.le.trans (by
          apply measure_mono
          intro ω hω
          by_contra hnot
          have hn := not_or.mp hnot
          have heq : (f i ω - g i ω) - (F ω - G ω) =
              (f i ω - F ω) - (g i ω - G ω) := by ring
          grind [norm_sub_le]) (measure_union_le ..)

end DOZZ.Proofs
