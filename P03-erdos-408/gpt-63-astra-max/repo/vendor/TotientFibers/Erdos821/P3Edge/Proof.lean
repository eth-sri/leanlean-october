module

public import Erdos821.P3Edge.ColumnBound

@[expose] public noncomputable section
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph Erdos821.S2Core

theorem memoryEdgeAbsoluteTask_holds (F : FixedData) (r : MemoryParameters F) :
    MemoryEdgeAbsoluteTask F r := by
  intro m C₁
  obtain ⟨Ca_row, hrow⟩ := row_tsum_le F r m C₁
  obtain ⟨Ca_col, hcol⟩ := col_tsum_le F r m C₁
  let Ca := max Ca_row Ca_col
  refine ⟨Ca, fun J => ?_⟩
  obtain ⟨x₀_row, hrow_J⟩ := hrow J
  obtain ⟨x₀_col, hcol_J⟩ := hcol J
  let xfact := 10 * (taylorTerms F |>.factorial : ℝ)
  let x₀ := max (max 3 <| Real.exp xfact) <| max x₀_row x₀_col
  refine ⟨x₀, fun x hx P hP A hA theta i => ?_⟩
  have hx_base := le_trans (le_max_left _ _) hx
  have hx3 := le_trans (le_max_left _ _) hx_base
  have hx_rc := le_trans (le_max_right _ _) hx
  have hx_row := le_trans (le_max_left _ _) hx_rc
  have hx_col := le_trans (le_max_right _ _) hx_rc
  have hL1 := one_lt_L hx3 |>.le
  have hL10 : 10 * (taylorTerms F |>.factorial : ℝ) ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) <| le_trans (le_max_right _ _) hx_base
    rwa [Real.log_exp] at hlog
  have hCa_col : L x ^ Ca_col ≤ L x ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL1 <| le_max_right _ _
  have htilted_nn :=
    fun g p => tiltedMu_pos hL1 hP (N x) rfl hL10 g p |>.le
  refine ⟨fun s => ⟨row_summable F r A (N x) theta i s, ?_⟩,
    fun t => ⟨col_summable F r A (N x) theta i t, ?_⟩⟩
  · calc _
        ≤ _ := hrow_J x hx_row P hP A hA theta i s
      _ ≤ _ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 <| le_max_left _ _) <| memoryWeight_nonneg r s
  · have hmass_nn :=
      memoryMass_nonneg F J (N x) (fun g => V_pos_of_adm hP g) htilted_nn t
    exact le_trans (hcol_J x hx_col P hP A hA theta i t)
      <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa_col hmass_nn) <| memoryWeight_nonneg r t

end Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Edge in
theorem Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof (F : FixedData) (r : MemoryParameters F) :
    Erdos821.S2Core.MemoryEdgeAbsoluteTask F r :=
  memoryEdgeAbsoluteTask_holds F r
