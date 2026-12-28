module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorSupportedWitness
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCountEndpoint

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorAdaptiveCutoff

open HeckeDetectorRowCount

variable (δ q : ℝ)

def cutoff  :=
  if δ≤5/6 then Endpoint.balancedCutoff δ (1/2-min (1/2) (max 0 (q/δ))) else 3/2

theorem cutoff_bounds (hδ : 0≤δ) : 1≤cutoff δ q ∧ cutoff δ q≤3/2 := by
  unfold cutoff
  split_ifs with hd
  · exact balanced_cutoff_bounds hδ hd (le_min (by norm_num) (le_max_left _ _)) (min_le_left _ _)
  · norm_num

theorem cutoff_eq_balanced (hδ : 0<δ) (hd : δ≤5/6)
    (hq : 0≤q) (hq' : q≤δ/2) :
    cutoff δ q=Endpoint.balancedCutoff δ (1/2-q/δ) := by
  simp only [cutoff,ite_eq_left hd,max_eq_right (div_nonneg hq hδ.le),min_eq_right (show q/δ≤1/2 from (div_le_iff₀ hδ).mpr (by linarith))]

theorem cutoff_eq_high (hδ : 5/6<δ) : cutoff δ q=3/2 := by
  simp only [cutoff,ite_eq_right (not_le_of_gt hδ)]
