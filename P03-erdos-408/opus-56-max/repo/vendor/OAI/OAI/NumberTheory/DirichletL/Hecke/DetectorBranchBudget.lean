module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCountOptimization

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorBranchBudget

open HeckeDetectorRowCount

def commonLoss (ε εm mesh ν : ℝ)  := 154*ε+εm+mesh+ν

theorem no_slot_inverse_loss (r δ ε εm mesh ν)
    (hε : 0≤ε) (hm : 0≤mesh) (hν : 0≤ν) :
    max 1 ((1+5*r)/6)-δ*r+2*ε+εm≤
      max 1 ((1+5*r)/6)-δ*r+commonLoss ε εm mesh ν := by
  unfold commonLoss
  linarith

theorem no_slot_plain_loss (m δ ε εm mesh ν)
    (hε : 0≤ε) (hm : m≤1/2+75*ε) (hmesh : 0≤mesh) (hν : 0≤ν) :
    max 1 (2*m)-2*δ*m+4*ε+εm≤1-2*δ*m+commonLoss ε εm mesh ν := by
  have hx : max 1 (2*m)≤1+150*ε := by grind
  unfold commonLoss
  linarith

theorem inverse_marked_loss (r δ x ε εm mesh ν)
    (hδ : 0≤δ) (hδ1 : δ≤1) (_hx : 0≤x) (hx1 : x≤1/2)
    (hε : 0≤ε) (hmesh : 0≤mesh) (hν : 0≤ν) :
    1-δ*r-2*(δ*x)*((1-r)/2-ν)+2*ε+δ*mesh+εm≤
      inverseExponent δ x r+commonLoss ε εm mesh ν := by
  unfold inverseExponent commonLoss
  nlinarith [mul_le_mul_of_nonneg_right hδ1 hmesh, mul_le_mul_of_nonneg_right (show 2*(δ*x)≤1 by nlinarith) hν]

theorem inverse_requested_capacity (r ν : ℝ) (hr : 23/37≤r) (_hr1 : r<1)
    (hν : 0<ν) (hνcap : ν<(1-r)/2) :
    0≤(1-r)/2-ν ∧ (1-r)/2-ν≤7/37 ∧
      r+2*((1-r)/2-ν)<1 ∧ 2*r+8*((1-r)/2-ν)<3 := by
  grind
