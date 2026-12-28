module

public import PottsDiscontinuity.Torus.DiamondGraph

/-!
# Sizes of the actual diamond-torus vertex and indexed edge carriers
-/

@[expose] public section

open PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- One horizontal translation exchanges the two face colours. -/
def faceFlipEquiv (hN : Even N) (c : Bool) : FaceVertex N M c ≃ FaceVertex N M (!c) where
  toFun v := ⟨(nxt v.val.1, v.val.2), by grind [checker_nxt_x]⟩
  invFun v := ⟨(prv v.val.1, v.val.2), by grind [checker_prv_x]⟩
  left_inv v := by
    grind
  right_inv v := by
    grind

/-- Each of the primal and dual graphs has exactly NM/2 face vertices. -/
theorem card_faceVertex (hN : Even N) (c : Bool) :
    Fintype.card (FaceVertex N M c) = N * M / 2 := by
  classical
  have heq : Fintype.card _ = Fintype.card (FaceVertex N M false) :=
    Fintype.card_congr (faceFlipEquiv hN true)
  have hc : Fintype.card (FaceVertex N M false) =
      N * M - Fintype.card (FaceVertex N M true) := by
    have h := Fintype.card_subtype_compl fun v : Fin N × Fin M => checker v = true
    grind [Fintype.card_prod, Fintype.card_fin]
  have hle : Fintype.card (FaceVertex N M true) ≤ N * M := by
    omega
  have ht : Fintype.card (FaceVertex N M true) = N * M / 2 := by omega
  cases c
  all_goals omega

end PottsDiscontinuity.Torus
