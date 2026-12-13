module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Parameters
public import ThreeSumApsp.Programs.Sec4.Theorem30.Areas
public import ThreeSumApsp.Programs.Sec4.Theorem30.Offline

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : ℕ) : ℤ :=
  if h : I < N ∧ J < N then (X * Y) ⟨I, h.1⟩ ⟨J, h.2⟩ else 0

namespace Offline32
abbrev Size : ℕ := 0
abbrev Dim : ℕ := 1
abbrev Count : ℕ := 2
abbrev MatX : ℕ := 4
abbrev MatY : ℕ := 5
abbrev Rows : ℕ := 6
abbrev Cols : ℕ := 7
abbrev Out : ℕ := 8
abbrev Free : ℕ := 9
abbrev Pos : ℕ := 10
abbrev Res : ℕ := 11
end Offline32

def offlineAsk32 : Stmt :=
  .call Proc.query31 [M (v 6 +' v 10), M (v 7 +' v 10), v 0, v 1, v 4, v 5, v 9] 11 ;; .store (v 8 +' v 10) (v 11)

structure OfflineInput32 {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY aI aJ out fr : ℕ) (WI WJ : List ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : SegN μ aI WI
  cols : SegN μ aJ WJ
  length_eq : WJ.length = WI.length
  rows_lt : ∀ I ∈ WI, I < N
  cols_lt : ∀ J ∈ WJ, J < N
  rows_le : aI + WI.length ≤ fr
  cols_le : aJ + WI.length ≤ fr
  out_le : out + WI.length ≤ fr
  out_matX : Apart out WI.length aX (N * D₀)
  out_matY : Apart out WI.length aY (D₀ * N)
  out_rows : Apart out WI.length aI WI.length
  out_cols : Apart out WI.length aJ WI.length

end Light.Sec4
