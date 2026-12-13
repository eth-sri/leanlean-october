module
public import Glennie.Compact.FlowFamily
public import Glennie.Compact.Affine20.Chart
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section
namespace Glennie.Compact.ChartTransfer
open Glennie.Compact.Affine20 Glennie.Compact.FlowFamily
noncomputable section
set_option autoImplicit false

private theorem ext3_sum (x y : ℝ) : ext3 x y 0 + ext3 x y 1 + ext3 x y 2 = 0 := by
  simp [ext3]

private theorem lift4_row_sum (a b c d : ℝ) (i : Fin 3) :
    lift4 a b c d i 0 + lift4 a b c d i 1 + lift4 a b c d i 2 = 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [lift4, ext3] <;> ring

private theorem lift4_col_sum (a b c d : ℝ) (j : Fin 3) :
    lift4 a b c d 0 j + lift4 a b c d 1 j + lift4 a b c d 2 j = 0 :=
  ext3_sum _ _

theorem decode20_inDomain (v : Fin 20 → ℝ) : InDomain (decode20 v) where
  P_row i := by dsimp [decode20, decP]; linarith [lift4_row_sum (v 0) (v 1) (v 2) (v 3) i]
  P_col j := by dsimp [decode20, decP]; linarith [lift4_col_sum (v 0) (v 1) (v 2) (v 3) j]
  Q_row j := by dsimp [decode20, decQ]; linarith [lift4_row_sum (v 4) (v 5) (v 6) (v 7) j]
  Q_col k := by dsimp [decode20, decQ]; linarith [lift4_col_sum (v 4) (v 5) (v 6) (v 7) k]
  R_row k := by dsimp [decode20, decR]; linarith [lift4_row_sum (v 8) (v 9) (v 10) (v 11) k]
  R_col i := by dsimp [decode20, decR]; linarith [lift4_col_sum (v 8) (v 9) (v 10) (v 11) i]
  C_k i j := by
    have hm : lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i j 0 +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i j 1 +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i j 2 = 0 := by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [lift8, ext3] <;> ring
    dsimp [decode20, decC, decQ, decR]
    linarith [hm, lift4_row_sum (v 4) (v 5) (v 6) (v 7) j, lift4_col_sum (v 8) (v 9) (v 10) (v 11) i]
  C_i j k := by
    have hm : lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) 0 j k +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) 1 j k +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) 2 j k = 0 := ext3_sum _ _
    dsimp [decode20, decC, decP, decR]
    linarith [hm, lift4_col_sum (v 0) (v 1) (v 2) (v 3) j, lift4_row_sum (v 8) (v 9) (v 10) (v 11) k]
  C_j k i := by
    have hm : lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i 0 k +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i 1 k +
        lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i 2 k = 0 := by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [lift8, ext3] <;> ring
    dsimp [decode20, decC, decP, decQ]
    linarith [hm, lift4_row_sum (v 0) (v 1) (v 2) (v 3) i, lift4_col_sum (v 4) (v 5) (v 6) (v 7) k]

theorem encode20_decode20 (v : Fin 20 → ℝ) : encode20 (decode20 v) = v := by
  funext n; fin_cases n <;>
    simp [encode20, centred, decode20, decC, decP, decQ, decR, lift8, lift4, ext3] <;> ring

def cRow (L : Ledger54) : Fin 20 → ℝ := fun r =>
  L.1 (rowIndex r).1 (rowIndex r).2.1 (rowIndex r).2.2

def rowsOf (v : Fin 20 → ℝ) : Fin 20 → ℝ := cRow (decode20 v)

theorem rowsOf_encode20 (L : Ledger54) (h : InDomain L) : rowsOf (encode20 L) = cRow L :=
  funext fun r => decC_encode L h _ _ _

theorem continuous_rowsOf : Continuous rowsOf :=
  continuous_pi fun r => by
    fin_cases r <;> dsimp [rowsOf, cRow, decode20, decC, decP, decQ, decR, lift8, lift4, ext3,
      rowIndex] <;> fun_prop

def chartVec (c : Fin 20 → ℝ) : Fin 20 → ℝ :=
  ![c 0 + c 1 + c 2 - 1 / 3,
    c 3 + c 4 + c 5 - 1 / 3,
    c 8 + c 9 + c 10 - 1 / 3,
    c 11 + c 12 + c 13 - 1 / 3,
    c 0 + c 8 + c 16 - 1 / 3,
    c 1 + c 9 + c 17 - 1 / 3,
    c 3 + c 11 + c 18 - 1 / 3,
    c 4 + c 12 + c 19 - 1 / 3,
    c 0 + c 3 + c 6 - 1 / 3,
    c 8 + c 11 + c 14 - 1 / 3,
    c 1 + c 4 + c 7 - 1 / 3,
    c 9 + c 12 + c 15 - 1 / 3,
    c 0 - ((c 0 + c 1 + c 2) + (c 0 + c 8 + c 16) + (c 0 + c 3 + c 6)) / 3 + 2 / 9,
    c 1 - ((c 0 + c 1 + c 2) + (c 1 + c 9 + c 17) + (c 1 + c 4 + c 7)) / 3 + 2 / 9,
    c 3 - ((c 3 + c 4 + c 5) + (c 3 + c 11 + c 18) + (c 0 + c 3 + c 6)) / 3 + 2 / 9,
    c 4 - ((c 3 + c 4 + c 5) + (c 4 + c 12 + c 19) + (c 1 + c 4 + c 7)) / 3 + 2 / 9,
    c 8 - ((c 8 + c 9 + c 10) + (c 0 + c 8 + c 16) + (c 8 + c 11 + c 14)) / 3 + 2 / 9,
    c 9 - ((c 8 + c 9 + c 10) + (c 1 + c 9 + c 17) + (c 9 + c 12 + c 15)) / 3 + 2 / 9,
    c 11 - ((c 11 + c 12 + c 13) + (c 3 + c 11 + c 18) + (c 8 + c 11 + c 14)) / 3 + 2 / 9,
    c 12 - ((c 11 + c 12 + c 13) + (c 4 + c 12 + c 19) + (c 9 + c 12 + c 15)) / 3 + 2 / 9]

theorem chartVec_rowsOf (v : Fin 20 → ℝ) : chartVec (rowsOf v) = v := by
  funext m
  fin_cases m <;> (
    dsimp [chartVec, rowsOf, cRow, decode20, rowIndex]
    simp only [decC, decP, decQ, decR, lift8, lift4, ext3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring)

def movedTriple (T : Fin 3 → Fin 3 → Albert) (s : Fin 20 → ℝ) : Fin 3 → Fin 3 → Albert :=
  fun a => movedFrame contextDirection contextDirection_isJordanDerivation
    contextDirection_traceFree T a s

theorem movedTriple_zero (T : Fin 3 → Fin 3 → Albert) : movedTriple T 0 = T :=
  funext fun a => movedFrame_zero contextDirection contextDirection_isJordanDerivation
    contextDirection_traceFree T a

theorem movedTriple_frame (T : Fin 3 → Fin 3 → Albert) (hT : ∀ a, Frame (T a))
    (s : Fin 20 → ℝ) (a : Fin 3) : Frame (movedTriple T s a) :=
  movedFrame_frame contextDirection contextDirection_isJordanDerivation
    contextDirection_traceFree T a (hT a) s

theorem cRow_ledger54_movedTriple (T : Fin 3 → Fin 3 → Albert) (s : Fin 20 → ℝ) :
    cRow (ledger54 (movedTriple T s)) = rowLedger T s := rfl

theorem rowsOf_encode20_movedTriple (T : Fin 3 → Fin 3 → Albert) (hT : ∀ a, Frame (T a))
    (s : Fin 20 → ℝ) :
    rowsOf (encode20 (ledger54 (movedTriple T s))) = rowLedger T s :=
  rowsOf_encode20 _ (ledger54_inDomain _ (movedTriple_frame T hT s))

theorem encode20_movedTriple_eq_chartVec (T : Fin 3 → Fin 3 → Albert) (hT : ∀ a, Frame (T a))
    (s : Fin 20 → ℝ) :
    encode20 (ledger54 (movedTriple T s)) = chartVec (rowLedger T s) := by
  rw [← rowsOf_encode20_movedTriple T hT s, chartVec_rowsOf]

end
end Glennie.Compact.ChartTransfer
