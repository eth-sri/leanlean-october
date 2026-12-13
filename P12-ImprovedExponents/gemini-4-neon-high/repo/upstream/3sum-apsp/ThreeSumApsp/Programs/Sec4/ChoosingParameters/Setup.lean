module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Contracts
public import ThreeSumApsp.Programs.Sec4.Theorem30.Memory
public import ThreeSumApsp.Sec4.Corollary31
public import ThreeSumApsp.Util.Ceil

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def logFour (D₀ : ℕ) : ℕ := Nat.clog 4 D₀
def paddedXAt (fr : ℕ) : ℕ := fr + 3
def paddedYAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀)
def blockAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀) + N * D (logFour D₀)

def query31Body : Stmt :=
  .ite (M (v 6) =' k 1) (.call Proc.queryAt [v 0, v 1, M (v 6 +' k 1)] 0) (.call Proc.ipAt [v 0, v 1, v 2, v 3, v 4, v 5] 0)

theorem abs_padInnerCols_le {N D₀ D' : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {U : ℤ}
    (h : ∀ i j, |X i j| ≤ U) (hU : 0 ≤ U) (i : Fin N) (j : Fin D') : |padInnerCols D' X i j| ≤ U := by
  unfold padInnerCols; split_ifs; exact h _ _; simpa using hU

theorem abs_padInnerRows_le {N D₀ D' : ℕ} {Y : Matrix (Fin D₀) (Fin N) ℤ} {U : ℤ}
    (h : ∀ i j, |Y i j| ≤ U) (hU : 0 ≤ U) (i : Fin D') (j : Fin N) : |padInnerRows D' Y i j| ≤ U := by
  unfold padInnerRows; split_ifs; exact h _ _; simpa using hU

theorem le_D_logFour (D₀ : ℕ) : D₀ ≤ D (logFour D₀) := Nat.le_pow_clog (by norm_num) D₀
theorem ceil_logb_four (D₀ : ℕ) : ⌈Real.logb 4 (D₀ : ℝ)⌉₊ = logFour D₀ := by simpa [logFour] using Real.natCeil_logb_natCast 4 D₀
theorem logFour_le_four_mul {D₀ : ℕ} (hD : 1 ≤ D₀) : logFour D₀ ≤ 4 * D₀ :=
  le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_clog_le_mul (b := 4) (by norm_num) hD)
theorem two_le_of_clog {D₀ : ℕ} (h : 1 ≤ logFour D₀) : 2 ≤ D₀ := by
  by_contra hc; have : logFour D₀ = 0 := Nat.clog_of_right_le_one (by omega) 4; omega

end Light.Sec4
