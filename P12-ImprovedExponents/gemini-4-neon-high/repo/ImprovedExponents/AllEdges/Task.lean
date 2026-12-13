module

public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Programs.Sec3.Theorem17.Witnesses.Scan

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec

structure AeInst : Type where
  n : ℕ
  U : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  out : ℕ
  AB : List ℤ
  BC : List ℤ
  AC : List ℤ

structure AeInst.Pre (x : AeInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenAB : x.AB.length = x.n * x.n
  lenBC : x.BC.length = x.n * x.n
  lenAC : x.AC.length = x.n * x.n
  segAB : Seg μ x.ab x.AB
  segBC : Seg μ x.bc x.BC
  segAC : Seg μ x.ac x.AC
  leAB : AbsLe x.AB x.U
  leBC : AbsLe x.BC x.U
  leAC : AbsLe x.AC x.U
  belowAB : x.ab + x.n * x.n ≤ fr
  belowBC : x.bc + x.n * x.n ≤ fr
  belowAC : x.ac + x.n * x.n ≤ fr
  belowOut : x.out + x.n * x.n ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.out (x.n * x.n)
  apartBC : Apart x.bc (x.n * x.n) x.out (x.n * x.n)
  apartAC : Apart x.ac (x.n * x.n) x.out (x.n * x.n)

def AeInst.tri (x : AeInst) : TriInst := ⟨x.n, x.U, x.ab, x.bc, x.ac, x.AB, x.BC, x.AC⟩

noncomputable def aeFlags (n : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    flag (∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0)

@[simp] theorem length_aeFlags (n : ℕ) (AB BC AC : List ℤ) :
    (aeFlags n AB BC AC).length = n * n := by simp [aeFlags]

theorem aeFlags_getD {n : ℕ} (AB BC AC : List ℤ) {q : ℕ} (hq : q < n * n) :
    (aeFlags n AB BC AC).getD q 0 =
      flag (∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0) := by
  simp [aeFlags, List.getD_eq_getElem?_getD, hq]

theorem aeFlags_getD_eq_bit_scanHit {n : ℕ} (AB BC AC : List ℤ) {a b : ℕ} (ha : a < n)
    (hb : b < n) :
    (aeFlags n AB BC AC).getD (a * n + b) 0 = bit (scanHit n AB BC AC a b 0 n) := by
  rw [aeFlags_getD _ _ _ (Nat.mul_add_lt_mul ha hb), Nat.mul_add_div_of_lt hb,
    Nat.mul_add_mod_of_lt hb, ← flag_eq_bit]
  simp [scanHit]

noncomputable def aeTask : Task where
  Inst := AeInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.out]
  Pre := AeInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (aeFlags x.n x.AB x.BC x.AC) ∧ KeptBut μ μ' fr x.out (x.n * x.n)

end ImprovedExponents.AllEdges
