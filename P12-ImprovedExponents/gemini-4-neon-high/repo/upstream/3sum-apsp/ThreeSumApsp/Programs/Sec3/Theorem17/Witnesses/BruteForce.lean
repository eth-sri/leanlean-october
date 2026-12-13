module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Witnesses.Scan

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

namespace Brute
abbrev Size : ℕ := 0
abbrev Bound : ℕ := 1
abbrev AdrAB : ℕ := 2
abbrev AdrBC : ℕ := 3
abbrev AdrAC : ℕ := 4
abbrev Free : ℕ := 5
abbrev VtxA : ℕ := 6
abbrev VtxB : ℕ := 7
abbrev Hit : ℕ := 8
abbrev Res : ℕ := 9
end Brute

def tBrute (n : ℕ) : ℕ := 100 * n ^ 3 + 100

def bruteNeed (_n U : ℕ) : Need := ⟨3 * U + 1, 0, 1⟩

theorem _root_.Light.TriInst.Pre.weights {lim : Limits} {d : ℕ} {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Weights lim μ x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC where
  hw := hok.space
  hU := by exact_mod_cast hok.word
  arrAB := ⟨hpre.lenAB, hpre.segAB, hpre.leAB, hpre.belowAB.trans hok.cells⟩
  arrBC := ⟨hpre.lenBC, hpre.segBC, hpre.leBC, hpre.belowBC.trans hok.cells⟩
  arrAC := ⟨hpre.lenAC, hpre.segAC, hpre.leAC, hpre.belowAC.trans hok.cells⟩

end Light.Sec3
