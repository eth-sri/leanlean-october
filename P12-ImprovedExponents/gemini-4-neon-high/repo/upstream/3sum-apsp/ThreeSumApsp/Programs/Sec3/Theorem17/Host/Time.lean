module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.FailedScans
public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Need

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem F_le_falsePositiveBound {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ} (hpre : x.Pre μ fr)
    (h : BigCase x.n D g) :
    (triOf x.n x.AB x.BC x.AC).F (chosenPrime x.n D x.AB x.BC x.AC)
      ≤ falsePositiveBound x.n x.U D :=
  Nat.le_floor (F_chosenPrime_le h.sixteen_le h.le_n hpre.U_pos hpre.leAB hpre.leBC hpre.leAC)

end Light.Sec3
