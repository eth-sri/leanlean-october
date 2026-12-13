module

public import ThreeSumApsp.Programs.Sec2.Theorem5.AllInstances.Program
public import ThreeSumApsp.Programs.Sec4.Theorem30.Routines
public import ThreeSumApsp.Programs.Sec4.Theorem30.Query

@[expose] public section

namespace Light.Sec4

def base58 : Program :=
  Sec2.programThin ++ List.replicate 11 .skip ++ procs40 ++ [.skip, queryAtBody, .skip, .skip]

theorem length_base58 : base58.length = 58 := rfl

theorem at_base58 {p : ℕ} {body : Stmt} (h : base58[p]? = some body) (R : Program) :
    (base58 ++ R)[p]? = some body :=
  getElem?_append_of_eq_some h R

def cShared30 : ℕ := 12 * Sec2.cShared5 + 600

theorem has40_base58 (R : Program) : Has40 (base58 ++ R) := by
  have h := has40_of_append (A := Sec2.programThin ++ List.replicate 11 .skip)
    (B := [.skip, queryAtBody, .skip, .skip] ++ R) rfl
  rwa [← List.append_assoc] at h

end Light.Sec4
