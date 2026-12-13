module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Ceiling
public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.InnerProduct
public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Pad
public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Preprocessing
public import ThreeSumApsp.Programs.Sec4.Theorem30.Program

@[expose] public section

namespace Light.Sec4

def procs31 (G : RatParams) : List Stmt :=
  [copyBody, fillBody, log4Body, .skip, padXBody, ipAtBody, .skip, query31Body,
    .skip, .skip, .skip, .skip, .skip, .skip, ceilMulBody G.a G.b, ceilMulBody G.p G.q]

def program31 (G : RatParams) : Program := base58 ++ procs31 G

theorem program31_at (G : RatParams) (n : ℕ) {body : Stmt} (hn : 58 ≤ n := by norm_num)
    (h : (procs31 G)[n - 58]? = some body := by rfl) : (program31 G)[n]? = some body := by
  rw [program31, List.getElem?_append_right (by rw [length_base58]; exact hn), length_base58]
  exact h

end Light.Sec4
