module

public import ADR11.Forest

/-! # The finite checks behind the test functions -/

@[expose] public section

namespace ADR11

open Finset


set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

abbrev U4 : St (Fin 4) := {{0, 1}, {2, 3}, {0}, {1}, {2}, {3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}
abbrev O4 : List (Finset (Fin 4)) := [{0, 1}, {2, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, univ]
theorem test4 : Test 2 O4 (fun k => if k = 4 then 1 else 3) 0 3 U4 := by unfold Test Good; decide +kernel

abbrev O5 (a b : Fin 5) : List (Finset (Fin 5)) := [{0, 1}, {b, 4}, {a, b, 4}, {0, 1, a}, {1, 2, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}, univ]
/-- The unrooted tree with cherries `01`, `b4` and middle leaf `a`. -/
abbrev U5 (a b : Fin 5) : St (Fin 5) := F0 _ ∪ (O5 a b).toFinset.erase univ
abbrev c5 : ℕ → ℤ := fun k => if k = 5 then 6 else if k = 6 then 30 else 90
abbrev Test5 (a b : Fin 5) : Prop := Test 3 (O5 a b) c5 (fun T => if #T = 4 then if a ∈ T then -1 else 4 else 0) 90 (U5 a b)
theorem test5 : Test5 2 3 := by unfold Test5 Test Good; decide +kernel
theorem test5' : Test5 3 2 := by unfold Test5 Test Good; decide +kernel
