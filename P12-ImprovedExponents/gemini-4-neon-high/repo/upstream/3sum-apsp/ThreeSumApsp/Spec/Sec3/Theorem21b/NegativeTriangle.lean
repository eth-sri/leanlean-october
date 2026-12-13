module

public import ThreeSumApsp.Sec3.Theorem21
public import ThreeSumApsp.Spec.Sec3.Problems
public import ThreeSumApsp.Util.BinaryPrefixes

@[expose] public section

namespace ThreeSumApsp.Spec

theorem map_prefQ_start {L : ℕ} {Z : List ℤ} (h : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 ^ L) :
    Z.map (prefQ L) = affL 0 0 Z :=
  List.map_congr_left fun z hz => by simp [prefQ_start (h z hz).1 (h z hz).2]

end ThreeSumApsp.Spec
