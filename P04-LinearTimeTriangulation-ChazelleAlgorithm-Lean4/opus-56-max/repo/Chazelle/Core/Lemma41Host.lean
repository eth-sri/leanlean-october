module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Desc

/-!
# WP-J, part 5: the whole-polygon host

`Host.whole n = [run 0 (n - 1)]` is regular (every host edge is an edge of `Q`) and well formed,
and describes `Q` itself (`Brute.poly_whole` in WP-K; restated here to avoid the dependency).
-/

namespace Chazelle.Core.L41

@[expose] public section

variable {n i : ℕ}

theorem whole_pts_getD (hi : i < n) :
    ((Host.whole n).pts n).getD i (.vtx 0) = .vtx i := by
  simp only [Host.whole, Host.pts, HostItem.pts, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, auto List.getElem?_range]
  simp [Nat.mod_eq_of_lt hi]

section
variable (hn : 1 ≤ n)
include hn

/-- **The whole host is regular.** -/
theorem hostRegular_whole : HostRegular n (Host.whole n) := by
  intro i hi
  rw [Host.whole_pts_length n hn] at hi ⊢
  rw [whole_pts_getD hi, whole_pts_getD (auto Nat.mod_lt)]
  exact Or.inl rfl

/-- The whole host is well formed. -/
theorem hostWF_whole : HostWF n (Host.whole n) := by
  grind [HostWF, Host.whole]

end

/-- The whole host describes the polygon. -/
theorem poly_whole (Q : Polygon) (hQ : 1 ≤ Q.n) : (Host.whole Q.n).poly Q = Q := by
  cases Q with
  | mk l =>
    unfold_poly
    rw [hn]
    apply List.ext_getElem
    · grind
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      rwd [Nat.mod_eq_of_lt]
      simp only [SymPt.eval, Polygon.vtx]
      grind
