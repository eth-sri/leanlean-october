module

public import ThreeSumApsp.Lang.TopProcedure
public import ThreeSumApsp.Programs.Tasks

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

theorem realized_threeSum (T : ℕ → ℝ → ℝ) (h : SolvedIn s3Task T) :
    Realized EndStatement.ThreeSum T := by
  let inst (x : Bounded EndStatement.ThreeSum) : s3Task.Inst := ⟨x.n, x.U, 1, List.ofFn x.x⟩
  refine ({
    args := [v 1, v 2, k 1, v 1 +' k 1]
    inst := inst
    fr := fun x => x.n + 1
    size_eq := fun _ => rfl
    bound_eq := fun _ => rfl
    fr_pos := fun _ => by omega
    fr_le := fun x => by have := Nat.le_mul_self x.n; omega
    vals := fun _ _ hn hU _ => by simp [s3Task, inst, hn, hU]
    safe := fun x _ _ hn _ _ hw => by
      have hnn : (x.n : ℤ) ≤ (x.n : ℤ) * x.n := by exact_mod_cast Nat.le_mul_self x.n
      push_cast at hw; simp [hn, abs_le]; omega
    zero := fun _ hn _ => ⟨⟨fun h => absurd h (by simp), fun ⟨i, _⟩ => absurd i.isLt (by omega)⟩, trivial⟩
    pre := fun x hn hU =>
      { N_pos := hn, U_pos := hU, len := List.length_ofFn (f := x.x)
        seg := by simpa [EndStatement.ThreeSum, inst] using seg_memOf [(x.n : ℤ)] (List.ofFn x.x) []
        le := fun _ ha => Bounded.abs_le ha
        below := (Nat.add_comm 1 x.n).le }
    post := fun x r μ' _ ⟨hr, _⟩ => by
      subst hr
      have hvec : vecOf x.n (List.ofFn x.x) = x.x :=
        funext fun i => (List.getD_eq_getElem _ 0 (List.length_ofFn.symm ▸ i.isLt)).trans (List.getElem_ofFn _)
      exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg ThreeSum hvec)), trivial⟩
  } : Wrap EndStatement.ThreeSum s3Task true).realized h

end Light.Sec3
