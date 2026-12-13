module

public import ThreeSumApsp.Lang.TopProcedure
public import ThreeSumApsp.Programs.Tasks

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

theorem realized_exactTriangle (T : ℕ → ℝ → ℝ) (h : SolvedIn etTask T) :
    Realized EndStatement.ExactTriangle T := by
  let inst (x : Bounded EndStatement.ExactTriangle) : etTask.Inst :=
    ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2.1,
      rowMajor x.x.2.2⟩
  refine ({
    args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
    inst := inst
    fr := fun x => 1 + 3 * (x.n * x.n)
    size_eq := fun _ => rfl
    bound_eq := fun _ => rfl
    fr_pos := fun _ => by omega
    fr_le := fun _ => by omega
    vals := fun _ _ hn hU hnn => by simp [etTask, inst, hn, hU, hnn]
    safe := fun _ _ _ _ _ hnn hw => safe_fourAddresses (by omega) hnn hw
    zero := fun _ hn _ => ⟨⟨fun h => absurd h (by simp), fun ⟨a, _⟩ => absurd a.isLt (by omega)⟩, trivial⟩
    pre := fun x hn hU => by
      have hAB : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
      have hBC : (rowMajor x.x.2.1).length = x.n * x.n := length_rowMajor _
      have habs : ∀ {a}, a ∈ rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2 → |a| ≤ (x.U : ℤ) :=
        fun ha => Bounded.abs_le (by simpa only [EndStatement.ExactTriangle, rowByRow_eq] using ha)
      have hin : (ofEnd EndStatement.ExactTriangle).input x =
          (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2) := by
        simp only [EndStatement.ExactTriangle, rowByRow_eq]
      rw [hin]
      exact triPre_of_arrays (base := 1) hn hU
        { len := hAB
          seg := by have := seg_first (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2.1 ++ rowMajor x.x.2.2)
                    rwa [← List.append_assoc] at this
          bound := fun _ ha => habs (by simp [ha]) }
        { len := hBC
          seg := by have := seg_memOf ((x.n : ℤ) :: rowMajor x.x.1) (rowMajor x.x.2.1) (rowMajor x.x.2.2)
                    rwa [List.length_cons, hAB, Nat.add_comm] at this
          bound := fun _ ha => habs (by simp [ha]) }
        { len := length_rowMajor _
          seg := by have := seg_second (x.n : ℤ) (rowMajor x.x.1 ++ rowMajor x.x.2.1) (rowMajor x.x.2.2)
                    rwa [List.length_append, hAB, hBC, ← Nat.two_mul] at this
          bound := fun _ ha => habs (by simp [ha]) }
    post := fun x r μ' _ ⟨hr, _⟩ => by
      subst hr
      have htri : triOf x.n (rowMajor x.x.1) (rowMajor x.x.2.1) (rowMajor x.x.2.2) =
          ⟨x.x.1, x.x.2.1, x.x.2.2⟩ := by
        unfold triOf; congr 1 <;> funext i j <;> exact getD_rowMajor _ i j
      exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg TriangleInstance.HasZeroTriangle htri)), trivial⟩
  } : Wrap EndStatement.ExactTriangle etTask true).realized h

end Light.Sec3
