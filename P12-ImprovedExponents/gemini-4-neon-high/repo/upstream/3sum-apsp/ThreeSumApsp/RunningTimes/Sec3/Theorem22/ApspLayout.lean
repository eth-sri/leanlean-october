module

public import ThreeSumApsp.Lang.TopProcedure
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Sec3.Theorem21b.PathsAndWalks

@[expose] public section

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

namespace Light.Sec3

theorem realized_apsp (T : ℕ → ℝ → ℝ) (h : SolvedIn apTask T) :
    Realized EndStatement.APSP T := by
  let adj (x : Bounded EndStatement.APSP) : List ℤ :=
    rowMajor fun i j => if (x.x.1 i j).isSome then 1 else 0
  let wt (x : Bounded EndStatement.APSP) : List ℤ := rowMajor fun i j => (x.x.1 i j).getD 0
  let inst (x : Bounded EndStatement.APSP) : GraphInst :=
    ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), adj x, wt x⟩
  have hgraph : ∀ x, graphOf x.n (adj x) (wt x) = fun i j => toTop (x.x.1 i j) := fun x => by
    funext i j; unfold graphOf adj wt; rw [getD_rowMajor _ i j, getD_rowMajor _ i j]
    cases x.x.1 i j <;> simp [toTop]
  have hin : ∀ x, (ofEnd EndStatement.APSP).input x = (x.n : ℤ) :: (adj x ++ wt x) := fun _ => by
    simp only [EndStatement.APSP, rowByRow_eq, adj, wt]
  refine ({
    args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 4 *' v 3]
    inst := inst
    fr := fun x => 1 + 4 * (x.n * x.n)
    size_eq := fun _ => rfl
    bound_eq := fun _ => rfl
    fr_pos := fun _ => by omega
    fr_le := fun _ => by omega
    vals := fun _ _ hn hU hnn => by simp [apTask, inst, hn, hU, hnn]
    safe := fun _ _ _ _ _ hnn hw => safe_fourAddresses (by omega) hnn hw
    zero := fun _ hn _ => ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
    pre := fun x hn hU => by
      have hA : (adj x).length = x.n * x.n := length_rowMajor _
      rw [hin]
      exact
      { n_pos := hn, U_pos := hU, lenADJ := hA, lenW := length_rowMajor _
        segADJ := seg_first _ _ _
        segW := by have := seg_second (x.n : ℤ) (adj x) (wt x); rwa [hA] at this
        zeroOne := fun a ha => by obtain ⟨i, j, rfl⟩ := mem_rowMajor ha; split_ifs <;> simp
        leW := fun a ha => Bounded.abs_le (by
          simpa only [EndStatement.APSP, rowByRow_eq, adj, wt] using List.mem_append_right (adj x) ha)
        belowADJ := by simp only [inst]; omega
        belowW := by simp only [inst]; omega
        belowOut := by simp only [inst]; omega
        apartADJ := .inl (by simp only [inst]; omega)
        apartW := .inl (by simp only [inst]; omega)
        noNegativeCycle := (congrArg NoNegativeCycle (hgraph x)).mpr (noNegativeCycle_toTop x.x.2) }
    post := fun x r μ' _ ⟨⟨dist, hdist, hcells⟩, _⟩ => by
      have hdist' : IsDistanceMatrix (fun i j => toTop (x.x.1 i j)) dist :=
        (congrArg (fun w => IsDistanceMatrix w dist) (hgraph x)).mp hdist
      have hlen : ((ofEnd EndStatement.APSP).input x).length = 1 + 2 * (x.n * x.n) := by
        rw [hin, List.length_cons, List.length_append, length_rowMajor, length_rowMajor]; omega
      refine ⟨by simp [verdictOf, EndStatement.APSP], output_apsp x.x _ fun i j => ?_⟩
      rw [hlen]; exact reachable_or_not hdist' (hcells i j).1 (hcells i j).2
  } : Wrap EndStatement.APSP apTask false).realized h

end Light.Sec3
