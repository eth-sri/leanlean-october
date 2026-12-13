module

public import ThreeSumApsp.Lang.TopProcedure
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem21b.RepeatedSquaring

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

theorem realized_minPlusProduct (T : ℕ → ℝ → ℝ) (h : SolvedIn mpTask T) :
    Realized EndStatement.MinPlusProduct T := by
  let inst (x : Bounded EndStatement.MinPlusProduct) : mpTask.Inst :=
    ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2⟩
  have hin : ∀ x, (ofEnd EndStatement.MinPlusProduct).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2) := fun _ => by
    simp only [EndStatement.MinPlusProduct, rowByRow_eq]
  refine ({
    args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
    inst := inst
    fr := fun x => 1 + 3 * (x.n * x.n)
    size_eq := fun _ => rfl
    bound_eq := fun _ => rfl
    fr_pos := fun _ => by omega
    fr_le := fun _ => by omega
    vals := fun _ _ hn hU hnn => by simp [mpTask, inst, hn, hU, hnn]
    safe := fun _ _ _ _ _ hnn hw => safe_fourAddresses (by omega) hnn hw
    zero := fun _ hn _ => ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
    pre := fun x hn hU => by
      have hA : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
      have habs : ∀ {a}, a ∈ rowMajor x.x.1 ++ rowMajor x.x.2 → |a| ≤ (x.U : ℤ) := fun ha =>
        Bounded.abs_le (by simpa only [EndStatement.MinPlusProduct, rowByRow_eq] using ha)
      rw [hin]
      exact
      { n_pos := hn, U_pos := hU, lenA := hA, lenB := length_rowMajor _
        segA := seg_first _ _ _
        segB := by have := seg_second (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2); rwa [hA] at this
        leA := fun _ ha => habs (List.mem_append_left _ ha)
        leB := fun _ ha => habs (List.mem_append_right _ ha)
        belowA := by simp only [inst]; omega
        belowB := by simp only [inst]; omega
        belowC := by simp only [inst]; omega
        apartA := .inl (by simp only [inst]; omega)
        apartB := .inl (by simp only [inst]; omega) }
    post := fun x r μ' hn ⟨hseg, _⟩ => by
      have hlen : ((ofEnd EndStatement.MinPlusProduct).input x).length = 1 + 2 * (x.n * x.n) := by
        rw [hin, List.length_cons, List.length_append, length_rowMajor, length_rowMajor]; omega
      refine ⟨by simp [verdictOf, EndStatement.MinPlusProduct], fun i j => ?_⟩
      have hcell : μ' (((ofEnd EndStatement.MinPlusProduct).input x).length +
          ((i : ℕ) * x.n + (j : ℕ))) = minPlusEntry x.n (rowMajor x.x.1) (rowMajor x.x.2) i j := by
        rw [hlen, hseg.getD (by rw [length_minPlusList]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]
        exact entry_minPlusList _ _ i.isLt j.isLt
      obtain ⟨l, hl, hmin⟩ := exists_minPlusEntry_eq hn (rowMajor x.x.1) (rowMajor x.x.2) i j
      refine ⟨⟨⟨l, hl⟩, hcell.trans ?_⟩, fun l' => hcell.le.trans ?_⟩
      · rw [hmin, entry, entry, getD_rowMajor x.x.1 i ⟨l, hl⟩, getD_rowMajor x.x.2 ⟨l, hl⟩ j]
      · have := minPlusEntry_le x.n (rowMajor x.x.1) (rowMajor x.x.2) i j l'.isLt
        rwa [entry, entry, getD_rowMajor x.x.1 i l', getD_rowMajor x.x.2 l' j] at this
  } : Wrap EndStatement.MinPlusProduct mpTask false).realized h

end Light.Sec3
