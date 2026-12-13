module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Parameters

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

def ceilMulBody (a b : ℕ) : Stmt :=
  .ite (v 0 =' k 0) .skip
    (.set 1 (k a *' v 0) ;; .set 2 (k 0) ;; .set 3 (k 0) ;;
      .while (v 2 <' v 1) (.set 2 (v 2 +' k b) ;; .set 3 (v 3 +' k 1)) ;; .set 0 (v 3))

theorem ceilMul_meets {lim : Limits} {P : Program} {pn a b : ℕ} (hb : 1 ≤ b)
    (hP : P[pn]? = some (ceilMulBody a b)) : CeilMulSpec lim P pn a b := by
  intro m μ hw d _; refine ⟨ceilMulBody a b, hP, ?_⟩
  unfold ceilMulBody tCeilMul
  refine Ends.iteLast (fun h0 => ?_) fun h0 => ?_
  · obtain rfl : m = 0 := by simpa using h0
    exact Ends.skip ⟨by simp [Nat.div_eq_of_lt (by omega : b - 1 < b)], rfl⟩
  · have hm : m ≠ 0 := by simpa using h0
    have hax : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
    have hxZ : (a : ℤ) * m = (a * m : ℕ) := by push_cast; rfl
    generalize a * m = x at hw hax hxZ ⊢
    have hlt : ∀ i, i < (x + b - 1) / b ↔ i * b < x := fun _ => Nat.lt_ceilDiv_iff hb
    have hnx : (x + b - 1) / b ≤ x := by by_contra hc; have := (hlt x).1 (by omega); have := Nat.le_mul_of_pos_right x hb; omega
    generalize (x + b - 1) / b = n at hlt hnx ⊢
    light_set x using hxZ; light_set 0; light_set 0
    refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [m, x, ((i * b : ℕ) : ℤ), i], μ⟩) n (by simp)
      (fun i _ hi hσ => by
        subst hσ; have hbi := (hlt i).1 hi; rw [Nat.succ_mul]; generalize i * b = c at hbi ⊢
        exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩)
      (fun _ hσ => by
        subst hσ; have hbn := mt (hlt n).2 (lt_irrefl n); generalize n * b = c at hbn ⊢
        exact ⟨by light_side, by simp; omega, Ends.setTo (n : ℤ) ⟨rfl, rfl⟩⟩) (hT := le_rfl))

end Light.Sec4
