module

public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.HostContracts
public import ThreeSumApsp.Programs.Tasks

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

def hostPow : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => .set 4 (v 4 *' v 0) ;; hostPow κ

def hostBody (κ pCore : ℕ) : Stmt :=
  .set 4 (k 1) ;; hostPow κ ;;
  .ite (v 4 <' v 1) (.set 4 (v 1)) .skip ;;
  .call pCore [v 0, v 4 +' v 4, v 2, v 3] 0

theorem host_spec {lim : Limits} {P : Program} {d κ pCore : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hC : CoreSpec lim P pCore T r) {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (chNeed κ r x.N x.U).Ok lim fr d) :
    Ends lim P d (hostBody κ pCore) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩ (chTime κ T x.N x.U)
      fun σ' => σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hword := hok.word; have hdepth := hok.depth
  simp only [chNeed] at hword hdepth
  have hpow : 1 ≤ x.N ^ κ := Nat.one_le_pow _ _ hpre.N_pos
  have hB : ((x.N ^ κ : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hcall : Ends lim P d (.call pCore [v 0, v 4 +' v 4, v 2, v 3] 0)
      ⟨frame [(x.N : ℤ), x.U, x.a, fr, (max x.U (x.N ^ κ) : ℕ)], μ⟩
      (8 + coreTime T x.N (2 * max x.U (x.N ^ κ))) fun σ' =>
        σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
    have hU := hpre.U_pos; have hUle : x.U ≤ max x.U (x.N ^ κ) := le_max_left _ _
    have hle : max x.U (x.N ^ κ) ≤ x.N ^ κ + x.U := max_le (by omega) (by omega)
    have hcells : fr + (coreNeed r x.N (2 * max x.U (x.N ^ κ))).cells ≤ lim.space := hok.cells
    generalize max x.U (x.N ^ κ) = U' at *
    exact Ends.callTo (hC (d + 1) x.N U' x.a fr x.X μ hpre.len
      (fun y hy => (hpre.le y hy).trans (by exact_mod_cast hUle)) hpre.seg hpre.below
      hpre.N_pos (hU.trans hUle) ⟨le_trans (by exact_mod_cast (by omega)) hword, hcells, hok.space, by omega⟩)
      fun _ _ h => h
  have hpowE : ∀ m j, (∀ i ≤ j + m, x.N ^ i ≤ x.N ^ κ) →
      Ends lim P d (hostPow m) ⟨frame [(x.N : ℤ), x.U, x.a, fr, (x.N ^ j : ℕ)], μ⟩ (4 * m) fun σ' =>
        σ' = ⟨frame [(x.N : ℤ), x.U, x.a, fr, (x.N ^ (j + m) : ℕ)], μ⟩ := by
    intro m; induction m with
    | zero => exact fun _ _ => Ends.skip rfl
    | succ m ih =>
      intro j hb
      have hfits : (x.N : ℤ) ^ j * x.N ≤ lim.word := le_trans (by exact_mod_cast hb (j + 1) (by omega)) hB
      have hpos : 0 ≤ (x.N : ℤ) ^ j * x.N := by positivity
      unfold hostPow; light_set (x.N ^ (j + 1) : ℕ) using pow_succ
      rw [show j + (m + 1) = j + 1 + m by omega]
      exact (ih (j + 1) fun i hi => hb i (by omega)).mono (by simp; omega) fun _ h => h
  unfold hostBody chTime
  light_set (x.N ^ 0 : ℕ)
  light_piece (hpowE κ 0 fun i hi => Nat.pow_le_pow_right hpre.N_pos (by omega)) with _ rfl
  rw [Nat.zero_add]
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · have hc' : x.N ^ κ < x.U := by exact_mod_cast (show ((x.N ^ κ : ℕ) : ℤ) < x.U from hc)
    rw [max_eq_left hc'.le] at hcall ⊢; light_set x.U; exact hcall.mono (by light_time) fun _ h => h
  · have hc' : ¬ x.N ^ κ < x.U := fun h => hc (show ((x.N ^ κ : ℕ) : ℤ) < x.U by exact_mod_cast h)
    rw [max_eq_right (not_lt.1 hc')] at hcall ⊢
    exact Ends.next _ (Ends.skip (T := 0) (hcall.mono (by light_time) fun _ h => h))

end Light.Sec3.ChanHe
