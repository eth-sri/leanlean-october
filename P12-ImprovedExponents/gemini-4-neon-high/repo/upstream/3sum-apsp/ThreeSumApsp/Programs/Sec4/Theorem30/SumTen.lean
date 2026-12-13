module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def sumTenRound : Stmt :=
  .store (v 2 +' v 4) (v 6) ;; .call Proc.lookup [v 0, v 1, v 2, v 3] 8 ;; .set 7 (v 7 +' v 8)

def sumTenBody : Stmt :=
  .set 5 (M (v 2 +' v 4)) ;; .set 7 (k 0) ;; Stmt.for 6 (k 10) sumTenRound ;;
  .store (v 2 +' v 4) (v 5) ;; .set 0 (v 7)

theorem sumTen_spec {lim : Limits} {P : Program} (hP : P[Proc.sumTen]? = some sumTenBody)
    (hLookup : LookupSpec lim P) (hs : Std lim) : SumTenSpec lim P := by
  intro x μ pre d hdep
  refine .of_body hP ?_
  rw [SumTenArgs.vals, ← pre.len]; have hp := pre.star; light_facts hs pre
  have hsaved : μ (x.box + x.p) = (x.l[x.p] : ℕ) := pre.seg.getElem hp
  unfold tSumTen; light_set (x.l[x.p] : ℕ) using hsaved; light_set (0 : ℕ)
  refine Ends.next _ (Ends.for (fun j σ => ∃ (val : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [x.tr, x.root, x.box, x.l.length, x.p, x.l[x.p], j, (x.values.take j).sum, val], μ'⟩ ∧
      SameOn (· ≠ x.box + x.p) μ μ') 10 (tLookup x.l.length + 15)
    ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl, .refl⟩
    (fun j _ hj _ ⟨val, μ', hσ, hsame⟩ => ?_)
    (fun _ _ ⟨val, μ', hσ, hsame⟩ => ?_)
    (fun _ _ _ _ ⟨_, _, hσ, _⟩ => by subst hσ; simp; omega) (hT := le_rfl)) (by simp; omega)
  · subst hσ; have hsum := pre.sums (j + 1) (by omega)
    light_store (x.box + x.p) j
    have hsame₁ : SameOn (· ≠ x.box + x.p) μ (Function.update μ' (x.box + x.p) j) := hsame.write (by simp) _
    have hseg' : SegN (Function.update μ' (x.box + x.p) j) x.box (x.l.set x.p j) := fun i hi => by
      have hi' : i < x.l.length := by simpa using hi
      by_cases hip : i = x.p
      · subst hip; simp
      · rw [hsame₁ _ (by omega), pre.seg.getElem hi']; simp [List.getElem_set_of_ne (Ne.symm hip)]
    light_call (hLookup x.tr x.root x.box x.l.length x.T (x.l.set x.p j) _ pre.area.keep hseg' (by simp)
      (fun _ hd => (List.mem_or_eq_of_mem_set hd).elim (pre.digits _) fun h => by omega) (pre.walk j hj)
      pre.area_in pre.box_in _ (by omega)) with _ _ ⟨rfl, rfl⟩
    have hnext : (x.values.take (j + 1)).sum = (x.values.take j).sum + trieLookup x.T x.root (x.l.set x.p j) :=
      List.sum_take_map_range_succ (fun d => trieLookup x.T x.root (x.l.set x.p d)) hj
    rw [hnext] at hsum
    exact Ends.setTo _ ⟨by simp, _, _, by rw [update_frame_setLocal, hnext]; rfl, hsame₁⟩ ⟨by simpa using hsum, rfl⟩
  · subst hσ; light_store (x.box + x.p) (x.l[x.p] : ℕ)
    refine Ends.setTo _ ⟨by rw [List.take_of_length_le (by simp [tenValues])]; rfl, funext fun b => ?_⟩ ⟨by simp, rfl⟩
    dsimp only; by_cases hb : b = x.box + x.p
    · rw [hb, Function.update_self, hsaved]
    · rw [Function.update_of_ne hb, hsame b hb]

end Light.Sec4
