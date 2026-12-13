module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def lookupBody : Stmt :=
  .set 4 (k 0) ;; .while (v 4 <' v 3) (.set 1 (M (v 0 +' v 1 +' M (v 2 +' v 4))) ;; .set 4 (v 4 +' k 1)) ;; .set 0 (M (v 0 +' v 1))

theorem lookup_spec {lim : Limits} {P : Program} (hP : P[Proc.lookup]? = some lookupBody) (hs : Std lim) :
    LookupSpec lim P := by
  rintro tr root key _ T kl μ hT hkey rfl hd hwalk htr hkeyB d _
  refine ⟨lookupBody, hP, ?_⟩
  light_facts hs; unfold tLookup; light_set (0 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ p : ℕ, σ = ⟨frame [tr, p, key, kl.length, i], μ⟩ ∧
      WalkOK T p (kl.drop i) ∧ trieWalk T root kl = trieWalk T p (kl.drop i)) kl.length
    ⟨root, rfl, hwalk, rfl⟩
    (fun i _ hi ⟨p, hσ, hok, hwk⟩ => by
      subst hσ; rw [List.drop_eq_getElem_cons hi] at hok
      obtain ⟨-, hpT, hpos, hok'⟩ := hok
      have hsym : kl[i] < 11 := hd _ (List.getElem_mem hi)
      have hcell : μ (key + i) = (kl[i] : ℕ) := hkey.getElem hi
      have hnext : μ (tr + (p + kl[i])) = T.getD (p + kl[i]) 0 := hT.getD (by omega) 0
      have haddr : ((tr : ℤ) + p + (kl[i] : ℕ)).toNat = tr + (p + kl[i]) := by omega
      refine ⟨by light_side, by light_side, by light_side [hcell], (T.getD (p + kl[i]) 0).toNat, ?_, hok', hwk.trans (by rw [List.drop_eq_getElem_cons hi]; rfl)⟩
      rw [Int.toNat_of_nonneg hpos.le]; simp [update_frame_setLocal, hcell, haddr, hnext])
    (fun _ ⟨p, hσ, hok, hwk⟩ => by
      subst hσ; rw [List.drop_of_length_le le_rfl] at hok hwk
      have hin := hok.2; have hread : μ (tr + p) = T.getD p 0 := hT.getD (by omega) 0
      refine ⟨by light_side, by light_side, ?_⟩
      light_set (T.getD p 0) using hread; exact ⟨by rw [trieLookup, hwk]; rfl, rfl⟩)
    (hT := le_rfl))

end Light.Sec4
