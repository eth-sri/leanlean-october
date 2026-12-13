module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts
public import Mathlib.Data.Bool.Count

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def levelInner : Stmt := .store (v 7 +' v 9) (k 9) ;; .set 9 (v 9 +' k 1)

def levelOuter : Stmt :=
  .store (v 7 +' v 9) (k 3 *' M (v 2 +' v 10) +' M (v 3 +' v 10)) ;; .set 10 (v 10 +' k 1) ;; .set 9 (v 9 +' k 1)

def outDigitsBody : Stmt :=
  .set 8 (v 4 +' (v 0 *' v 5 +' v 1) *' v 6) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  .while (v 9 <' v 6) (.ite (M (v 8 +' v 9) =' k 1) levelInner levelOuter)

theorem outDigits_spec {lim : Limits} {P : Program} (hP : P[Proc.outDigits]? = some outDigitsBody) :
    OutDigitsSpec lim P := by
  intro x μ C d _
  refine ⟨outDigitsBody, hP, ?_⟩
  light_facts C C.std
  have hlm : x.mask.length = x.L := length_unrank ..
  have hld : x.digits.length = x.L := length_outDigits.trans hlm
  have hbase : x.base + x.L < lim.space := by
    have := Nat.mul_add_le_mul (Nat.mul_add_lt_mul C.gI_lt C.gJ_lt) (le_refl x.L)
    unfold OutDigitsArgs.base; omega
  have hidx : x.gI * x.k0 + x.gJ ≤ lim.space := by
    rcases Nat.eq_zero_or_pos x.L with h0 | hL
    · have hm : x.m = 0 := by omega
      have := C.index_lt; rw [h0, hm, Nat.choose_self] at this; omega
    · exact (Nat.le_mul_of_pos_right _ hL).trans (by unfold OutDigitsArgs.base at hbase; omega)
  have hprod : ((x.gI * x.k0 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : x.gI * x.k0 ≤ lim.space)
  have haddr : ((x.base : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : x.base ≤ lim.space)
  have hprod0 : (0 : ℤ) ≤ (x.gI : ℤ) * x.k0 := by positivity
  have hoff0 : (0 : ℤ) ≤ ((x.gI : ℤ) * x.k0 + x.gJ) * x.L := by positivity
  unfold OutDigitsArgs.base at haddr; push_cast at hprod haddr; unfold tOutDigits
  light_set x.base using OutDigitsArgs.base; light_set (0 : ℕ); light_set (0 : ℕ)
  refine (Ends.whileBlock (fun l σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd, x.base, l, ((x.mask.take l).count false : ℕ)], μ'⟩ ∧
      SegN μ' x.wd (x.digits.take l) ∧ SameOutside μ μ' x.wd x.L) x.L
    ⟨μ, rfl, by simp [SegN, Seg], .refl⟩ (fun l _ hl ⟨μ', hσ, seg, same⟩ => ?_)
    (fun _ ⟨μ', hσ, seg, same⟩ => by subst hσ; rw [List.take_of_length_le hld.le] at seg; exact ⟨by simp, by simp, seg, same⟩)
    (by simp [levelInner, levelOuter]; omega) : Ends lim P d _ _ (40 * x.L + 4) _).mono (by simp; omega) fun _ h => h
  subst hσ
  have hread : μ' (x.base + l) = if x.mask.getD l false then 1 else 0 := by
    rw [same (x.base + l) (by omega), C.segMask.read (by simp [hlm, hl]),
      List.getD_eq_getElem _ _ (by simp [hlm, hl]), List.getElem_map, List.getD_eq_getElem _ _ (by omega)]
    split_ifs <;> rfl
  refine ⟨by simp, by simpa using hl, ?_⟩
  have hnext := seg.take_succ (hld.symm ▸ hl)
  by_cases hb : x.mask.getD l false = true
  · rw [if_pos hb] at hread
    have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false := by
      rw [List.count_take_succ_getD x.mask false (hlm.symm ▸ hl) false, hb]; rfl
    rw [show x.digits.getD l 0 = 9 from getD_outDigits_of_true (count_unrank C.index_lt) (hlm.symm ▸ hl) hb] at hnext
    exact .ite_pos ⟨by light_side [levelInner], _, by simp [levelInner, update_frame_setLocal, hcount], hnext, same.update ⟨by omega, by omega⟩ _⟩
      (by simp [hread]) (by light_side)
  · rw [if_neg hb] at hread
    have hb' : x.mask.getD l false = false := by simpa using hb
    have hcnt : x.mask.count false = x.L - x.m := count_false_unrank C.index_lt
    have hlt : (x.mask.take l).count false < x.L - x.m := hcnt ▸ List.count_take_lt (hlm.symm ▸ hl) false hb'
    have hreadI : μ' (x.dI + (x.mask.take l).count false) = ((x.rI.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
      rw [same _ (by omega)]; exact C.segI.read (by omega)
    have hreadJ : μ' (x.dJ + (x.mask.take l).count false) = ((x.rJ.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
      rw [same _ (by omega)]; exact C.segJ.read (by omega)
    have hI3 : x.rI.getD ((x.mask.take l).count false) 0 < 3 := List.getD_of_forall_mem (by norm_num) C.ltI _
    have hJ3 : x.rJ.getD ((x.mask.take l).count false) 0 < 3 := List.getD_of_forall_mem (by norm_num) C.ltJ _
    have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false + 1 := by
      rw [List.count_take_succ_getD x.mask false (hlm.symm ▸ hl) false, if_pos hb']
    rw [show x.digits.getD l 0 = 3 * x.rI.getD ((x.mask.take l).count false) 0 + x.rJ.getD ((x.mask.take l).count false) 0 from
      getD_outDigits_of_false (C.lenI.trans hcnt.symm) (C.lenJ.trans hcnt.symm) (hlm.symm ▸ hl) hb'] at hnext
    generalize x.rI.getD ((x.mask.take l).count false) 0 = a at hreadI hI3 hnext
    generalize x.rJ.getD ((x.mask.take l).count false) 0 = b at hreadJ hJ3 hnext
    exact .ite_neg ⟨by light_side [levelOuter, hreadI, hreadJ], _, by simp [levelOuter, update_frame_setLocal, hcount, hreadI, hreadJ], hnext, same.update ⟨by omega, by omega⟩ _⟩
      (by simp [hread]) (by light_side)

end Light.Sec4
