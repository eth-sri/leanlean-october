module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Contracts
public import ThreeSumApsp.Spec.Sec3.Theorem21a.Passes

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program}

def zeroThreeBody : Stmt :=
  .set 3 (k 0) ;; .set 4 (k 0) ;;
  .while (v 3 <' v 0) (
    .ite (M (v 1 +' v 3) =' k 0) (.ite (k 2 <' M (v 2 +' v 3)) (.set 4 (k 1)) .skip) .skip ;;
    .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 4)

theorem zeroThree_spec {p : ℕ} (hP : P[p]? = some zeroThreeBody) : ZeroThreeSpec lim P p := by
  intro d val mul D C μ hlen hD hC hval hmul hw hword
  refine Meets.of_body hP ?_
  let tz := fun i => flag (∃ j < i, D.getD j 0 = 0 ∧ 3 ≤ C.getD j 0)
  unfold tZeroThree zeroThreeBody
  light_set (0 : ℕ); light_set 0
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [D.length, val, mul, i, tz i], μ⟩) D.length
    (by simp [tz, flag_of_not]) ?_ ?_ (hT := le_rfl)) (by simp; omega)
  · rintro i _ hi rfl
    have hstep : tz (i + 1) = if μ (val + i) = 0 ∧ 2 < μ (mul + i) then 1 else tz i := by
      rw [hD.getD hi 0, hC.getD (hlen ▸ hi) 0]
      split_ifs with h
      · exact flag_of ⟨i, Nat.lt_succ_self i, h⟩
      · exact flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left h))
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases h0 : μ (val + i) = 0 <;> by_cases h2 : 2 < μ (mul + i) <;>
      simp [Stmt.Runs, update_frame_setLocal, hstep, h0, h2, Limits.Addr, abs_le] <;> omega
  · rintro _ rfl
    refine ⟨by light_side, by light_side, Ends.setTo (tz D.length) ⟨flag_congr ⟨?_, ?_⟩, rfl⟩ (hT := by simp; omega)⟩
    · rintro ⟨j, hj, hp⟩
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlen ▸ hj)] at hp
      exact ⟨(D[j], C[j]), List.mem_iff_getElem.2 ⟨j, by simp [hlen, hj], by simp⟩, hp⟩
    · rintro ⟨q, hq, hp⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
      have hj' : j < D.length := by simp at hj; omega
      refine ⟨j, hj', ?_⟩
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hlen ▸ hj')]; simpa using hp

def twiceBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (k 0) ;;
  .while (v 4 <' v 0) (
    .iteNe (M (v 1 +' v 4)) (k 0)
      (.ite (k 1 <' M (v 2 +' v 4)) (.store (v 3 +' v 5) (k 2 *' M (v 1 +' v 4)) ;; .set 5 (v 5 +' k 1)) .skip)
      .skip ;;
    .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 5)

theorem twice_spec {p : ℕ} (hP : P[p]? = some twiceBody) : TwiceSpec lim P p := by
  intro d val mul out V D C μ K
  light_facts K
  refine Meets.of_body hP ?_
  let tp := fun i => passList (fun q : ℤ × ℤ => decide (q.1 ≠ 0 ∧ 2 ≤ q.2)) (fun q => 2 * q.1) (D.zip C) i
  have htLen : tp D.length = twiceList D C := by
    have hzip : (D.zip C).length = D.length := by simp [K.len]
    rw [← hzip]; exact passList_length _ _ _
  unfold tTwice twiceBody
  light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [D.length, val, mul, out, i, (tp i).length], μ'⟩ ∧ Seg μ' out (tp i) ∧ SameOutside μ μ' out D.length)
    D.length ⟨μ, by simp [tp], by simp [tp], .refl⟩ ?_ ?_ (hT := le_rfl)) (by simp; omega)
  · rintro i _ hi ⟨μ', rfl, hseg, hsame⟩
    have hle : (tp i).length ≤ i := length_passList_le _ _ _ _
    have hreadVal : μ' (val + i) = D.getD i 0 := (hsame _ (by omega)).trans (K.segVal.getD hi 0)
    have hreadMul : μ' (mul + i) = C.getD i 0 := (hsame _ (by omega)).trans (K.segMul.getD (K.len ▸ hi) 0)
    have hfits := abs_le.1 (K.bounded.getElem hi)
    rw [← List.getD_eq_getElem _ 0 hi, ← hreadVal] at hfits
    have hstep : tp (i + 1) = if μ' (val + i) ≠ 0 ∧ 1 < μ' (mul + i) then tp i ++ [2 * μ' (val + i)] else tp i := by
      rw [hreadVal, hreadMul, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (K.len ▸ hi)]
      have hi' : i < (D.zip C).length := by simp [K.len, hi]
      split_ifs with h
      · exact (passList_succ_of _ hi' (by simpa using ⟨h.1, h.2⟩)).trans (by simp [tp])
      · exact passList_succ_of_not _ hi' (by simpa [Int.add_one_le_iff] using h)
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases h0 : μ' (val + i) = 0
    · rw [if_neg (by simp [h0])] at hstep
      exact ⟨by simp [h0, Limits.Addr, abs_le]; omega, μ', by simp [update_frame_setLocal, h0, hstep], hstep ▸ hseg, hsame⟩
    by_cases h1 : 1 < μ' (mul + i)
    · rw [if_pos ⟨h0, h1⟩] at hstep
      exact ⟨by light_side [h0, h1], _, by simp [update_frame_setLocal, h0, h1, hstep],
        hstep ▸ hseg.snoc _, hsame.write (by omega) _⟩
    · rw [if_neg (by simp [h1])] at hstep
      exact ⟨by simp [h0, h1, Limits.Addr, abs_le]; omega, μ', by simp [update_frame_setLocal, h0, h1, hstep], hstep ▸ hseg, hsame⟩
  · rintro _ ⟨μ', rfl, hseg, hsame⟩
    rw [htLen] at hseg
    exact ⟨by light_side, by light_side, Ends.setTo ((twiceList D C).length : ℕ)
      ⟨rfl, hseg, hsame⟩ (by simp [htLen]) (by simp; omega)⟩

def distinctBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (k 0) ;;
  .while (v 4 <' v 0) (
    .ite (v 5 =' k 0)
      (.store (v 2 +' v 5) (M (v 1 +' v 4)) ;; .store (v 3 +' v 5) (k 1) ;; .set 5 (v 5 +' k 1))
      (.iteNe (M (v 1 +' v 4)) (M (v 2 +' v 5 -' k 1))
        (.store (v 2 +' v 5) (M (v 1 +' v 4)) ;; .store (v 3 +' v 5) (k 1) ;; .set 5 (v 5 +' k 1))
        (.store (v 3 +' v 5 -' k 1) (M (v 3 +' v 5 -' k 1) +' k 1))) ;;
    .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 5)

theorem distinct_spec {p : ℕ} (hP : P[p]? = some distinctBody) : DistinctSpec lim P p := by
  intro d a val mul L μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tDistinct distinctBody
  light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ (μ' : ℕ → ℤ) (D : List ℤ),
      σ = ⟨frame [L.length, a, val, mul, i, D.length], μ'⟩ ∧ DistSt L D i ∧ Seg μ' val D ∧
        Seg μ' mul (D.map (countTo L i)) ∧ SameOutside2 μ μ' val L.length mul L.length)
    L.length ⟨μ, [], rfl, DistSt.zero L, Seg.nil, Seg.nil, .refl⟩ ?_ ?_ (hT := le_rfl)) (by simp; omega)
  · rintro i _ hi ⟨μ', D, rfl, hval, hsegV, hsegM, hsame⟩
    have hle := hval.le
    have hread : μ' (a + i) = L.getD i 0 := (hsame _ ⟨by omega, by omega⟩).trans (C.seg.getD hi 0)
    have hopen : (D.length = 0 ∨ μ' (a + i) ≠ D.getD (D.length - 1) 0) →
        DistSt L (D ++ [μ' (a + i)]) (i + 1) ∧
        Seg (Function.update (Function.update μ' (val + D.length) (μ' (a + i))) (mul + D.length) 1) val (D ++ [μ' (a + i)]) ∧
        Seg (Function.update (Function.update μ' (val + D.length) (μ' (a + i))) (mul + D.length) 1) mul ((D ++ [μ' (a + i)]).map (countTo L (i + 1))) ∧
        SameOutside2 μ (Function.update (Function.update μ' (val + D.length) (μ' (a + i))) (mul + D.length) 1) val L.length mul L.length := by
      rw [hread]; intro hne
      obtain ⟨hv', hnew⟩ := hval.opens C.sorted hi hne
      refine ⟨hv', (hsegV.snoc _).update_out (by simp; omega) _, ?_, (hsame.write (by omega) _).write (by omega) _⟩
      rw [map_countTo_opens hval hi hnew]
      simpa using (hsegM.update_out (b := val + D.length) (by simp; omega) (L.getD i 0)).snoc 1
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases h0 : D.length = 0
    · exact ⟨by light_side [h0], _, _, by simp [update_frame_setLocal, h0], hopen (.inl h0)⟩
    have haddrVal : ((val : ℤ) + D.length - 1).toNat = val + (D.length - 1) := by omega
    have haddrMul : ((mul : ℤ) + D.length - 1).toNat = mul + (D.length - 1) := by omega
    have hlast : μ' (val + (D.length - 1)) = D.getD (D.length - 1) 0 := hsegV.getD (by omega) 0
    by_cases he : μ' (a + i) = μ' (val + (D.length - 1))
    · have hcount : μ' (mul + (D.length - 1)) = countTo L i (D.getD (D.length - 1) 0) := by
        rw [hsegM (D.length - 1) (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ (by omega)]
      have hc1 := countTo_nonneg L i (D.getD (D.length - 1) 0)
      have hc2 := countTo_le L i (D.getD (D.length - 1) 0)
      refine ⟨by light_side [h0, he, haddrVal, haddrMul],
        Function.update μ' (mul + (D.length - 1)) (μ' (mul + (D.length - 1)) + 1), D,
        by simp [update_frame_setLocal, h0, he, haddrVal, haddrMul],
        hval.bumps hi (by omega) (by rw [← hread, he, hlast]), hsegV.update_out (by omega) _, ?_,
        hsame.write (by omega) _⟩
      rw [map_countTo_bumps hval hi (by omega) (by rw [← hread, he, hlast]), ← hcount]
      exact hsegM.update_in (by simp; omega) _
    · exact ⟨by light_side [h0, he, haddrVal], _, _, by simp [update_frame_setLocal, h0, he, haddrVal],
        hopen (.inr (by rwa [← hlast]))⟩
  · rintro _ ⟨μ', D, rfl, hval, hsegV, hsegM, hsame⟩
    refine ⟨by light_side, by light_side, Ends.setTo (D.length : ℕ)
      ⟨⟨D, rfl, hval.nodup, ?_, hsegV, ?_⟩, hsame⟩ (hT := by simp; omega)⟩
    · ext x; rw [List.mem_toFinset, List.mem_toFinset, hval.mem, List.take_length]
    · have hcount : countTo L L.length = fun x => (L.count x : ℤ) := by funext x; rw [countTo, List.take_length]
      exact hcount ▸ hsegM

end Light.Sec3.ChanHe
