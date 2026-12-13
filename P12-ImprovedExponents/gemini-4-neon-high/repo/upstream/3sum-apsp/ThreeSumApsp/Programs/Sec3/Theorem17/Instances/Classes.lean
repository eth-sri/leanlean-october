module

public import ThreeSumApsp.Lang.Lib.NextPair
public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Chunks
public import ThreeSumApsp.Util.CountingSort

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def classesBody : Stmt :=
  .set 7 (v 1 *' v 1) ;;
  .for 8 (v 2 +' k 1) (.store (v 3 +' v 8) (k 0)) ;;
  .for 8 (v 7) (.set 9 (v 3 +' M (v 0 +' v 8) +' k 1) ;; .store (v 9) (M (v 9) +' k 1)) ;;
  .set 8 (k 1) ;;
  .while (v 8 ≤' v 2) (.store (v 3 +' v 8) (M (v 3 +' v 8) +' M (v 3 +' v 8 -' k 1)) ;; .set 8 (v 8 +' k 1)) ;;
  pass 8 (v 2) (v 4) (M (v 3 +' v 8)) ;;
  .set 10 (k 0) ;; .set 11 (k 0) ;;
  .for 8 (v 7) (
    .set 9 (v 4 +' M (v 0 +' v 8)) ;; .set 12 (M (v 9)) ;;
    .store (v 5 +' v 12) (v 10) ;; .store (v 6 +' v 12) (v 11) ;; .store (v 9) (v 12 +' k 1) ;;
    nextPair 10 11 1)

def tClasses (n p : ℕ) : ℕ := 70 * (n * n) + 56 * p + 57

structure ClassesArgs : Type where
  (rab n p cls cur qi qj : ℕ)
  (RAB : List ℕ)

abbrev ClassesArgs.vals (x : ClassesArgs) : List ℤ := [x.rab, x.n, x.p, x.cls, x.cur, x.qi, x.qj]
abbrev ClassesArgs.Same (x : ClassesArgs) (μ μ' : ℕ → ℤ) : Prop := SameOutside μ μ' x.cls (x.qj + x.n * x.n - x.cls)

structure ClassesPre (lim : Limits) (μ : ℕ → ℤ) (x : ClassesArgs) : Prop where
  seg : SegN μ x.rab x.RAB
  len : x.RAB.length = x.n * x.n
  lt : ∀ r ∈ x.RAB, r < x.p
  rab_le : x.rab + x.n * x.n ≤ x.cls := by light_arith
  cls_le : x.cls + (x.p + 1) ≤ x.cur := by light_arith
  cur_le : x.cur + x.p ≤ x.qi := by light_arith
  qi_le : x.qi + x.n * x.n ≤ x.qj := by light_arith
  qj_le : x.qj + x.n * x.n < lim.space := by light_arith

private def cKey (R : List ℕ) (j : ℕ) : ℕ := R.getD j 0

private abbrev clsLoc (x : ClassesArgs) (i ad row col pl : ℤ) : List ℤ :=
  [x.rab, x.n, x.p, x.cls, x.cur, x.qi, x.qj, (x.n * x.n : ℕ), i, ad, row, col, pl]

private theorem clsPlace_ends (hw : (lim.space : ℤ) ≤ lim.word) {μ μ' : ℕ → ℤ} {x : ClassesArgs}
    (pre : ClassesPre lim μ x) {i ad row col pl : ℤ} (hrest : x.Same μ μ')
    (hkey : ∀ j < x.n * x.n, cKey x.RAB j < x.p)
    (hread : ∀ {ν}, x.Same μ ν → ∀ j < x.n * x.n, ν (x.rab + j) = (cKey x.RAB j : ℕ))
    (hs : ∀ t ≤ x.p, μ' (x.cls + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ))
    (hcur : ∀ t < x.p, μ' (x.cur + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ)) :
    Ends lim P d
      (.set 10 (k 0) ;; .set 11 (k 0) ;;
       .for 8 (v 7) (.set 9 (v 4 +' M (v 0 +' v 8)) ;; .set 12 (M (v 9)) ;;
         .store (v 5 +' v 12) (v 10) ;; .store (v 6 +' v 12) (v 11) ;; .store (v 9) (v 12 +' k 1) ;;
         nextPair 10 11 1))
      ⟨frame (clsLoc x i ad row col pl), μ'⟩ (47 * (x.n * x.n) + 10)
      fun σ' => x.Same μ σ'.mem ∧
        (∀ t ≤ x.p, σ'.mem (x.cls + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ)) ∧
        ∀ j < x.n * x.n, σ'.mem (x.qi + sortPos (cKey x.RAB) (x.n * x.n) j) = (j / x.n : ℕ) ∧
          σ'.mem (x.qj + sortPos (cKey x.RAB) (x.n * x.n) j) = (j % x.n : ℕ) := by
  light_facts pre
  light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.for (fun j σ => ∃ (ad pl : ℤ) (μ'' : ℕ → ℤ),
      σ = ⟨frame (clsLoc x j ad (j / x.n : ℕ) (j % x.n : ℕ) pl), μ''⟩ ∧ x.Same μ μ'' ∧
      (∀ t ≤ x.p, μ'' (x.cls + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ)) ∧
      (∀ t < x.p, μ'' (x.cur + t) = ((cntLt (cKey x.RAB) t (x.n * x.n) + cntEq (cKey x.RAB) t j : ℕ) : ℤ)) ∧
      (∀ l < j, μ'' (x.qi + sortPos (cKey x.RAB) (x.n * x.n) l) = (l / x.n : ℕ) ∧
        μ'' (x.qj + sortPos (cKey x.RAB) (x.n * x.n) l) = (l % x.n : ℕ)))
    (x.n * x.n) 39
    ⟨ad, pl, μ', by rw [update_frame_setLocal, Nat.zero_div, Nat.zero_mod]; rfl, hrest, hs,
      fun t ht => by simpa [cntEq] using hcur t ht, fun _ hl => absurd hl (by omega)⟩
    (fun j _ hj _ ⟨ad, pl, μ'', hσ, hr, hks, hnx, hdn⟩ => by
      subst hσ
      have hn : 0 < x.n := Nat.pos_of_ne_zero fun e => by simp [e] at hj
      have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left x.n hn
      have hrj := hread hr j hj; have hkj := hkey j hj
      have hpos : sortPos (cKey x.RAB) (x.n * x.n) j < x.n * x.n := sortPos_lt _ hj
      have hcell : μ'' (x.cur + cKey x.RAB j) = (sortPos (cKey x.RAB) (x.n * x.n) j : ℕ) := hnx _ hkj
      have hrow := Nat.div_le_self j x.n; have hcol := Nat.mod_le j x.n
      let μ₃ := Function.update (Function.update (Function.update μ''
        (x.qi + sortPos (cKey x.RAB) (x.n * x.n) j) (j / x.n : ℕ))
        (x.qj + sortPos (cKey x.RAB) (x.n * x.n) j) (j % x.n : ℕ))
        (x.cur + cKey x.RAB j) (sortPos (cKey x.RAB) (x.n * x.n) j + 1 : ℕ)
      have hr3 : x.Same μ μ₃ := ((hr.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _
      have hks3 : ∀ t ≤ x.p, μ₃ (x.cls + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ) := fun t ht => by
        dsimp only [μ₃]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hks t ht
      have hnx3 : ∀ t < x.p, μ₃ (x.cur + t) = ((cntLt (cKey x.RAB) t (x.n * x.n) + cntEq (cKey x.RAB) t (j + 1) : ℕ) : ℤ) := fun t ht => by
        dsimp only [μ₃]; rw [cntEq_succ]
        by_cases e : cKey x.RAB j = t
        · subst e; rw [Function.update_self, if_pos rfl, sortPos, Nat.add_assoc]
        · rw [if_neg e, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hnx t ht
      have hdn3 : ∀ l < j + 1, μ₃ (x.qi + sortPos (cKey x.RAB) (x.n * x.n) l) = (l / x.n : ℕ) ∧
          μ₃ (x.qj + sortPos (cKey x.RAB) (x.n * x.n) l) = (l % x.n : ℕ) := fun l hl => by
        dsimp only [μ₃]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · have hne : sortPos (cKey x.RAB) (x.n * x.n) l ≠ sortPos (cKey x.RAB) (x.n * x.n) j :=
            fun e => absurd (eq_of_sortPos_eq (by omega) hj e) (by omega)
          have hlt := sortPos_lt (cKey x.RAB) (show l < x.n * x.n by omega)
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdn l hl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
              Function.update_of_ne (by omega), Function.update_self]; exact ⟨rfl, rfl⟩
      light_set (x.cur + cKey x.RAB j : ℕ) using hrj
      light_set (sortPos (cKey x.RAB) (x.n * x.n) j : ℕ) using hcell
      light_store (x.qi + sortPos (cKey x.RAB) (x.n * x.n) j) (j / x.n : ℕ)
      light_store (x.qj + sortPos (cKey x.RAB) (x.n * x.n) j) (j % x.n : ℕ)
      light_store (x.cur + cKey x.RAB j) (sortPos (cKey x.RAB) (x.n * x.n) j + 1 : ℕ)
      refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
      exact ⟨by simp, _, _, μ₃, by rw [update_frame_setLocal]; rfl, hr3, hks3, hnx3, hdn3⟩)
    (fun _ _ ⟨_, _, μ'', hσ, hr, hks, _, hdn⟩ => hσ ▸ ⟨hr, hks, hdn⟩)
    (fun _ _ _ _ ⟨_, _, _, hσ, _⟩ => by subst hσ; simp)

theorem classes_meets {pClasses : ℕ} (hP : P[pClasses]? = some classesBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (x : ClassesArgs) (μ : ℕ → ℤ) (pre : ClassesPre lim μ x) :
    Meets lim P pClasses d x.vals μ (tClasses x.n x.p) fun _ μ' =>
      SegN μ' x.cls (classStarts x.n x.p x.RAB) ∧ SegN μ' x.qi (queryRows x.n x.p x.RAB) ∧
        SegN μ' x.qj (queryCols x.n x.p x.RAB) ∧ x.Same μ μ' := by
  refine .of_body hP ?_
  light_facts pre
  have hkey : ∀ j < x.n * x.n, cKey x.RAB j < x.p := fun j hj => by
    have hl : j < x.RAB.length := pre.len ▸ hj
    rw [cKey, List.getD_eq_getElem _ 0 hl]; exact pre.lt _ (List.getElem_mem hl)
  have hread : ∀ {ν}, x.Same μ ν → ∀ j < x.n * x.n, ν (x.rab + j) = (cKey x.RAB j : ℕ) := fun hr j hj => by
    have hl : j < x.RAB.length := pre.len ▸ hj
    rw [hr _ (by omega), pre.seg _ (by simpa using hl), List.getElem_map, cKey, List.getD_eq_getElem _ 0 hl]
  unfold classesBody tClasses
  light_set (x.n * x.n : ℕ)
  rw [← frame_append_zeros _ 5]
  refine Ends.next (15 * x.p + 23) (Ends.forFrame
    (fun j μ' => x.Same μ μ' ∧ ∀ t < j, μ' (x.cls + t) = 0) (x.p + 1)
    ⟨.refl, fun _ ht => absurd ht (by omega)⟩
    (fun j μ' hj ⟨hr, hz⟩ => Ends.storeTo (x.cls + j) 0 ⟨rfl, hr.update ⟨by omega, by omega⟩ _, fun t ht => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · exact (Function.update_of_ne (by omega) _ _).trans (hz t ht)
      · exact Function.update_self ..⟩)
    fun μ₁ ⟨hr₁, hz₁⟩ => ?_)
  refine Ends.next (23 * (x.n * x.n) + 6) (Ends.for
    (fun j σ => ∃ (ad : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (clsLoc x j ad 0 0 0), μ'⟩ ∧ x.Same μ μ' ∧
      μ' x.cls = 0 ∧ ∀ t < x.p, μ' (x.cls + (t + 1)) = (cntEq (cKey x.RAB) t j : ℕ)) (x.n * x.n) 15
    ⟨0, μ₁, by rw [update_frame_setLocal]; rfl, hr₁, hz₁ 0 (by omega), fun t ht => by simpa [cntEq] using hz₁ (t + 1) (by omega)⟩
    (fun j _ hj _ ⟨_, μ', hσ, hr, hf, hc⟩ => by
      subst hσ
      have hrj := hread hr j hj; have hkj := hkey j hj; have hcell := hc _ hkj
      have hle : cntEq (cKey x.RAB) (cKey x.RAB j) j ≤ j := Nat.count_le _
      have haddr : ((x.cls : ℤ) + ((cKey x.RAB j : ℤ) + 1)).toNat = x.cls + (cKey x.RAB j + 1) := by omega
      light_set (x.cls + (cKey x.RAB j + 1) : ℕ) using hrj
      refine Ends.storeTo (x.cls + (cKey x.RAB j + 1)) (cntEq (cKey x.RAB) (cKey x.RAB j) j + 1 : ℕ)
        ⟨by simp, _, _, by rw [update_frame_setLocal]; rfl, hr.update ⟨by omega, by omega⟩ _,
         (Function.update_of_ne (by omega) _ _).trans hf, fun t ht => ?_⟩ (by light_side [haddr, hcell])
      rw [cntEq_succ]; by_cases e : cKey x.RAB j = t
      · subst e; rw [if_pos rfl, Function.update_self]
      · rw [if_neg e, Function.update_of_ne (by omega)]; exact hc t ht)
    (fun _ _ ⟨ad, μ₂, hσ, hr₂, hf₂, hc₂⟩ => ?_) (fun _ _ _ _ ⟨_, _, hσ, _⟩ => by subst hσ; simp))
  subst hσ
  light_set (1 : ℕ)
  refine Ends.next (25 * x.p + 6) (Ends.whileConst
    (fun j σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (clsLoc x (j + 1 : ℕ) ad 0 0 0), μ'⟩ ∧ x.Same μ μ' ∧
      (∀ t ≤ j, μ' (x.cls + t) = (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ)) ∧
      ∀ t < x.p, j ≤ t → μ' (x.cls + (t + 1)) = (cntEq (cKey x.RAB) t (x.n * x.n) : ℕ)) x.p 19
    ⟨μ₂, rfl, hr₂, (fun t ht => by
        obtain rfl : t = 0 := by omega
        simpa [cntLt] using hf₂), fun t ht _ => hc₂ t ht⟩
    (fun j _ hj ⟨μ', hσ, hr, hs, hc⟩ => by
      subst hσ
      have hprev := hs j le_rfl; have hcell := hc j hj le_rfl
      have hle := cntLt_le (cKey x.RAB) (j + 1) (x.n * x.n)
      have hsum := cntLt_succ_left (cKey x.RAB) j (x.n * x.n)
      have ha1 : ((x.cls : ℤ) + ((j : ℤ) + 1)).toNat = x.cls + (j + 1) := by omega
      have ha2 : ((x.cls : ℤ) + ((j : ℤ) + 1) - 1).toNat = x.cls + j := by omega
      refine ⟨by light_side, by light_side, Ends.storeToThen (x.cls + (j + 1)) (cntLt (cKey x.RAB) (j + 1) (x.n * x.n) : ℕ) ?_ (by light_side [ha1, ha2, hprev, hcell, hsum])⟩
      light_set (j + 1 + 1 : ℕ)
      exact ⟨_, rfl, hr.update ⟨by omega, by omega⟩ _, fun t ht => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht) with ht | rfl
        · exact (Function.update_of_ne (by omega) _ _).trans (hs t (by omega))
        · exact Function.update_self .., fun t ht hjt => (Function.update_of_ne (by omega) _ _).trans (hc t ht (by omega))⟩)
    (fun _ ⟨μ₃, hσ, hr₃, hs₃, _⟩ => ⟨by subst hσ; light_side, by subst hσ; light_side, ?_⟩) (by light_time))
  subst hσ
  refine Ends.next (16 * x.p + 6) (Ends.pass (x := 2) (y := 4) (dst := x.cur) (n := x.p)
    (fun t => (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ))
    (fun j hj => by
      have hc := (wrote_rest (μ := μ₃) (dst := x.cur) (j := j) (f := fun t => (cntLt (cKey x.RAB) t (x.n * x.n) : ℕ)) (a := x.cls + j) (by omega)).trans (hs₃ j (by omega))
      have hle := cntLt_le (cKey x.RAB) j (x.n * x.n)
      simp [Limits.Addr, abs_le, hc]; omega)
    ?_ hw (by omega) rfl rfl)
  rw [update_frame_setLocal]
  refine (clsPlace_ends hw pre (hr₃.trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega)))
    hkey hread (fun t ht => (wrote_rest (by omega)).trans (hs₃ t ht)) (fun _ ht => wrote_done ht)).mono
    (by simp; omega) fun σ' ⟨hrest, hks, hdn⟩ => ?_
  have hsum : ∀ r, ((List.range r).map fun r' => (classIdx x.n x.RAB r').length).sum = cntLt (cKey x.RAB) r (x.n * x.n) := by
    intro r; induction r with
    | zero => simp
    | succ r ih => rw [List.range_succ, List.map_append, List.sum_append, ih, cntLt_succ_left]; simp [classIdx, List.length_filter_range, cKey, cntEq]
  have hlenS : (sortedIdx x.n x.p x.RAB).length = x.n * x.n := by
    rw [sortedIdx, List.length_flatMap, hsum, cntLt_of_forall_lt hkey]
  have segMap : ∀ {base : ℕ} (f : ℕ → ℕ), (∀ j < x.n * x.n, σ'.mem (base + sortPos (cKey x.RAB) (x.n * x.n) j) = (f j : ℕ)) →
      SegN σ'.mem base ((sortedIdx x.n x.p x.RAB).map f) := fun f hf q hq => by
    have hq' : q < x.n * x.n := by simpa [hlenS] using hq
    obtain ⟨j, hj, rfl⟩ := exists_sortPos_eq (cKey x.RAB) hq'
    have hg : (sortedIdx x.n x.p x.RAB).getD (sortPos (cKey x.RAB) (x.n * x.n) j) 0 = j := by
      have ho : cntEq (cKey x.RAB) (cKey x.RAB j) j < (classIdx x.n x.RAB (cKey x.RAB j)).length := by
        rw [classIdx, List.length_filter_range]; exact cntEq_lt_of_lt hj
      rw [sortedIdx, sortPos, ← hsum, List.getD_flatMap_range_sum _ (hkey j hj) ho]
      exact List.getD_filter_range_count (fun i => x.RAB.getD i 0 = cKey x.RAB j) (x.n * x.n) hj rfl
    rw [List.getD_eq_getElem _ 0 (by rw [hlenS]; exact hq')] at hg
    simp only [List.getElem_map, hg]; exact hf j hj
  refine ⟨fun t ht => ?_, segMap _ fun j hj => (hdn j hj).1, segMap _ fun j hj => (hdn j hj).2, hrest⟩
  have hl : t < (classStarts x.n x.p x.RAB).length := by simpa using ht
  have ht' : t < x.p + 1 := by simpa [classStarts] using hl
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hl]
  simpa [classStarts, classStart, List.getD_eq_getElem?_getD, ht', hsum] using hks t (by omega)

end Light.Sec3
