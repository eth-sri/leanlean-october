module

public import GradedNear.Defs

open Finset

namespace GradedNear.Cert

abbrev rAt (L : Leaf) (k : ℕ) := L.rows.getD k ⟨1, []⟩
abbrev cV (L : Leaf) (j : Fin L.cols.length) (k : ℕ) := (L.cols.get j).v.getD k 0
abbrev cD (L : Leaf) (j : Fin L.cols.length) (k : ℕ) := (L.cols.get j).D.getD k 1
abbrev bAt (box : List (ℤ × ℤ)) (k : ℕ) := box.getD k (0, 0)

lemma hS_pos : (0 : ℝ) < S := by norm_num [S]

public theorem near_row_of_bins (L : Leaf) (k : ℕ) {ι : Type*} [Fintype ι] (v Dg : ι → ℝ) (d τ : ℝ)
    (hDg : ∀ j, 0 < Dg j) (hd : 0 < d) (hτ0 : 0 ≤ τ) (hτd : τ ≤ Real.sqrt d)
    (hT : ∑ j, (max 0 (v j - τ)) ^ 2 / Dg j ≤ 1 - τ ^ 2 / d)
    (bin : ι → Option (Fin L.cols.length ⊕ Fin (L.rows.getD k ⟨1, []⟩).fam.length))
    (hcol : ∀ j c, bin j = some (Sum.inl c) →
      (((L.cols.get c).v.getD k 0 : ℝ) / S ≤ v j ∨ (L.cols.get c).v.getD k 0 ≤ 0) ∧
        Dg j ≤ ((L.cols.get c).D.getD k 1 : ℝ) / S)
    (hfam : ∀ j i, bin j = some (Sum.inr i) →
      (((((L.rows.getD k ⟨1, []⟩).fam.get i).2.1 : ℤ) : ℝ) / S ≤ v j ∨
          ((L.rows.getD k ⟨1, []⟩).fam.get i).2.1 ≤ 0) ∧
        Dg j ≤ ((((L.rows.getD k ⟨1, []⟩).fam.get i).2.2 : ℤ) : ℝ) / S)
    (hfamD : ∀ i, 0 < ((L.rows.getD k ⟨1, []⟩).fam.get i).2.2)
    (hn : ∀ i, ((((L.rows.getD k ⟨1, []⟩).fam.get i).1 : ℤ) : ℝ) ≤
      ((univ.filter fun j => bin j = some (Sum.inr i)).card : ℝ))
    (hdrow : d ≤ ((L.rows.getD k ⟨1, []⟩).d : ℝ) / S)
    (x : Fin L.cols.length → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx : ∀ c, 0 < (L.cols.get c).v.getD k 0 →
      x c ≤ ((univ.filter fun j => bin j = some (Sum.inl c)).card : ℝ)) :
    0 ≤ τ ∧ τ ^ 2 ≤ ((L.rows.getD k ⟨1, []⟩).d : ℝ) / S ∧
      rowLHS L x k τ ≤ 1 - τ ^ 2 / (((L.rows.getD k ⟨1, []⟩).d : ℝ) / S) := by
  refine ⟨hτ0, ((Real.le_sqrt hτ0 hd.le).1 hτd).trans hdrow, ?_⟩
  let t (j : ι) := (max 0 (v j - τ)) ^ 2 / Dg j
  let F b := univ.filter (bin · = b)
  have hsum0 (b) : 0 ≤ ∑ j ∈ F b, t j := sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hDg j).le
  have hbin (w : ℝ) (vb Db : ℤ) (b)
      (hb : ∀ j, bin j = b → (↑vb / S ≤ v j ∨ vb ≤ 0) ∧ Dg j ≤ ↑Db / S)
      (hw : 0 < vb → w ≤ (F b).card) (hD : 0 < vb → w = 0 ∨ 0 ≤ (Db : ℝ) / S) :
      w * (max 0 (↑vb / S - τ)) ^ 2 / (↑Db / S) ≤ ∑ j ∈ F b, t j := by
    rcases le_or_gt vb 0 with hv | hv
    · rw [max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hv) hS_pos.le])]; simp [hsum0]
    · rcases hD hv with rfl | hDb
      · simp [hsum0]
      · rw [mul_div_assoc]
        refine (mul_le_mul_of_nonneg_right (hw hv) (div_nonneg (sq_nonneg _) hDb)).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hvj, hDj⟩ := hb j (mem_filter.1 hj).2
        have := hvj.resolve_right hv.not_ge; have := hDg j; dsimp [t]; gcongr
  rw [← sum_fiberwise univ bin t, Fintype.sum_option, Fintype.sum_sum_type] at hT
  have hfams := sum_le_sum (s := univ) fun i _ =>
    hbin _ _ _ (some (Sum.inr i)) (hfam · i) (fun _ => hn i)
      fun _ => Or.inr (div_pos (Int.cast_pos.2 (hfamD i)) hS_pos).le
  rw [rowLHS, ← Fin.sum_univ_fun_getElem]; simp only [List.get_eq_getElem] at hfams
  linarith [div_le_div_of_nonneg_left (sq_nonneg τ) hd hdrow, hsum0 none,
    sum_le_sum (s := univ) fun c _ => hbin (x c) _ _ (some (Sum.inl c)) (hcol · c) (hx c) fun hv =>
      (F (some (Sum.inl c))).eq_empty_or_nonempty.imp
        (fun h => by have := hx c hv; simp [F, h] at this; linarith [hx0 c])
        (fun ⟨j₀, hj₀⟩ => (hDg j₀).le.trans (hcol j₀ c (mem_filter.1 hj₀).2).2)]

lemma cast_ediv_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ ↑a / ↑b :=
  (le_div_iff₀ (Int.cast_pos.2 hb)).2 (by exact_mod_cast Int.ediv_mul_le a hb.ne')

lemma first_le (n v D sh : ℤ) (hn : 0 ≤ n) (hD : 0 < D) {τ : ℝ} (hsh : (S : ℝ) * τ ≤ sh) :
    (((n * (max (v - sh) 0) ^ 2) / D : ℤ) : ℝ) ≤ S * (↑n * (max 0 (↑v / S - τ)) ^ 2 / (↑D / S)) := by
  refine (cast_ediv_le _ _ hD).trans ?_; push_cast
  refine le_trans (b := (n : ℝ) * (S * max 0 (↑v / S - τ)) ^ 2 / D) ?_ (le_of_eq (by rw [div_div_eq_mul_div]; ring))
  gcongr; rw [mul_max_of_nonneg _ _ hS_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ hS_pos.ne', max_comm]; gcongr

noncomputable def tgt (w m s : ℝ) : ℝ := (max 0 (w - m)) ^ 2 - 2 * max 0 (w - m) * s

lemma tangent_ineq (w m t : ℝ) : tgt w m (t - m) ≤ (max 0 (w - t)) ^ 2 := by
  unfold tgt; rcases le_total (w - m) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 (w - t))]
  · rw [max_eq_right h]; nlinarith [sq_nonneg (max 0 (w - t) - (w - m)), mul_nonneg h (sub_nonneg.2 (le_max_right 0 (w - t)))]

lemma zipWith3_eq {α β γ δ : Type*} (f : α → β → γ → δ) :
    ∀ l1 l2 l3, List.zipWith3 f l1 l2 l3 = (l1.zip l2).zipWith (fun p c => f p.1 p.2 c) l3
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl
  | _ :: xs, _ :: ys, _ :: zs => congrArg _ (zipWith3_eq f xs ys zs)

lemma sum_zipWith_cast : ∀ (zs : List ℕ) (ys : List ℤ), ys.length = zs.length →
    (List.zipWith (· * ·) (zs >>= fun a => pure (a : ℤ)) ys).sum = ∑ k ∈ range zs.length, ↑(zs.getD k 0) * ys.getD k 0
  | [], _, _ => by simp [Bind.bind]
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have ih := sum_zipWith_cast xs ys (by simpa using h); simp [Bind.bind] at ih
    simp [Bind.bind, sum_range_succ', ih, add_comm]

lemma exists_caseVector (P : ℕ → ℕ → Prop) : ∀ os : List ℕ,
    (∀ k < os.length, (os.getD k 0 = 1 → P k 0 ∨ P k 1) ∧ (os.getD k 0 ≠ 1 → P k 2)) →
    ∃ cs ∈ caseVectors os, cs.length = os.length ∧ ∀ k < os.length, P k (cs.getD k 0)
  | [], _ => ⟨[], by simp [caseVectors], rfl, fun _ hk => by simp at hk⟩
  | o :: os, h => by
    obtain ⟨cs, hcs, hlen, hP⟩ := exists_caseVector (fun k => P (k + 1)) os fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    have h0 := h 0 (Nat.zero_lt_succ _)
    have hext (c) (hc : P 0 c) : ∀ k < (o :: os).length, P k ((c :: cs).getD k 0)
      | 0, _ => hc
      | k + 1, hk => hP k (Nat.lt_of_succ_lt_succ hk)
    by_cases ho : o = 1
    · rcases h0.1 ho with hp | hp <;> exact ⟨_ :: cs, by simp [caseVectors, ho, hcs], by simp [hlen], hext _ hp⟩
    · exact ⟨2 :: cs, by simp [caseVectors, ho, hcs], by simp [hlen], hext 2 (h0.2 ho)⟩

public theorem checkLeaf_sound {L : Leaf} {T : Tree} {val : ℤ} (h : checkLeaf L T = some val)
    (x : Fin L.cols.length → ℝ) (τ : ℕ → ℝ) (hfeas : Feasible L x τ) :
    objective L x ≤ val := by
  unfold checkLeaf at h; split_ifs at h with hwf
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hrb {k} (hk : k < L.rows.length) : bAt (rootBox L) k = (0, rootEnd (rAt L k).d) := by
    rw [bAt, rootBox, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, rAt, List.getD_eq_getElem _ _ hk]
  suffices ∀ box m, verifyTree L T box = some m → box.length = L.rows.length →
      (∀ k < L.rows.length, 0 ≤ (bAt box k).1) →
      (∀ k < L.rows.length, ((bAt box k).1 : ℝ) ≤ τ k * TS ∧ τ k * TS ≤ (bAt box k).2) →
      objective L x ≤ m by
    refine this _ _ h (by simp [rootBox]) (fun k hk => by rw [hrb hk]) fun k hk => ?_
    rw [hrb hk]; obtain ⟨h0, htd, -⟩ := hfeas.2.2.2.2.2 k hk
    refine ⟨by push_cast; exact mul_nonneg h0 (by norm_num [TS]), ?_⟩
    set d := (rAt L k).d; set r := isqrtUp ((d * TS * TS / S).toNat + 1)
    have hS : (0 : ℤ) < S := by norm_num [S]
    have h3 : ((d * TS * TS / S).toNat : ℤ) + 1 ≤ r * r := by
      exact_mod_cast (by unfold r isqrtUp; split_ifs with h; exacts [h.ge, (Nat.lt_succ_sqrt _).le] : _ ≤ r * r)
    have hint : (d : ℝ) * TS * TS < (r : ℝ) * r * S := by
      exact_mod_cast (by nlinarith [Int.lt_ediv_add_one_mul_self (d * TS * TS) hS, Int.self_le_toNat (d * TS * TS / S)] : d * TS * TS < (r : ℤ) * r * S)
    have := (le_div_iff₀ hS_pos).1 htd
    change τ k * TS ≤ r; norm_num [S, TS] at hint this ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  clear h val
  induction T with
  | split k mid l r ihl ihr =>
    intro box m h hlen hlo hτ; simp only [verifyTree] at h
    split at h
    · rename_i a b hk; split_ifs at h with hab
      obtain ⟨m1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨m2, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have hkl : k < box.length := (List.getElem?_eq_some_iff.1 hk).1
      have hgk : bAt box k = (a, b) := by simp [bAt, List.getD_eq_getElem?_getD, hk]
      have hkn := hlen ▸ hkl
      obtain ⟨hτa, hτb⟩ := hτ k hkn; rw [hgk] at hτa hτb
      have ha0 : 0 ≤ a := by simpa only [hgk] using hlo k hkn
      have hset (p i) : bAt (box.set k p) i = if i = k then p else bAt box i := by
        by_cases hi : i = k <;> simp [bAt, List.getD_eq_getElem?_getD, hi, Ne.symm, hkl]
      by_cases hmid : τ k * TS ≤ mid
      · exact (ihl _ _ h1 (by simp [hlen])
          (fun i hi => by rw [hset]; split_ifs; exacts [ha0, hlo i hi])
          (fun i hi => by rw [hset]; split_ifs with hik; exacts [hik ▸ ⟨hτa, hmid⟩, hτ i hi])).trans
          (Int.cast_le.2 (le_max_left m1 m2))
      · exact (ihr _ _ h3 (by simp [hlen])
          (fun i hi => by rw [hset]; split_ifs; exacts [ha0.trans hab.1.le, hlo i hi])
          (fun i hi => by rw [hset]; split_ifs with hik; exacts [hik ▸ ⟨(not_le.1 hmid).le, hτb⟩, hτ i hi])).trans
          (Int.cast_le.2 (le_max_right m1 m2))
    · simp at h
  | node orders certs =>
    intro box m h hbox hlo hτ; simp only [verifyTree] at h
    obtain ⟨v, h, h'⟩ := Option.bind_eq_some_iff.1 h; split_ifs at h'; cases h'
    unfold checkBox at h; dsimp only at h; split_ifs at h with hc
    obtain ⟨hord, hlen, -⟩ := hc
    let step (acc : Option ℤ) (cc : List ℕ × CaseCert) : Option ℤ := acc.bind fun m => match cc.2 with
      | .excluded => if excludable L box cc.1 then some m else none
      | .duals du => (caseValue L box cc.1 du).map (max m)
    have hnone (l) : List.foldl step none l = none := by induction l <;> simp [step, *]
    have hfold (l) (m0) : List.foldl step (some m0) l = some m →
        m0 ≤ m ∧ ∀ cc ∈ l, excludable L box cc.1 = true ∨ ∃ du v, caseValue L box cc.1 du = some v ∧ v ≤ m := by
      induction l generalizing m0 with
      | nil => intro h; cases h; exact ⟨le_rfl, fun _ ha => by simp at ha⟩
      | cons cc l ih =>
        intro h; rw [List.foldl_cons] at h; rcases cc with ⟨cv, cert⟩
        cases cert <;> dsimp only [step, Option.bind_some] at h
        · split_ifs at h with hex
          · exact (ih m0 h).imp_right fun hl b hb => (List.mem_cons.1 hb).elim (· ▸ Or.inl hex) (hl b)
          · rw [hnone] at h; cases h
        · rename_i du; cases hv : caseValue L box cv du with
          | none => rw [hv, Option.map_none, hnone] at h; cases h
          | some v =>
            rw [hv, Option.map_some] at h; obtain ⟨hle, hl⟩ := ih (max m0 v) h
            exact ⟨(le_max_left _ _).trans hle, fun b hb => (List.mem_cons.1 hb).elim
              (· ▸ Or.inr ⟨du, v, hv, (le_max_right _ _).trans hle⟩) (hl b)⟩
    have wf_colD (j : Fin L.cols.length) (k) : 0 < cD L j k := by
      rw [cD, List.getD_eq_getElem?_getD]
      cases h : (L.cols.get j).D[k]? with
      | none => simp
      | some y => simpa using (hwf.1 _ (List.get_mem L.cols j)).2 y (List.mem_of_getElem? h)
    let RH (k : ℕ) (a b : ℤ) (c : ℕ) := ∑ j, (colCost (cV L j k) (cD L j k) a b c : ℝ) * x j ≤ rowBudget (rAt L k) a b c
    obtain ⟨cs, hcs, hcslen, hrel⟩ := exists_caseVector (fun k c => RH k (bAt box k).1 (bAt box k).2 c) orders fun k hk => by
        rw [hord] at hk; obtain ⟨-, -, hrow⟩ := hfeas.2.2.2.2.2 k hk; obtain ⟨hτa, hτb⟩ := hτ k hk
        have ⟨hd, hfam⟩ : 0 < (rAt L k).d ∧ ∀ t ∈ (rAt L k).fam, 0 ≤ t.1 ∧ 0 < t.2.2 := by
          rw [rAt, List.getD_eq_getElem?_getD]
          cases h : L.rows[k]? with | none => simp | some r => simpa using hwf.2 r (List.mem_of_getElem? h)
        set a := (bAt box k).1; set b := (bAt box k).2
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · set m := (↑a + ↑b) / (2 * (TS : ℝ)); set h := (↑b - ↑a) / (2 * (TS : ℝ))
          let tf (t : ℤ × ℤ × ℤ) (s : ℝ) := (t.1 : ℝ) * tgt (↑t.2.1 / S) m s / (↑t.2.2 / S)
          let colT (s : ℝ) := ∑ j, x j * tgt (↑(cV L j k) / S) m s / (↑(cD L j k) / S)
          let famT (s : ℝ) := ((rAt L k).fam.map (tf · s)).sum
          let quadT (s : ℝ) := (m ^ 2 + 2 * m * s) / (↑(rAt L k).d / S)
          let tline (s : ℝ) := colT s + famT s + quadT s
          have hG : tline (τ k - m) ≤ 1 := by
            rw [rowLHS] at hrow; dsimp [tline, colT, famT, quadT]
            linarith [sum_le_sum (s := univ) fun (j : Fin L.cols.length) _ =>
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (tangent_ineq (↑(cV L j k) / S) m (τ k)) (hfeas.1 j))
                  (div_nonneg (Int.cast_pos.2 (wf_colD j k)).le hS_pos.le),
              List.sum_le_sum (l := (rAt L k).fam) (f := (tf · (τ k - m))) fun t ht =>
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (tangent_ineq (↑t.2.1 / S) m (τ k)) (Int.cast_nonneg (hfam t ht).1))
                  (div_nonneg (Int.cast_pos.2 (hfam t ht).2).le hS_pos.le),
              div_le_div_of_nonneg_right (show m ^ 2 + 2 * m * (τ k - m) ≤ τ k ^ 2 by nlinarith [sq_nonneg (τ k - m)])
                (div_nonneg (Int.cast_pos.2 hd).le hS_pos.le)]
          have haff (s) : tline s = tline 0 + s * (tline 1 - tline 0) := by
            have hcol : colT s = colT 0 + s * (colT 1 - colT 0) := by
              dsimp [colT]; rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun j _ => by simp only [tgt]; ring
            have hfam' (l : List (ℤ × ℤ × ℤ)) : (l.map (tf · s)).sum =
                (l.map (tf · 0)).sum + s * ((l.map (tf · 1)).sum - (l.map (tf · 0)).sum) := by
              induction l with | nil => simp | cons t l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; simp only [tf, tgt]; ring
            dsimp [tline, famT, quadT]; linear_combination hcol + hfam' (rAt L k).fam
          have hcase (c : ℕ) (hc : c = 0 ∨ c = 1) (htle : tline ((2 * ↑c - 1) * h) ≤ 1) : RH k a b c := by
            set s := (2 * (c : ℝ) - 1) * h
            refine le_trans (b := S * colT s) ?_ ((mul_le_mul_of_nonneg_left (c := 1 - famT s - quadT s) (by dsimp [tline] at htle; linarith) hS_pos.le).trans ?_)
            · rw [mul_sum]; refine sum_le_sum fun j _ => ?_
              set v := cV L j k; set D := cD L j k; set x₀ := v - (a + b) * HS
              rw [colCost, ite_eq_right (by omega)]
              refine (mul_le_mul_of_nonneg_right ((cast_ediv_le _ D (wf_colD j k)).trans (c := S * tgt (↑v / S) m s * S / D) (by
                rw [Int.cast_mul]; refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS_pos.le) (Int.cast_pos.2 (wf_colD j k)).le
                unfold tangentCost; dsimp only
                have hxr : (x₀ : ℝ) = S * (↑v / S - m) := by dsimp [x₀, m]; norm_num [S, TS, HS]; ring
                by_cases hle : x₀ ≤ 0
                · rw [ite_eq_left hle, tgt, max_eq_left (by nlinarith [hS_pos, (Int.cast_nonpos (R := ℝ)).2 hle])]; simp
                · rw [ite_eq_right hle, tgt, max_eq_right (by nlinarith [hS_pos, (Int.cast_pos (R := ℝ)).2 (not_le.1 hle)])]
                  refine (cast_ediv_le _ _ (by norm_num [S])).trans (le_of_eq ?_)
                  rcases hc with rfl | rfl <;> (dsimp [x₀, s, m, h]; norm_num [S, TS, HS]; ring)))
                (hfeas.1 j)).trans_eq (by rw [div_div_eq_mul_div]; ring)
            · rw [rowBudget, ite_eq_right (by omega)]; dsimp only
              refine le_trans (le_of_eq ?_) ((Rat.cast_le.2 (Int.le_ceil _)).trans_eq (Rat.cast_intCast _))
              push_cast; rw [List.map_map, mul_comm (S : ℝ), sub_right_comm]
              dsimp [famT, quadT, s, m, h]; congr 1; congr 1
              · congr 1; rcases hc with rfl | rfl <;> (push_cast; norm_num; ring)
              · congr 1; refine List.map_congr_left fun t _ => ?_; dsimp only [Function.comp_def, tf]
                push_cast; congr 2; unfold tangentExact tgt; dsimp only
                rcases hc with rfl | rfl
                · rw [ite_eq_left rfl]; push_cast; rw [max_comm]; ring
                · rw [ite_eq_right one_ne_zero]; split_ifs with hpos
                  · push_cast; rw [max_comm]; ring
                  · rw [max_eq_left (by exact_mod_cast (le_max_left _ _).trans (not_lt.1 hpos) :
                      (t.2.1 : ℝ) / S - (↑a + ↑b) / (2 * (TS : ℝ)) ≤ 0)]; simp
          have h1 : -h ≤ τ k - m ∧ τ k - m ≤ h := by dsimp [m, h]; norm_num [TS] at hτa hτb ⊢; constructor <;> linarith
          rw [haff (τ k - m)] at hG
          rcases le_total 0 (tline 1 - tline 0) with hQ | hQ
          · exact Or.inl (hcase 0 (Or.inl rfl) (by rw [haff]; norm_num; nlinarith))
          · exact Or.inr (hcase 1 (Or.inr rfl) (by rw [haff]; norm_num; nlinarith))
        · have hsh : (S : ℝ) * τ k ≤ ↑(b * (S / TS)) := by push_cast; norm_num [S, TS] at hτb ⊢; linarith
          dsimp only [RH]; simp only [colCost, rowBudget, ite_true, Int.cast_sub]
          have hcols := sum_le_sum (s := univ) fun (j : Fin L.cols.length) _ => by
            have h := mul_le_mul_of_nonneg_right (first_le 1 (cV L j k) (cD L j k) _ zero_le_one (wf_colD j k) hsh) (hfeas.1 j)
            rw [Int.cast_one, one_mul, one_mul, mul_assoc, div_mul_eq_mul_div] at h
            conv_rhs at h => rw [mul_comm _ (x j)]
            exact h
          rw [← mul_sum] at hcols
          have hfamb := List.sum_le_sum (l := (rAt L k).fam) (f := Int.cast ∘ fun t => t.1 * (max (t.2.1 - b * (S / TS)) 0) ^ 2 / t.2.2)
            fun t ht => first_le t.1 t.2.1 t.2.2 _ (hfam t ht).1 (hfam t ht).2 hsh
          rw [← List.map_map, ← Int.cast_list_sum, List.sum_map_mul_left] at hfamb
          have : (((S * S * a * a) / (TS * TS * (rAt L k).d) : ℤ) : ℝ) ≤ S * (τ k ^ 2 / (↑(rAt L k).d / S)) := by
            refine (cast_ediv_le _ _ (mul_pos (by norm_num [TS]) hd)).trans ?_
            push_cast; rw [div_mul_eq_div_div, div_div_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right (Int.cast_pos.2 hd)]
            norm_num [S, TS] at hτa ⊢; nlinarith [mul_self_le_mul_self (Int.cast_nonneg (hlo k hk)) hτa]
          have key := mul_le_mul_of_nonneg_left hrow hS_pos.le
          rw [rowLHS, mul_add, mul_sub, mul_one] at key; linarith
    rw [hord] at hcslen hrel
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcs
    have hcv := (hfold _ _ h).2 _ (List.getElem_mem (by simp [hlen, hi] : i < ((caseVectors orders).zip certs).length))
    rw [List.getElem_zip] at hcv
    set cv := (caseVectors orders)[i]
    have hbg {k} (hk : k < L.rows.length) : (budgets L box cv).getD k 0 = rowBudget (rAt L k) (bAt box k).1 (bAt box k).2 (cv.getD k 0) := by
      rw [budgets, zipWith3_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith, List.getElem_zip]
      simp [rAt, bAt, hk, hbox ▸ hk, hcslen ▸ hk]
    have hcg {col : Col} (hcol : col ∈ L.cols) {k} (hk : k < L.rows.length) :
        (colCosts col box cv).getD k 0 = colCost (col.v.getD k 0) (col.D.getD k 1) (bAt box k).1 (bAt box k).2 (cv.getD k 0) := by
      obtain ⟨hv, hD⟩ := (hwf.1 _ hcol).1
      rw [colCosts, zipWith3_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith, List.getElem_zip, List.getElem_zip]
      simp [bAt, hbox ▸ hk, hv ▸ hk, hD ▸ hk, hcslen ▸ hk]
    rcases hcv with hex | ⟨du, v, hv, hvm⟩
    · exfalso
      obtain ⟨k, hk, hk'⟩ := List.any_eq_true.1 hex; rw [List.mem_range] at hk
      rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk'
      obtain ⟨hneg, hcost⟩ := hk'; rw [hbg hk] at hneg
      exact not_lt.2 ((sum_nonneg (s := univ) fun (j : Fin L.cols.length) _ => by
        have h1 := hcost _ (List.get_mem L.cols j); rw [decide_eq_true_eq, hcg (List.get_mem L.cols j) hk] at h1
        exact mul_nonneg (Int.cast_nonneg h1) (hfeas.1 j)).trans (hrel k hk)) (by exact_mod_cast hneg)
    · refine le_trans ?_ (Int.cast_le.2 hvm)
      obtain ⟨hx, hW, hC, hNH, hE, -⟩ := hfeas
      unfold caseValue at hv; split_ifs at hv with hcond
      obtain ⟨hZ, hcols⟩ := hcond; obtain rfl := Option.some.inj hv
      have h1 := sum_le_sum (s := univ) fun (j : Fin L.cols.length) _ => by
        have hmem := List.get_mem L.cols j; obtain ⟨hv', hD'⟩ := (hwf.1 _ hmem).1
        have hc1 := List.all_eq_true.mp hcols _ hmem
        rw [decide_eq_true_eq, sum_zipWith_cast _ _ (by simp [colCosts, zipWith3_eq, hZ, hbox, hcslen]; exact ⟨hv'.ge, hD'.ge⟩), hZ,
          sum_congr rfl fun k hk => by rw [hcg hmem (mem_range.1 hk)]] at hc1
        exact mul_le_mul_of_nonneg_right (by have := (Int.cast_le (R := ℝ)).2 hc1; push_cast at this; exact this) (hx j)
      rw [sum_zipWith_cast _ _ (by simp [budgets, zipWith3_eq, hZ, hbox, hcslen]), hZ,
        sum_congr rfl fun k hk => by rw [hbg (mem_range.1 hk)]]
      have h2 := sum_le_sum fun k (hk : k ∈ range L.rows.length) => mul_le_mul_of_nonneg_left (hrel k (mem_range.1 hk)) (Nat.cast_nonneg (du.Z.getD k 0))
      simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc, ← mul_sum] at h1
      rw [objective]; simp only [cV, cD, List.get_eq_getElem] at hW hC hNH hE h1 h2 ⊢
      rw [sum_comm, hE] at h1; simp_rw [← mul_sum] at h1
      have hDS : (0 : ℤ) < DS := by norm_num [DS]
      have hcd (n : ℤ) : (n : ℝ) ≤ DS * ceilDiv n DS := by
        exact_mod_cast (by unfold ceilDiv; linarith [Int.ediv_mul_le (-n) hDS.ne'] : n ≤ DS * ceilDiv n DS)
      push_cast; rw [add_comm (↑L.first + ↑L.final : ℝ), add_assoc]
      refine add_le_add_left (le_of_mul_le_mul_left (a := (DS : ℝ)) (le_trans ?_ (hcd _)) (Int.cast_pos.2 hDS)) _
      push_cast
      linarith [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg du.Y),
        mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg du.V), mul_le_mul_of_nonneg_left hNH (Nat.cast_nonneg du.U)]

public theorem checkLeaf_lt {L : Leaf} {T : Tree} {val : ℤ} (h : checkLeaf L T = some val) :
    val < S := by
  unfold checkLeaf at h; split_ifs at h
  revert val; generalize rootBox L = box
  induction T generalizing box with
  | split k mid l r ihl ihr =>
    intro m h; simp only [verifyTree] at h; split at h
    · split_ifs at h; obtain ⟨m1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨m2, h3, rfl⟩ := Option.map_eq_some_iff.1 h2; exact max_lt (ihl _ h1) (ihr _ h3)
    · simp at h
  | node orders certs =>
    intro m h; simp only [verifyTree] at h
    obtain ⟨_, _, h'⟩ := Option.bind_eq_some_iff.1 h; split_ifs at h' with hvS; cases h'; exact hvS

public theorem certified {L : Leaf} {T : Tree} {val : ℤ} (h : checkLeaf L T = some val)
    (x : Fin L.cols.length → ℝ) (τ : ℕ → ℝ) (hfeas : Feasible L x τ) :
    objective L x < S :=
  lt_of_le_of_lt (checkLeaf_sound h x τ hfeas) (by exact_mod_cast checkLeaf_lt h)

end GradedNear.Cert
