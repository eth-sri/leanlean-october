module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Instances.Classes

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def chunksBody : Stmt :=
  .set 6 (k 0) ;; .set 9 (k 0) ;;
  .while (v 6 <' v 1) (
    (.set 7 (M (v 0 +' v 6)) ;; .set 8 (M (v 0 +' v 6 +' k 1)) ;;
     .while (v 7 <' v 8) (
       .set 10 (v 8 -' v 7) ;; .ite (v 2 <' v 10) (.set 10 (v 2)) .skip ;;
       .store (v 3 +' v 9) (v 6) ;; .store (v 4 +' v 9) (v 7) ;; .store (v 5 +' v 9) (v 10) ;;
       .set 9 (v 9 +' k 1) ;; .set 7 (v 7 +' v 10))) ;;
    .set 6 (v 6 +' k 1)) ;;
  .set 0 (v 9)

def tChunks (p nCh : ℕ) : ℕ := 37 * nCh + 24 * p + 10

structure ChunksArgs : Type where
  (cls p cap cr cl cw R B : ℕ)
  (C : List ℕ)

abbrev ChunksArgs.vals (x : ChunksArgs) : List ℤ := [x.cls, x.p, x.cap, x.cr, x.cl, x.cw]
abbrev ChunksArgs.table (x : ChunksArgs) : List Chunk := chunkTabOf x.p x.cap x.C
abbrev ChunksArgs.Same (x : ChunksArgs) (μ μ' : ℕ → ℤ) : Prop := SameOutside3 μ μ' x.cr x.R x.cl x.R x.cw x.R

structure ChunksPre (lim : Limits) (μ : ℕ → ℤ) (x : ChunksArgs) : Prop where
  seg : SegN μ x.cls x.C
  len : x.C.length = x.p + 1
  le : ∀ s ∈ x.C, s ≤ x.B
  room : (chunkTabOf x.p x.cap x.C).length ≤ x.R
  hcap : 1 ≤ x.cap := by light_arith
  hB : x.B < lim.space := by light_arith
  cls_le : x.cls + (x.p + 1) < lim.space := by light_arith
  cr_le : x.cr + x.R < lim.space := by light_arith
  cl_le : x.cl + x.R < lim.space := by light_arith
  cw_le : x.cw + x.R < lim.space := by light_arith
  cls_cr : Apart x.cls (x.p + 1) x.cr x.R := by light_arith
  cls_cl : Apart x.cls (x.p + 1) x.cl x.R := by light_arith
  cls_cw : Apart x.cls (x.p + 1) x.cw x.R := by light_arith
  cr_cl : Apart x.cr x.R x.cl x.R := by light_arith
  cr_cw : Apart x.cr x.R x.cw x.R := by light_arith
  cl_cw : Apart x.cl x.R x.cw x.R := by light_arith

private def tabAt (cap : ℕ) (C : List ℕ) (rho i : ℕ) : List Chunk :=
  (List.range rho).flatMap (fun r => chunksOf cap (C.getD r 0) (C.getD (r + 1) 0) r) ++
    (chunksOf cap (C.getD rho 0) (C.getD (rho + 1) 0) rho).take i

private abbrev TabInv (μ μ' : ℕ → ℤ) (x : ChunksArgs) (T : List Chunk) : Prop :=
  SegN μ' x.cr (T.map (·.residue)) ∧ SegN μ' x.cl (T.map (·.start)) ∧ SegN μ' x.cw (T.map (·.len)) ∧ x.Same μ μ'

private abbrev ChLoc (x : ChunksArgs) (rho pos hi cnt len : ℤ) : List ℤ :=
  [x.cls, x.p, x.cap, x.cr, x.cl, x.cw, rho, pos, hi, cnt, len]

private theorem tabAt_row (cap : ℕ) (C : List ℕ) (rho : ℕ) :
    tabAt cap C rho ((C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap) = tabAt cap C (rho + 1) 0 := by
  have hl : (chunksOf cap (C.getD rho 0) (C.getD (rho + 1) 0) rho).length = (C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap := by simp [chunksOf]
  rw [tabAt, ← hl, List.take_length, tabAt, List.range_succ, List.flatMap_append]; simp

private theorem chunksClass_ends {μ : ℕ → ℤ} {x : ChunksArgs} {rho : ℕ} {pos₀ end₀ len₀ : ℤ} {μ' : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (pre : ChunksPre lim μ x) (hrho : rho < x.p)
    (hT : TabInv μ μ' x (tabAt x.cap x.C rho 0)) :
    Ends lim P d
      (.set 7 (M (v 0 +' v 6)) ;; .set 8 (M (v 0 +' v 6 +' k 1)) ;;
       .while (v 7 <' v 8) (
         .set 10 (v 8 -' v 7) ;; .ite (v 2 <' v 10) (.set 10 (v 2)) .skip ;;
         .store (v 3 +' v 9) (v 6) ;; .store (v 4 +' v 9) (v 7) ;; .store (v 5 +' v 9) (v 10) ;;
         .set 9 (v 9 +' k 1) ;; .set 7 (v 7 +' v 10)))
      ⟨frame (ChLoc x rho pos₀ end₀ (tabAt x.cap x.C rho 0).length len₀), μ'⟩
      (37 * ((x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap) + 16)
      fun σ' => ∃ (pos hi len : ℤ) (μ₁ : ℕ → ℤ),
        σ' = ⟨frame (ChLoc x rho pos hi (tabAt x.cap x.C (rho + 1) 0).length len), μ₁⟩ ∧
        TabInv μ μ₁ x (tabAt x.cap x.C (rho + 1) 0) := by
  light_facts pre
  have hst : ∀ {t}, t ≤ x.p → μ' (x.cls + t) = (x.C.getD t 0 : ℕ) ∧ x.C.getD t 0 ≤ x.B := fun {t} ht => by
    have hl : t < x.C.length := by omega
    rw [hT.2.2.2 _ ⟨by omega, by omega, by omega⟩, pre.seg.read hl]
    exact ⟨rfl, by rw [List.getD_eq_getElem _ 0 hl]; exact pre.le _ (List.getElem_mem hl)⟩
  obtain ⟨hreadLo, hloB⟩ := hst (show rho ≤ x.p by omega)
  obtain ⟨hreadHi, hhiB⟩ := hst (show rho + 1 ≤ x.p by omega)
  have hsucc : ∀ i < (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap,
      tabAt x.cap x.C rho (i + 1) = tabAt x.cap x.C rho i ++
        [⟨rho, x.C.getD rho 0 + i * x.cap, min x.cap (x.C.getD (rho + 1) 0 - x.C.getD rho 0 - i * x.cap)⟩] := fun i hi => by
    have hr : i < (chunksOf x.cap (x.C.getD rho 0) (x.C.getD (rho + 1) 0) rho).length := by simpa [chunksOf] using hi
    rw [tabAt, tabAt, ← List.take_append_getElem hr, List.append_assoc]; simp [chunksOf]
  have hlenlt : ∀ i < (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap, (tabAt x.cap x.C rho i).length < x.table.length := fun i hi => by
    have hrows := List.sum_map_range_mono (fun r => (chunksOf x.cap (x.C.getD r 0) (x.C.getD (r + 1) 0) r).length) (show rho + 1 ≤ x.p by omega)
    rw [List.range_succ, List.map_append, List.sum_append] at hrows
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hrows
    have hall : x.table.length = ((List.range x.p).map fun r => (chunksOf x.cap (x.C.getD r 0) (x.C.getD (r + 1) 0) r).length).sum := by
      rw [ChunksArgs.table, chunkTabOf, List.length_flatMap]
    have hlr : (chunksOf x.cap (x.C.getD rho 0) (x.C.getD (rho + 1) 0) rho).length = (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap := by simp [chunksOf]
    rw [hall, tabAt, List.length_append, List.length_flatMap, List.length_take]; omega
  have hiff : ∀ i, i < (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap ↔ i * x.cap < x.C.getD (rho + 1) 0 - x.C.getD rho 0 :=
    fun _ => Nat.lt_ceilDiv_iff pre.hcap
  have hroom : x.table.length ≤ x.R := pre.room
  rw [← tabAt_row x.cap x.C rho]
  generalize x.C.getD rho 0 = lo at *; generalize x.C.getD (rho + 1) 0 = hi at *
  generalize (hi - lo) ⌈/⌉ x.cap = rounds at *
  have haddr : ((x.cls : ℤ) + rho + 1).toNat = x.cls + (rho + 1) := by omega
  light_set lo using hreadLo; light_set hi using haddr, hreadHi
  refine Ends.whileBlock (fun i σ => ∃ (len : ℤ) (μ₁ : ℕ → ℤ),
      σ = ⟨frame (ChLoc x rho (lo + min (i * x.cap) (hi - lo) : ℕ) hi (tabAt x.cap x.C rho i).length len), μ₁⟩ ∧
      TabInv μ μ₁ x (tabAt x.cap x.C rho i)) rounds ⟨len₀, μ', by simp, hT⟩
    (fun i _ hround ⟨len, μ₁, hσ, hsr, hsl, hsw, hsm⟩ => by
      subst hσ
      have hlt : i * x.cap < hi - lo := (hiff i).1 hround; have hlen := hlenlt i hround
      set T := tabAt x.cap x.C rho i
      set c : Chunk := ⟨rho, lo + i * x.cap, min x.cap (hi - lo - i * x.cap)⟩
      have hpush : TabInv μ (Function.update (Function.update (Function.update μ₁ (x.cr + T.length) c.residue)
          (x.cl + T.length) c.start) (x.cw + T.length) c.len) x (T ++ [c]) := by
        have hr := hsr.snoc c.residue
        have hl := SegN.snoc (hsl.update_out (b := x.cr + T.length) (by simp; omega) (c.residue : ℤ)) c.start
        have hw' := SegN.snoc ((hsw.update_out (b := x.cr + T.length) (by simp; omega) (c.residue : ℤ)).update_out
          (b := x.cl + T.length) (by simp; omega) (c.start : ℤ)) c.len
        simp only [List.length_map] at hr hl hw'
        exact ⟨by rw [List.map_append]; exact (hr.update_out (by simp; omega) _).update_out (by simp; omega) _,
          by rw [List.map_append]; exact hl.update_out (by simp; omega) _, by rw [List.map_append]; exact hw',
          fun b hb => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hsm b hb⟩
      rw [← hsucc i hround] at hpush
      rw [show lo + min (i * x.cap) (hi - lo) = lo + i * x.cap by omega]
      have hrun : (Stmt.set 10 (v 8 -' v 7) ;; .ite (v 2 <' v 10) (.set 10 (v 2)) .skip ;;
          .store (v 3 +' v 9) (v 6) ;; .store (v 4 +' v 9) (v 7) ;; .store (v 5 +' v 9) (v 10) ;;
          .set 9 (v 9 +' k 1) ;; .set 7 (v 7 +' v 10)).Runs lim
          ⟨frame (ChLoc x rho (lo + i * x.cap : ℕ) hi T.length len), μ₁⟩
          (· = ⟨frame (ChLoc x rho (lo + i * x.cap + min x.cap (hi - (lo + i * x.cap)) : ℕ) hi (T.length + 1 : ℕ)
              (min x.cap (hi - (lo + i * x.cap)) : ℕ)),
            Function.update (Function.update (Function.update μ₁ (x.cr + T.length) rho) (x.cl + T.length) (lo + i * x.cap : ℕ))
              (x.cw + T.length) (min x.cap (hi - (lo + i * x.cap)) : ℕ)⟩) := by
        set pos := lo + i * x.cap
        by_cases hcp : x.cap < hi - pos
        · have ht : (x.cap : ℤ) < (hi : ℤ) - pos := by omega
          rw [show min x.cap (hi - pos) = x.cap by omega]
          exact ⟨by light_side [update_frame_setLocal, ht], by simp [update_frame_setLocal, ht]⟩
        · have ht : ¬ (x.cap : ℤ) < (hi : ℤ) - pos := by omega
          rw [show min x.cap (hi - pos) = hi - pos by omega]
          exact ⟨by light_side [update_frame_setLocal, ht], by simp [update_frame_setLocal, ht, Nat.cast_sub (show pos ≤ hi by omega)]⟩
      refine ⟨by simp, by simp; omega, hrun.mono fun _ h => by
        subst h
        have hleft : hi - (lo + i * x.cap) = hi - lo - i * x.cap := by omega
        have hnext : lo + i * x.cap + min x.cap (hi - lo - i * x.cap) = lo + min ((i + 1) * x.cap) (hi - lo) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hlen' : (tabAt x.cap x.C rho (i + 1)).length = T.length + 1 := by rw [hsucc i hround, List.length_append, List.length_singleton]
        exact ⟨(min x.cap (hi - lo - i * x.cap) : ℕ), _, by rw [hleft, hnext, hlen'], hpush⟩⟩)
    (fun _ ⟨_, μ₁, hσ, hT₁⟩ => by
      subst hσ; have : ¬ rounds * x.cap < hi - lo := fun h => absurd ((hiff rounds).2 h) (lt_irrefl _)
      exact ⟨by simp, by simp; omega, _, _, _, μ₁, rfl, hT₁⟩) (by simp; omega)

theorem chunks_meets {pChunks : ℕ} (hP : P[pChunks]? = some chunksBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (x : ChunksArgs) (μ : ℕ → ℤ) (pre : ChunksPre lim μ x) :
    Meets lim P pChunks d x.vals μ (tChunks x.p x.table.length) fun r μ' =>
      r = (x.table.length : ℕ) ∧ SegN μ' x.cr (x.table.map (·.residue)) ∧
        SegN μ' x.cl (x.table.map (·.start)) ∧ SegN μ' x.cw (x.table.map (·.len)) ∧ x.Same μ μ' := by
  refine .of_body hP ?_
  light_facts pre
  have hsum : ∀ q, ∑ rho ∈ Finset.range q, (4 + (37 * ((x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap) + 20)) =
      37 * (tabAt x.cap x.C q 0).length + 24 * q := by
    intro q; induction q with
    | zero => simp [tabAt]
    | succ q ih =>
      have hrow : (tabAt x.cap x.C (q + 1) 0).length = (tabAt x.cap x.C q 0).length + (x.C.getD (q + 1) 0 - x.C.getD q 0) ⌈/⌉ x.cap := by
        rw [← tabAt_row x.cap x.C q]; simp [tabAt, chunksOf]
      rw [Finset.sum_range_succ, ih, hrow]; omega
  have hend : tabAt x.cap x.C x.p 0 = x.table := by rw [tabAt, List.take_zero, List.append_nil]; rfl
  have hsumP := hsum x.p; rw [hend] at hsumP
  unfold chunksBody tChunks
  light_set (0 : ℕ); light_set (0 : ℕ)
  refine Ends.next _ (Ends.while (fun rho σ => ∃ (pos hi len : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame (ChLoc x rho pos hi (tabAt x.cap x.C rho 0).length len), μ'⟩ ∧ TabInv μ μ' x (tabAt x.cap x.C rho 0)) x.p
    (fun rho => 37 * ((x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap) + 20)
    ⟨0, 0, 0, μ, by simpa [tabAt] using (frame_append_zeros [(x.cls : ℤ), x.p, x.cap, x.cr, x.cl, x.cw, 0, 0, 0, 0] 1).symm,
      by simp [tabAt, SegN], by simp [tabAt, SegN], by simp [tabAt, SegN], .refl⟩
    (fun rho _ hrho ⟨_, _, _, μ', hσ, hT⟩ => by
      subst hσ
      refine ⟨by simp, by simp; omega, Ends.next _ ((chunksClass_ends hw pre hrho hT).mono le_rfl ?_) (by omega)⟩
      rintro _ ⟨pos₁, hi₁, len₁, μ₁, rfl, hT₁⟩; light_set (rho + 1 : ℕ); exact ⟨pos₁, hi₁, len₁, μ₁, by simp, hT₁⟩)
    (fun _ ⟨_, _, _, μ', hσ, hT⟩ => by
      subst hσ; rw [hend] at hT
      exact ⟨by simp, by simp, Ends.setTo ((tabAt x.cap x.C x.p 0).length : ℕ)
        ⟨by simp [hend], hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩ (by simp) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩))
    (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)

end Light.Sec3
