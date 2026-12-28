module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildPass
public import Chazelle.Core.SortRam

/-!
# WP-C (BuildNF), RAM part 14: one iteration of the main pass

`passBody_step`: from `PassInv m` (with `m < 2K`), one execution of `passBody` reaches
`PassInv (m + 1)`, in at most `11700` steps.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs
open BuildNF (wposOf chordRec arcRec arcW cw stk topR gapP gapsB cf af)

@[expose] public section

variable {M : Model} {L : List (ℕ × ℕ × ℕ)} {E l : List ℕ}
  {D H T SE B CT AT ST WT lo hd m r k : ℕ} {mB : ℕ → ℕ} {c₀ d : Config}

theorem wr5_in (m : ℕ → ℕ) (b v0 v1 v2 v3 v4 f : ℕ) (hf : f < 5) :
    wr5 m b v0 v1 v2 v3 v4 (b + f) =
      if f = 0 then v0 else if f = 1 then v1 else if f = 2 then v2 else if f = 3 then v3 else v4 := by
  grind [wr5]

theorem wr5_out (m : ℕ → ℕ) (b v0 v1 v2 v3 v4 a : ℕ) (ha : a < b ∨ b + 5 ≤ a) :
    wr5 m b v0 v1 v2 v3 v4 a = m a := by
  unfold wr5
  ifs_omega

section exec

variable {P : Polygon} {W : ℕ}

/-- The stack top from the invariant. -/
theorem PassInv.top
    {F : PassFix P W M L E D H T SE B CT AT ST WT lo hd mB}
    (I : PassInv F c₀ d m) :
    (if d.nreg 43101 = 0 then 0 else d.nmem (d.nreg 44006 + d.nreg 43101 - 1)) = topR E m := by
  rw [BuildNF.topR_eq, I.r101, I.rST]
  split_ifs with h
  · rfl
  · rw [show ST + (stk E m).length - 1 = ST + ((stk E m).length - 1) by omega]
    exact auto I.stack

end exec

theorem wr_passBody : wrM Bpass passBody = true := by
  have h2 : ∀ dst, (dst = 43115 ∨ dst = 43117) → wrM Bpass (topS dst) = true := fun dst hd =>
    wrM_of_wr (auto wr_mono _ (wr_topS dst))
  decide

theorem Bpass_false (h : r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40103 ≤ r ∧ r < 41110) ∨
    (41120 ≤ r ∧ r < 42110) ∨ (42117 < r ∧ r < 43100) ∨ (43104 ≤ r ∧ r < 43106) ∨
    (43106 < r ∧ r < 43110) ∨ (43111 < r ∧ r < 43113) ∨ (43117 < r ∧ r < 43120) ∨
    (43128 ≤ r ∧ r < 43130) ∨ (43135 ≤ r ∧ r < 43140) ∨ (43142 < r ∧ r < 43150) ∨ 43151 < r) :
    Bpass r = false := by
  simp only [Bpass, Bgap_false (r := r) (by omega), Bstep, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem getD_dropLast (hk : k < l.dropLast.length) :
    l.dropLast.getD k 0 = l.getD k 0 := by
  grind

section step

variable {P : Polygon} {W : ℕ}

section
variable (F : PassFix P W M L E D H T SE B CT AT ST WT lo hd mB)

set_option maxHeartbeats 4000000 in
/-- **One iteration of the main pass.** -/
theorem passBody_step
    (I : PassInv F c₀ d m) (hm : m < E.length) (hw : WordsBounded W d) :
    ∃ d' k, Exec P W passBody d d' k ∧ k ≤ 11700 ∧ 12 ≤ k ∧ WordsBounded W d' ∧
      PassInv F c₀ d' (m + 1) := by
  have hN := F.len
  set K := L.length with hK
  set N := E.length with hNdef
  have hl1 := F.l1; have hl2 := F.l2; have hl3 := F.l3; have hl4 := F.l4; have hl5 := F.l5
  have hTH := F.TH; have hBH := F.BH; have hSEH := F.SEH; have hHW := F.HW
  set c := E.getD m 0 with hc
  have hcN : c < N := by have := BuildNF.getD_lt_of_perm F.inp.perm hm; omega
  set x := c / 2 with hx
  have hxK : x < K := by omega
  obtain ⟨re, rh, rpar, rch⟩ := auto F.recs c
  have lowd := I.low
  -- 1. the current code
  obtain ⟨d₁, k₁, x₁, hk₁, v10, v11, v12, v13, v14, f₁⟩ := auto curS_exec (P := P) d hw (c := c) (by rwd [I.r103, lowd, F.codes m hm]) I.rT I.r1a I.r1
  rwd [lowd, re] at v10
  rwd [lowd, rh] at v11
  rwd [lowd, rpar] at v12
  rwd [lowd, rch] at v13 v14
  have g₁ : agreesOn r d₁ d, Bpass r = false := by grind
  have s₁ : d₁.nreg 43101 = d.nreg 43101 := by grind
  -- 2. the label before
  obtain ⟨d₂, k₂, x₂, hk₂, v15, f₂⟩ := topS_exec (P := P) d₁ x₁.wb_right (dst := 43115)
    (by rwd [g₁, I.r0])
    (by rwd [g₁, I.r1])
    (by rwd [g₁, s₁, I.rST, I.r101]; have := I.sp_le; omega)
  rw [g₁ 44006 (auto Bpass_false), s₁, f₁.2.2.1, I.top] at v15
  have g₂ : keeps d₂ d₁ [43115, 43116] := by grind
  have mm₂ : d₂.nmem = d.nmem := by grind
  -- 3. the stack step
  have x13 : d₂.nreg 43113 = x := by grind
  have x14 : d₂.nreg 43114 = x + 1 := by grind
  have b₂ : d₂.nreg 43001 = B := by
    rwd [g₂, g₁ 43001 (auto Bpass_false), I.rB]
  have ct₂ : d₂.nreg 44001 = CT := by
    rwd [g₂, g₁ 44001 (auto Bpass_false), I.rCT]
  have st₂ : d₂.nreg 44006 = ST := by
    rwd [g₂, g₁ 44006 (auto Bpass_false), I.rST]
  have o₂ : d₂.nreg 43011 = 1 := by
    rwd [g₂, g₁ 43011 (auto Bpass_false), I.r1]
  have sp₂ : d₂.nreg 43101 = (stk E m).length := by
    rwd [g₂, s₁, I.r101]
  have hsp := I.sp_le
  obtain ⟨d₃, k₃, x₃, hk₃, f₃, hpop, hpush⟩ := auto stepS_exec (P := P) d₂ x₂.wb_right
  have hpopiff : d₂.nreg 43115 = d₂.nreg 43114 ↔ x ∈ (cw E).take m := by
    rw [v15, x14]; exact F.inp.pop_iff hm
  have S₃ : d₃.nreg 43101 = (stk E (m + 1)).length ∧ (stk E (m + 1)).length ≤ m + 1 ∧
      (∀ k, k < (stk E (m + 1)).length → d₃.nmem (ST + k) = (stk E (m + 1)).getD k 0 + 1) ∧
      (∀ a, (a < CT ∨ (CT + 5 * K ≤ a ∧ a < ST) ∨ ST + N ≤ a) → d₃.nmem a = d.nmem a) ∧
      (∀ x', x' < K → x' ∈ (cw E).take (m + 1) → ∀ f, f < 5 →
        d₃.nmem (CT + 5 * x' + f) = cf (chordRec M P.sheared L E x') f) := by
    by_cases hin : x ∈ (cw E).take m
    · -- pop
      obtain ⟨p1, p2⟩ := hpop (hpopiff.2 hin)
      obtain ⟨e1, e2⟩ := BuildNF.stk_pop hm (auto (BuildNF.topR_eq_succ_iff E m x).1)
      refine ⟨by omega, by omega, fun k hk => ?_, by grind,
        fun x' hx' hin' f hf => ?_⟩
      · rw [p2, mm₂, auto I.stack k, e1, auto getD_dropLast]
      · rw [p2, mm₂]
        rw [BuildNF.take_succ_cw hm, List.mem_append, List.mem_singleton] at hin'
        rcases hin' with h' | h'
        · exact I.chords x' hx' h' f hf
        · subst h'; exact I.chords _ hx' hin f hf
    · -- push
      obtain ⟨p1, p2⟩ := auto hpush
      have e1 := BuildNF.stk_push hm fun h' =>
          hin ((F.inp.pop_iff hm).1 ((BuildNF.topR_eq_succ_iff E m x).2 h'))
      have hlen : (stk E (m + 1)).length = (stk E m).length + 1 := by grind
      unfold pushMem at p2
      rw [sp₂, x14, show d₂.nreg 42112 = c % 2 by grind, v15] at p2
      refine ⟨by omega, by omega, fun k hk => ?_, fun a ha => ?_,
        fun x' hx' hin' f hf => ?_⟩
      · rw [p2]
        by_cases hk' : k = (stk E m).length
        · subst hk'
          grind
        · rwd [upd_other, wr5_out, mm₂,
            I.stack, e1, List.getD_append]
      · rwd [p2, upd_other, wr5_out, mm₂]
      · rwd [p2, upd_other]
        rw [BuildNF.take_succ_cw hm, List.mem_append, List.mem_singleton] at hin'
        rcases hin' with h' | h'
        · rw [auto wr5_out, mm₂]
          exact I.chords x' hx' h' f hf
        · subst h'
          rw [auto wr5_in, auto F.inp.chordRec_new, BuildNF.cf_mk, mm₂]
          obtain ⟨l1, l2, l3⟩ := F.chl x hxK
          rwd [lowd, lowd, lowd, l1, l2, l3]
  obtain ⟨sp₃, spl₃, stk₃, oth₃, ch₃⟩ := S₃
  have g₃ : agreesOn r d₃ d₂, (r < 43101 ∨ (43101 < r ∧ r < 43116) ∨ (43116 < r ∧ r < 43130) ∨ 43134 < r) := fun r hr => f₃.1 r (by
    simp only [Bstep, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  -- 4. the label after
  have G₂ : agreesOn r d₂ d, (r < 42110 ∨ (42112 < r ∧ r < 43110) ∨ (43111 < r ∧ r < 43113) ∨
      (43114 < r ∧ r < 43115) ∨ 43116 < r) := fun r hr => by
    rwd [g₂]
    exact f₁.1 r (by simp only [decide_eq_false_iff_not]; omega)
  obtain ⟨d₄, k₄, x₄, hk₄, v17, f₄⟩ := auto topS_exec (P := P) d₃ x₃.wb_right (dst := 43117)
    (by rwd [g₃, G₂, I.r0])
  rw [show (if d₃.nreg 43101 = 0 then 0 else d₃.nmem (d₃.nreg 44006 + d₃.nreg 43101 - 1)) =
      topR E (m + 1) by
      rwd [BuildNF.topR_eq, sp₃, g₃, st₂]
      split_ifs with h
      · rfl
      · rw [show ST + (stk E (m + 1)).length - 1 = ST + ((stk E (m + 1)).length - 1) by omega]
        exact auto stk₃] at v17
  have g₄ : keeps d₄ d₃ [43117, 43116] := fun r a1 a2 => auto f₄.1 r
  have mm₄ := f₄.2.2.1
  have G₄ : agreesOn r d₄ d, (r < 42110 ∨ (42112 < r ∧ r < 43101) ∨ (43101 < r ∧ r < 43110) ∨
      (43111 < r ∧ r < 43113) ∨ (43117 < r ∧ r < 43130) ∨ 43134 < r) := fun r hr => by
    rwd [g₄, g₃, G₂]
  -- 5. the gap
  have lowd₄ : sameBelow H d₄.nmem mB := fun a ha => by
    rwd [mm₄, oth₃, lowd a ha]
  obtain ⟨hM₄, hwf₄⟩ := desc_agree F.wf F.desc lowd₄
  have hA := I.r102
  have hAle := BuildNF.gapsB_length_le M P.sheared L E m
  set A := (gapsB M P.sheared L E m).length with hAdef
  have ec : ∀ {j}, j < E.length → E.getD j 0 < 2 * L.length := fun hj =>
    BuildNF.getD_lt_of_perm F.inp.perm hj
  obtain ⟨d₅, k₅, x₅, hk₅, f₅, hgap, hnogap⟩ := auto gapS_exec F.good F.hwords d₄ x₄.wb_right (A := A) F.inp.valid hN _ hm
    (by rwd [G₄, I.r100]) (by rwd [G₄, I.rN])
    (by rwd [G₄, I.r103]) (by rwd [G₄, I.r104])
    (fun j hj => by rwd [lowd₄, F.codes j hj])
    (by rwd [G₄, I.rT])
    (fun c' hc' => by
      obtain ⟨a1, a2, a3, a4⟩ := F.recs c' hc'
      exact ⟨by rwd [lowd₄, a1], by rwd [lowd₄, a2],
        by rwd [lowd₄, a3], by rwd [lowd₄, a4]⟩)
    (by rwd [G₄, I.r1a]) (by rwd [g₄, g₃, g₂, v10]) (by rwd [g₄, g₃, g₂, v11])
    (by rwd [G₄, I.rD]) hwf₄ hM₄ hHW
    (by rwd [G₄, I.r23, lowd₄ _ (by have := F.wf.1; omega)])
    (by rwd [G₄, I.r19]) _
    (by rwd [G₄, I.rAT]) (by rwd [G₄, I.rWT])
    _ _ _ _ _ hTH
    _
    (by rwd [G₄, G₄, I.rlo, I.rhd]; exact F.cnt)
  have w₅ := x₅.wb_right
  have g₅ := f₅.1
  -- 6. the next position
  have a100 : d₅.nreg 43100 = m := by
    rwd [g₅ _ (auto Bgap_false), G₄, I.r100]
  have a103 : d₅.nreg 43103 = SE + m := by
    rwd [g₅ _ (auto Bgap_false), G₄, I.r103]
  have a011 : d₅.nreg 43011 = 1 := by
    rwd [g₅ _ (auto Bgap_false), G₄, I.r1]
  obtain ⟨d₆, k₆, x₆, hk₆, n100, n103, g₆, mm₆⟩ : runsEq P W (block [.addN 43100 43100 43011, .addN 43103 43103 43011]) d₅ 2 d₆,
    d₆.nreg 43100 = m + 1 ∧ d₆.nreg 43103 = SE + (m + 1) ∧
      keeps d₆ d₅ [43100, 43103] ∧ d₆.nmem = d₅.nmem := by
    exec_block
    · omega
    · config_simp; omega
    · refine ⟨rfl, ?_, ?_, fun r r1 r2 => ?_, rfl⟩ <;> config_simp
      · omega
      · omega
      · simp_disch_4
  have G₆ : agreesOn r d₆ d, (r < 10000 ∨ (10503 ≤ r ∧ r ≤ 40000) ∨ (40103 ≤ r ∧ r < 41110) ∨
      (41120 ≤ r ∧ r < 42110) ∨ (42117 < r ∧ r < 43100) ∨ (43104 ≤ r ∧ r < 43106) ∨
      (43106 < r ∧ r < 43110) ∨ (43117 < r ∧ r < 43120) ∨ (43128 ≤ r ∧ r < 43130) ∨
      (43135 ≤ r ∧ r < 43140) ∨ (43142 < r ∧ r < 43150) ∨ 43151 < r) := fun r hr => by
    rw [auto g₆ r, g₅ r (auto Bgap_false), auto G₄ r]
  have hgP := F.inp.gapP_iff hm
  have hsucc := BuildNF.gapsB_succ M P.sheared L E m
  have oth₄ : ∀ a, (a < CT ∨ (CT + 5 * K ≤ a ∧ a < ST) ∨ ST + N ≤ a) → d₄.nmem a = d.nmem a :=
    fun a ha => by rw [mm₄, oth₃ a ha]
  have ch₄ : sameBelow AT d₄.nmem d₃.nmem := by grind
  -- the new memory and arc count
  have M₆ : d₆.nreg 43102 = (gapsB M P.sheared L E (m + 1)).length ∧
      sameBelow AT d₆.nmem d₃.nmem ∧ (∀ a, ST ≤ a → a < WT → d₆.nmem a = d₃.nmem a) ∧
      (∀ j, j < (gapsB M P.sheared L E (m + 1)).length →
        (∀ f, f < 5 → d₆.nmem (AT + 5 * j + f) =
          af (arcRec M P.sheared L E ((gapsB M P.sheared L E (m + 1)).getD j 0)) f) ∧
        d₆.nmem (WT + j) =
          arcW M P.sheared (arcRec M P.sheared L E ((gapsB M P.sheared L E (m + 1)).getD j 0))) := by
    by_cases hg : gapP M P.sheared L E m = true
    · obtain ⟨p1, pz, pz1, pziff, p2⟩ := hgap (hgP.1 hg)
      rw [hsucc, ite_eq_left hg]
      have hlen : (gapsB M P.sheared L E m ++ [m]).length = A + 1 := by simp [hAdef]
      rw [mm₆, p2, hlen]
      refine ⟨by rwd [g₆, p1], fun a ha => ?_, fun a h1 h2 => ?_,
        fun j hj => ?_⟩
      · rwd [upd_other, wr5_out, mm₄]
      · rwd [upd_other, wr5_out, mm₄]
      · by_cases hjA : j < A
        · rwd [List.getD_append]
          obtain ⟨o1, o2⟩ := I.arcs j hjA
          refine ⟨fun f hf => ?_, ?_⟩
          · rwd [upd_other, wr5_out,
              oth₄, o1 f hf]
          · rwd [upd_other, wr5_out,
              oth₄, o2]
        · have hjA' : j = A := by omega
          subst hjA'
          rwd [List.getD_append_right, hAdef, Nat.sub_self]
          simp only [List.getD_cons_zero]
          refine ⟨fun f hf => ?_, ?_⟩
          · rwd [upd_other, auto wr5_in, BuildNF.arcRec_eq,
              BuildNF.af_mk, v17]
          · rw [upd_same, show d₄.nreg 44020 = lo by rwd [G₄, I.rlo], show d₄.nreg 44021 = hd by rwd [G₄, I.rhd], F.inp.arcW_eq hm (by exact List.mem_filter.2 ⟨List.mem_range.2 hm, hg⟩) F.cnt F.cntW pziff pz1,
              auto wtF_eq_wtG _ fun h => ((F.cnt _ (edge_lt F.inp.valid
                (ec (auto Nat.mod_lt)))).1 (by grind)).1,
              Nat.add_sub_cancel_left]
    · obtain ⟨p1, p2⟩ := auto hnogap
      rw [hsucc, ite_eq_right hg, List.append_nil, mm₆, p2]
      refine ⟨by rwd [g₆, p1], by omega,
        (by grind), fun j hj => ?_⟩
      obtain ⟨o1, o2⟩ := I.arcs j hj
      exact ⟨fun f hf => by rwd [oth₄, o1 f hf], by rwd [oth₄, o2]⟩
  obtain ⟨q1, q2, q3, q4⟩ := M₆
  refine ⟨d₆, _, x₁ ;; x₂ ;; x₃ ;; x₄ ;; x₅ ;; x₆, by omega, by omega, x₆.wb_right, ?_⟩
  exact
    { m_le := by omega
      r100 := n100
      r103 := n103
      r104 := by rwd [G₆, I.r104]
      r101 := by
        rwd [g₆, g₅ _ (auto Bgap_false),
          g₄, sp₃]
      sp_le := spl₃
      r102 := q1
      rD := by rwd [G₆, I.rD]
      rT := by rwd [G₆, I.rT]
      rN := by rwd [G₆, I.rN]
      r1a := by rwd [G₆, I.r1a]
      rB := by rwd [G₆, I.rB]
      r0 := by rwd [G₆, I.r0]
      r1 := by rwd [G₆, I.r1]
      rCT := by rwd [G₆, I.rCT]
      rAT := by rwd [G₆, I.rAT]
      rST := by rwd [G₆, I.rST]
      rWT := by rwd [G₆, I.rWT]
      rlo := by rwd [G₆, I.rlo]
      rhd := by rwd [G₆, I.rhd]
      r19 := by rwd [G₆, I.r19]
      r23 := by rwd [G₆, I.r23]
      low := fun a ha => by rwd [q2, oth₃, lowd a ha]
      stack := fun k hk => by rwd [q3, stk₃ k hk]
      chords := fun x' hx' hin f hf => by rwd [q2, ch₃ x' hx' hin f hf]
      arcs := q4
      frame := I.frame.trans (exec_frameM (x₁ ;; x₂ ;; x₃ ;; x₄ ;; x₅ ;; x₆) wr_passBody) }

/-- **The main pass**: from `PassInv 0`, the loop reaches `PassInv (2K)`. -/
theorem passLoop_exec
    (I : PassInv F c₀ d 0) (hw : WordsBounded W d) :
    ∃ d' k, Exec P W passLoop d d' k ∧ k ≤ 11702 * E.length + 2 ∧ 12 * E.length ≤ k ∧
      WordsBounded W d' ∧ PassInv F c₀ d' E.length := by
  obtain ⟨d', k, e, ⟨hw', m', I', hm'⟩, htest, hk, hψ⟩ := auto SortR.whileLtN_potential_lb
    (W := W) (a := 43100)
    (fun d => WordsBounded W d ∧ ∃ m, PassInv F c₀ d m ∧ d.nreg 43100 = m)
    (fun d => 11702 * (E.length - d.nreg 43100)) (fun d => 12 * d.nreg 43100) _
    (fun d ⟨hwd, m, Id, hmd⟩ htest => by
      rw [Id.rN, hmd] at htest
      obtain ⟨d', k, x, hk, hk', hw', I'⟩ := auto passBody_step
      refine ⟨d', k, x, ⟨hw', m + 1, I', I'.r100⟩, ?_, ?_⟩
      · rw [I'.r100, hmd]; omega
      · rw [I'.r100, hmd]; omega)
    ⟨hw, 0, I, I.r100⟩
  have hmN := I'.m_le
  rw [I'.rN, hm'] at htest
  have : m' = E.length := by omega
  subst this
  refine ⟨d', k, e, ?_, ?_, hw', I'⟩
  · omega
  · rw [I.r100, hm'] at hψ
    omega
