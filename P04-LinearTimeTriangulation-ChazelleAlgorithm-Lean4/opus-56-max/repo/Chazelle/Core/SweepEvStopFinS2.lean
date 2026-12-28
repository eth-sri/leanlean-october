module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopFinS1
public import Chazelle.Core.SweepEvStopFace4
public import Chazelle.Core.SweepEvNoParCut

/-!
# The sweep (WP-D), stage 2: the faced regions at the counterpart of a stretch attachment

`slProg fr`: normalise the position `(slfSE, slfSH)` of the walk of `C` (`normS`), compute its
offset `d` from `gW` and the counterpart positions `cpA d` (and `cpB d` at a vertex) in the walk of
`C₂` (`slAr`), and run the faced-region procedure `fr` (`FaceRTask`) there; without a parent the
counterpart inside a walk edge is not a cut (`noParCut`).

**`strLabTask : StrLabTask`**.
-/

namespace Chazelle.Core.SweepEv

open Set Machine SweepIo WalkEmbed SweepRam Sweep

@[expose] public section

/-- **The stretch labels.** -/
def slProg (fr : Stmt) : Stmt := normS (sw 2) slfSE slfSH sflN ;; slAr ;; fr

set_option maxHeartbeats 4000000 in
theorem strLabTask : StrLabTask := by
  obtain ⟨fr, κF, HF⟩ := faceRTask
  refine ⟨slProg fr, fun D => 11041 + κF D, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hE hpp hy hex h0 hL hroom
  set T := c₀.nreg TLR with hT
  set D := c₀.nreg (sw 6) with hD
  have hP := E.hP
  have hfx := E.fx hI
  have hK := E.hK.fix hI
  have hn := cm_n J.whole
  have hn₂ := cm_n J.right
  have hmm : J.whole.m = J.left.m + J.right.m := rfl
  have hτw := tpos_lt J.whole J.m₁
  have hτ := tpos_lt J.right 0
  set x0 : WPos := ⟨c.nreg slfSE, c.nreg slfSH⟩ with hx0
  set t := J.whole.model.param P.sheared x0 with ht
  -- 1. the normalisation
  beta_reduce at hroom
  refine IRS.seq (K₂ := 26 + κF D * (T + 1)) (auto normS_irs hI hK
    hfx.ctxW) ?_ |>.mono
    (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨n1, n2, n3, n4, n5⟩
  set H := nhgt J.whole.model P.sheared x0 with hH
  obtain ⟨hppH, hparH, -, hH0⟩ := nhgt_facts hpp
  rw [← ht] at hparH
  rw [hparH] at hH0
  have hfx₁ := E.fx hI₁
  -- the offset
  have hgn : gW J < J.whole.model.W.n := by unfold gW; omega
  set d := dOf J.whole.model.W.n (gW J) (c.nreg slfSE) with hd
  rw [show J.oW (c.nreg slfSE + t) = d + t from off_key' hgn hE hpp.1 hpp.2.1] at h0 hL
  have hdL : d < Lst J := by
    have : (d : ℝ) < Lst J := by linarith [hpp.1]
    exact_mod_cast this
  have hEd : c.nreg slfSE = (gW J + d) % J.whole.model.W.n := (add_dOf hgn hE).symm
  have hC0 := corr_right0 J hP (empty_subset _) finite_empty
  have hq := hC0.dq_lt hdL
  have hq1 := hC0.dq_lt (show d - 1 < Lst J by omega)
  -- 2. the counterpart positions
  have g0 := auto hfx₁.r40 1
  have g2 := auto hfx₁.r40 2
  have g4 := auto hfx₁.r40 4
  simp only [cstR, List.getD_cons_zero, List.getD_cons_succ] at g0 g2 g4
  have e44 : c₁.nreg (sw 44) = J.rδ := g4
  have hδ7 : J.rδ ≤ 7 := by unfold Merge.Junction.rδ; split_ifs <;> omega
  have hK₁ := E.hK.fix hI₁
  refine IRS.seq (auto slAr_irs (n₂ := J.right.model.W.n) hI₁
    _ (by rw [hfx₁.nw, hn]) hfx₁.gw hgn g0 (by rw [hfx₁.n2, hn₂])
    _ hK₁.1 hK₁.2.1 _
    _ (by have := E.hWn; omega)) ?_
  rintro c₂ hI₂ - - ⟨v1, v2, v3, v4, kp⟩
  simp only [g2, e44, n1, n2] at v1 v2 v3 v4
  have hcpA : c₂.nreg fpE = cpA J d := v1
  have hpar : J.right.model.param P.sheared ⟨cpA J d, H⟩ = t := by
    rw [← str_param hP hdL, ← hEd, hparH]
  have hppA : J.right.model.ProperPos P.sheared P.n ⟨cpA J d, H⟩ :=
    ⟨by rw [hpar, ← hparH]; exact hppH.1, by rw [hpar, ← hparH]; exact hppH.2.1, hppH.2.2⟩
  have hcpAn : cpA J d < J.right.model.W.n := auto Nat.mod_lt
  obtain ⟨e, he, hno, heA⟩ := hex
  have hnc : 0 < t → ¬ J.right.model.IsCut (N₂.F J.right.model P.sheared)
      (J.right.model.key P.sheared ⟨cpA J d, H⟩) := by
    intro htp
    rw [fr_key, hpar]
    refine noParCut J P.sheared _ e hP E.hNF₂.1 he hno d t hdL htp hpp.2.1 ?_
    grind
  have hcases : t = 0 ∨ 0 < t := hpp.1.eq_or_lt.imp (fun h => h.symm) id
  have hq_pos : (c₂.nreg fqE < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n ⟨c₂.nreg fqE, c₂.nreg fqH⟩ ∧
      (J.right.model.param P.sheared ⟨c₂.nreg fqE, c₂.nreg fqH⟩ = 0 ∨
        ¬ J.right.model.IsCut (N₂.F J.right.model P.sheared)
          (J.right.model.key P.sheared ⟨c₂.nreg fqE, c₂.nreg fqH⟩))) := by
    rw [v3, v4]
    by_cases hH' : H = 0
    · rw [ite_eq_left hH', ite_eq_left hH']
      exact ⟨Nat.mod_lt _ (by omega), ⟨le_refl 0, by norm_num, Nat.zero_le _⟩, Or.inl rfl⟩
    grind
  have kA : c₂.nreg ALLOC = c₁.nreg ALLOC := kp.1 _ (by unfold SlArW ALLOC sw; omega)
  refine (HF sh Bs F X Ok P W c₀ c₂ J N₁ N₂ E hI₂ (by omega)
    (by grind) (by grind) hq_pos.1 hq_pos.2.1 hq_pos.2.2 (by grind)).mono le_rfl ?_
  rintro c' ⟨f1, f2, f3, f4, f5, f6, f7⟩
  refine ⟨f1, f2, ⟨d, hdL, fun h0' hd0 => by rw [h0', hd0] at h0; grind, hEd, ?_, fun htp => ?_, fun ht0 => ?_⟩, fun a ha => ?_, ?_,
    fun r hr hS hrA => ?_⟩
  · grind
  · grind
  · have hH' : H = 0 := hH0.2 ht0
    rw [show c₂.nreg fqE = if H = 0 then cpB J d else cpA J d from v3, v4, ite_eq_left hH', ite_eq_left hH'] at f4; exact f4
  · rwd [f5, kp.2, n5 a ha]
  · omega
  · have hS' : ¬ (FRR r ∨ (sw 4096 ≤ r ∧ r < sw 4100) ∨ (sw 4110 ≤ r ∧ r < sw 4200)) := hS
    rw [f7 r hr (by grind) hrA]
    by_cases hsw : 240000 ≤ r ∧ r < 250000
    · rw [kp.1 r (by unfold SlArW sw at *; omega),
        (fun r h1 h2 h3 h4 h5 h6 => n3 r (not_oracle_sw h1 h2) h3 h4 h5 h6) r hsw.1 hsw.2 (by unfold slfSH sw at *; omega) (by unfold sflN sw at *; omega)
          (by unfold sflN sw at *; omega) hrA]
    · rw [kp.1 r (by unfold SlArW sw at *; omega),
        n3 r hr (by unfold slfSH sw at *; omega) (by unfold sflN sw at *; omega)
          (by unfold sflN sw at *; omega) hrA]
