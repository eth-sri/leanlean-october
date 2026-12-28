module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvWinR3

/-!
# The sweep (WP-D), stage 3: the window of the event loop (mathematics of the post)

`win_math`: from the arc after the key (`BodyPost`) and the gathered arcs of its region, the
window facts of `WinOut`: the window end beyond the key (gap start or the image of a cut of `N₁`)
and the coverage of the valid offsets up to it by the gathered arcs.
-/

namespace Chazelle.Core.SweepEv

open Machine Programs SweepIo WalkEmbed Sweep ShotList
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {e h o' : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

theorem regArcs_single (N : NF) (r : ℕ) : regArcs N [r] = (N.region r).arcs := by
  simp [regArcs]

set_option maxHeartbeats 8000000 in
/-- **The mathematics of the window.** -/
theorem win_math (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hpw : P.PosW J e h)
    (hL : (Lst J) ≤ P.offK J e h) (ho' : o' < N₁.arcs.length) {c' : Config}
    (hne : (N₁.F J.left.model P.sheared).Nonempty →
      (sideInArc (OracleQ.sk J.left.model P.sheared N₁ o')
          (OracleQ.ek J.left.model P.sheared N₁ o') (J.left.model.key P.sheared ⟨ke₁ J e, h⟩) ∨
        OracleQ.sk J.left.model P.sheared N₁ o' = J.left.model.key P.sheared ⟨ke₁ J e, h⟩) ∧
      DecOut J (U₁ P J (N₁.arc (OracleQ.sj N₁ o')).e < U₁ P J ⟨ke₁ J e, h⟩) (kd J e)
        (N₁.arc (OracleQ.sj N₁ o')).e.edge (N₁.arc (OracleQ.sj N₁ o')).e.hgt c')
    (hemp : N₁.F J.left.model P.sheared = ∅ → c'.nreg wX = 1)
    (hg : Gath J.left.model P.sheared N₁ c'.nmem (c'.nreg wGB)
      (regArcs N₁ [(N₁.arc (OracleQ.sj N₁ o')).reg])) :
    c'.nreg wX ≤ 1 ∧
    (c'.nreg wX = 0 → P.PosW J (c'.nreg wE) (c'.nreg wH) ∧
      P.offK J e h < P.offK J (c'.nreg wE) (c'.nreg wH) ∧
      (P.offK J (c'.nreg wE) (c'.nreg wH) = (Lst J) + lL1 J ∨
        ∃ d t, MValid J d t ∧ 0 ≤ t ∧ t ≤ 1 ∧
          P.offK J (c'.nreg wE) (c'.nreg wH) = (Lst J) + ψ J d + t ∧
          J.left.model.IsCut (N₁.F J.left.model P.sheared)
            (((b₁ J + d) % J.left.model.W.n : ℕ) + t))) ∧
    (∀ d t, MValid J d t → 0 ≤ t → t < 1 →
      P.offK J e h < (Lst J) + ψ J d + t →
      (c'.nreg wX = 0 → (Lst J) + ψ J d + t ≤ P.offK J (c'.nreg wE) (c'.nreg wH)) →
      J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) t ∈
        ShotList.loSet J.left.model P.sheared c'.nmem (c'.nreg wGB)
          (regArcs N₁ [(N₁.arc (OracleQ.sj N₁ o')).reg]).length []) := by
  set M := J.left.model with hMd
  have hP := E.hP
  have hNF := E.hNF₁
  set x₀ := M.key P.sheared ⟨ke₁ J e, h⟩ with hx₀
  obtain ⟨hoff, hkdE, hgap0, hψ0, hm0, hv0, hpar, hpt⟩ := auto key_map
  set t₀ := J.whole.model.param P.sheared ⟨e, h⟩ with ht₀
  have ht00 : 0 ≤ t₀ := hpw.2.1.1
  have ht01 : t₀ < 1 := hpw.2.1.2.1
  have hu0 : off M.W.n (b₁ J) x₀ = (kd J e) + t₀ := auto key₁_off
  have hoL : P.offK J e h = (Lst J) + ψ J (kd J e) + t₀ := by grind
  have hn₁ : 0 < M.W.n := by rw [hMd, win_n₁_eq]; omega
  have hxr := key₁_range (Nat.mod_lt _ hn₁) (show M.ProperPos P.sheared P.n ⟨ke₁ J e, h⟩ by
      refine ⟨?_, ?_, hpw.2.1.2.2⟩ <;> rw [hpar] <;> [exact ht00; exact ht01])
  set a := OracleQ.sj N₁ o' with ha
  have hal : a < N₁.arcs.length := NFLoc.seq_lt hNF ho'
  set l := regArcs N₁ [(N₁.arc a).reg] with hl
  obtain ⟨hreg, hmem⟩ := arc_mem_region hNF hal
  have hll : ∀ j ∈ l, j < N₁.arcs.length := by
    intro j hj
    rw [hl, regArcs_single] at hj
    obtain ⟨-, -, -, reg, -, -, hA, -⟩ := hNF
    exact ((hA.2.2.2 _ hreg j).1 hj).1
  have hol : a ∈ l := by grind [regArcs]
  -- the valid offsets beyond the key are beyond it in the walk of `C₁`
  have hbeyond : ∀ d t, MValid J d t → 0 ≤ t → t < 1 →
      P.offK J e h < (Lst J) + ψ J d + t → off M.W.n (b₁ J) x₀ < d + t := by
    intro d t hv ht0 ht1 hlt
    rw [hu0]
    exact lex_lt hgap0 hv.2.1 hv.2.2.1 ht0 ht1 ht00 ht01 (by linarith)
  have hpp : ∀ j, j < N₁.arcs.length → M.ProperPos P.sheared P.sheared.n (N₁.arc j).s ∧
      M.ProperPos P.sheared P.sheared.n (N₁.arc j).e := fun j hj => by
    obtain ⟨-, -, -, reg, -, -, -, -, -, -, h⟩ := hNF; grind
  by_cases hF : N₁.F M P.sheared = ∅
  · -- the empty family: the arc covers the whole walk
    have hX := hemp hF
    refine ⟨by omega, by omega, fun d t hv ht0 ht1 _ _ => ?_⟩
    obtain ⟨reg, -, -, harc⟩ := OracleQ.isArc_sj hNF ho'
    have hab0 : OracleQ.sk M P.sheared N₁ o' = 0 ∧ OracleQ.ek M P.sheared N₁ o' = 0 := by
      rcases_1
    refine mem_loSet hg hll hpp hol (Nat.mod_lt _ hn₁) ht0 ht1.le ?_
    grind [sideInArc, OracleQ.sk, OracleQ.ek, CIn]
  have hFne := Set.nonempty_iff_ne_empty.2 hF
  obtain ⟨hin, hdec⟩ := hne hFne
  have hab := (OracleQ.arc_facts hNF hFne ho').2.2.1
  obtain ⟨-, ⟨hpe, hee, -⟩⟩ := arc_end_facts E.hP hNF hal
  set eE := (N₁.arc a).e.edge with heEd
  set tE := M.param P.sheared (N₁.arc a).e with htEd
  have htE0 : 0 ≤ tE := hpe.1
  have htE1 : tE < 1 := hpe.2.1
  set dE := dOf M.W.n (b₁ J) eE with hdEd
  have hUE : off M.W.n (b₁ J) (OracleQ.ek M P.sheared N₁ o') = dE + tE :=
    off_key' b₁_lt hee htE0 htE1
  have hUx : U₁ P J ⟨ke₁ J e, h⟩ = (kd J e) + t₀ := hu0
  have cov : ∀ d t, d < E₁ J → 0 ≤ t → t < 1 → (kd J e) + t₀ < d + t →
      (d + t ≤ dE + tE ∨ dE + tE < kd J e + t₀) →
      M.W.sidePt ((b₁ J + d) % M.W.n) t ∈ ShotList.loSet M P.sheared c'.nmem (c'.nreg wGB) l.length [] :=
    fun d t hd ht0 ht1 hlt hup => auto cover_arc hP hNF hg hll ho' hol hxr.1 hxr.2
  rw [show U₁ P J (N₁.arc a).e = dE + tE from hUE, hUx] at hdec
  rcases hdec with ⟨hX, hc⟩ | ⟨hX, hnp, hδ, hd0, hl1d, hdE, hwE, hwH⟩ |
      ⟨hX, hnp, hncl, hdE, hwE, hwH⟩
  · -- part end
    rw [← hMd] at hc
    refine ⟨by omega, by omega, fun d t hv ht0 ht1 hlt _ => ?_⟩
    refine cov d t hv.1 ht0 ht1 (by grind) ?_
    rcases hc with hp | hE
    · grind
    · left
      have : ((d + 1 : ℕ) : ℝ) ≤ dE := by exact_mod_cast (by have := hv.1; omega)
      grind
  · -- the gap start
    rw [← hMd] at hl1d hdE
    obtain ⟨hPW, hoffG⟩ := wend_gap (P := P) hP hδ
    have hψk : ψ J (kd J e) = kd J e := by unfold ψ; grind
    have hkl : (kd J e) + t₀ < lL1 J := by
      have : ((kd J e + 1 : ℕ) : ℝ) ≤ lL1 J := by exact_mod_cast hd0
      grind
    have hlE : (lL1 J) ≤ dE + tE := by
      have : (lL1 J : ℝ) ≤ dE := by exact_mod_cast hl1d
      linarith
    refine ⟨by omega, fun _ => ?_, fun d t hv ht0 ht1 hlt hle => ?_⟩
    · grind
    · have hle' := hle hX
      rw [hwE, hwH, hoffG] at hle'
      have hb := auto hbeyond d t
      rw [hu0] at hb
      rcases lex_le_gap hδ hv.2.1 hv.2.2.1 ht0 ht1 (by linarith) with h1 | ⟨h1, h2⟩
      · exact auto cov d t hv.1
      · subst h1; subst h2
        rw [gap_pt hP hδ]
        exact auto cov (lL1 J) 0 (lt_of_le_of_lt hl1d hdE)
  · -- an arc end
    rw [← hMd] at hncl hdE hwE
    have hne' : ¬ (dE + tE = kd J e + t₀) := by
      intro heq
      have hk : M.key P.sheared (N₁.arc a).e = x₀ := by
        have := key₁_range hee hpe
        refine win_off_inj (g := (b₁ J : ℝ)) this.1 this.2 hxr.1 hxr.2 ?_
        rw [hu0]; exact hUE.trans heq
      rcases hin with h1 | h1
      · exact not_sia_end _ _ (show sideInArc _ (OracleQ.ek M P.sheared N₁ o') (OracleQ.ek M P.sheared N₁ o') by
          rw [show OracleQ.ek M P.sheared N₁ o' = x₀ from hk] at h1 ⊢; exact h1)
      · exact hab (h1.trans hk.symm)
    have hlt0 : (kd J e : ℝ) + t₀ < dE + tE := by grind
    have hkdE : kd J e ≤ dE := by
      have : (kd J e : ℝ) < dE + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hgE : GapOut J dE := by
      grind [GapOut]
    have hψE : (if dE < lL1 J + J.lδ then dE else dE - J.lδ) = ψ J dE := by
      unfold ψ
      rcases win_lδ_cases (J := J) with h7 | h7
      · split_ifs <;> omega
      · split_ifs <;> omega
    have hwE' : c'.nreg wE = mEdge J dE := by
      grind [mEdge]
    have hy := (auto Restore.arc_abs_lt E.hP).2
    obtain ⟨hPW, hoffE⟩ := wend_map (P := P) hP hdE hgE (add_dOf b₁_lt hee) hpe hy
    refine ⟨by omega, fun _ => ?_, fun d t hv ht0 ht1 hlt hle => ?_⟩
    · rw [hwE', hwH]
      refine ⟨hPW, ?_, Or.inr ?_⟩
      · rw [hoffE, hoL]
        rcases eq_or_lt_of_le hkdE with h1 | h1
        · rw [h1] at hlt0 ⊢; linarith
        · have := ψ_step h1 hgap0
          have : (ψ J (kd J e) : ℝ) + 1 ≤ ψ J dE := by exact_mod_cast this
          linarith
      · rw [hoffE]
        refine wend_cut hdE (add_dOf b₁_lt hee) htE0 htE1.le ((OracleQ.arc_facts hNF hFne ho').2.1) hgE (fun h0' => have h0 : tE = 0 := h0'; ⟨?_, ?_, ?_⟩) ((fun d hd => lt_of_lt_of_le hd (E₁_le hP)) _ hdE)
        · have : (kd J e : ℝ) + t₀ < dE := by grind
          have : (0 : ℝ) < dE := by grind
          exact_mod_cast this
        · intro he0
          rw [show M.pos P.sheared (N₁.arc a).e = M.W.vtx eE by
              rw [win_pos_eq_sidePt, ← htEd, h0]; exact Chazelle.Chain.sidePt_zero _ _, he0, auto Restore.chain_box_vtx_abs J.left] at hy
          grind
        grind
    · have hle' := hle hX
      rw [hwE', hwH, hoffE] at hle'
      have hb := auto hbeyond d t
      rw [hu0] at hb
      exact cov d t hv.1 ht0 ht1 hb (Or.inl (lex_le hgE ht0 ht1 htE0 htE1 (by linarith)))
