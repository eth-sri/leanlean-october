module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks
public import Chazelle.Core.OracleZipMath

/-!
# The sweep (WP-D), stage 3: the window of the event loop (mathematics)

* cyclic arcs in offsets (`sia_iff_off`, `cIn_of_off`, `cIn_of_U`);
* the key of the walk of `C` read in the walk of `C₁` (`kr`, `kd`, `ke₁`, `key_map`, `key₁_off`);
* monotonicity of the part offsets (`lex_lt`, `lex_le`, `lex_le_gap`);
* the arc after the key (`arc_of_loc`, `arc_of_loc'`), the window ends (`wend_map`, `wend_cut`,
  `wend_gap`, `gap_pt`) and the coverage by the gathered arcs (`mem_loSet`, `cover_arc`).
-/

namespace Chazelle.Core.SweepEv

open SweepIo WalkEmbed Sweep ShotList
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {n g x y a b t₀ t tE : ℝ} {d e h d' d₀ dE o eE hE j n' A p : ℕ} {M : Model} {m : ℕ → ℕ}
  {l : List ℕ}

theorem off_eq_sub (hx0 : 0 ≤ x) (hyn : y < n) (h : off n g x ≤ off n g y) :
    off n x y = off n g y - off n g x := by
  grind [off]

/-- **The closed arc after a point of it.** -/
theorem cIn_of_off (han : a < n) (hb0 : 0 ≤ b) (hbn : b < n)
    (hx0 : 0 ≤ x) (hxn : x < n) (hy0 : 0 ≤ y) (hyn : y < n) (hab : a ≠ b)
    (hx : sideInArc a b x ∨ a = x) (hle : off n x y ≤ off n x b) :
    CIn a b y := by
  grind [sideInArc, CIn, off]

section Gap

variable {J : Merge.Junction}

theorem win_n_eq : J.whole.model.W.n = 2 * J.whole.m + 7 := cm_n J.whole

theorem win_n₁_eq : J.left.model.W.n = 2 * J.left.m + 7 := cm_n J.left

theorem win_lδ_cases : J.lδ = 0 ∨ J.lδ = 7 := by grind [Merge.Junction.lδ]

theorem win_Lst_lt : Lst J < J.whole.model.W.n := by
  rw [Lst_rlen, win_n_eq]
  have_hm
  have := J.one_le_m₁
  grind [rlen]

theorem win_gW_lt : gW J < J.whole.model.W.n := by
  have := tpos_lt J.whole J.m₁
  rw [win_n_eq]; unfold gW; omega

theorem win_E₁_eq : E₁ J = J.whole.model.W.n - Lst J + J.lδ := rfl

/-- **The facts of the left gap** (case G). -/
theorem gap_facts (hP : J.P.Simple) (hδ : 0 < J.lδ) :
    VNotTop J ∧ J.lδ = 7 ∧ lL1 J = 2 * J.m₁ - J.left.tpos J.m₁ ∧ b₁ J = 6 + J.left.tpos J.m₁ ∧
      0 < J.left.tpos J.m₁ ∧ J.left.tpos J.m₁ < 2 * J.m₁ ∧
      Lst J + lL1 J < J.whole.model.W.n ∧
      (gW J + (Lst J + lL1 J)) % J.whole.model.W.n =
        6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J ∧
      6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J < J.whole.model.W.n := by
  have hv : VNotTop J := by
    by_contra h; have := (nvt_left J hP h).2.1; omega
  obtain ⟨h7, hl1, hl2, hτp, hτl⟩ := left_G hδ
  have hlen : Lst J + llen J = J.whole.model.W.n := by
    rw [Lst_rlen]; exact rlen_add_llen J hv
  have hL := lL1_add_lL2 J
  have hn := win_n_eq (J := J)
  have hlt : 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J < J.whole.model.W.n := by
    grind [llen]
  refine ⟨hv, h7, hl1, by
      unfold b₁; rw [ite_eq_right fun h => (caseB_facts J h).1 hv], hτp, hτl, by omega, ?_, hlt⟩
  rw [← add_assoc, ← Nat.mod_add_mod, ← show lOff J = Lst J by rw [lOff_of_vnt J hv, Lst_rlen], gL_eq, Nat.mod_eq_of_lt hlt]

/-- `Lst + ψ d < n` on the `C₁` part. -/
theorem Lst_ψ_lt (hP : J.P.Simple) (hd : d < E₁ J) :
    Lst J + ψ J d < J.whole.model.W.n := by
  have hL := win_Lst_lt (J := J)
  rw [win_E₁_eq] at hd
  unfold ψ
  split_ifs with h1 h2
  · have := (gap_facts hP h1.1).2.2.2.2.2.2.1; omega
  · omega
  · rcases win_lδ_cases (J := J) with h | h
    · omega
    · have := (auto gap_facts).2.2.2.2.2.2.1
      omega

end Gap

/-! ## The key read in the walk of `C₁` -/

section Key

variable {J : Merge.Junction}

theorem dOf_add_mod {n g : ℕ} (hg : g < n) (hd : d < n) : dOf n g ((g + d) % n) = d :=
  add_mod_inj (auto dOf_lt _ g) hd (add_dOf hg (auto Nat.mod_lt))

/-- The part offset `D - Lst` of the key edge `e` (as the RAM computes it). -/
noncomputable def kr (J : Merge.Junction) (e : ℕ) : ℕ :=
  dOf J.whole.model.W.n ((gW J + Lst J) % J.whole.model.W.n) e

/-- The `b₁`-offset of a part offset (beyond the gap if at or after its start). -/
noncomputable def d0Of (J : Merge.Junction) (r : ℕ) : ℕ := if lL1 J ≤ r then r + J.lδ else r

/-- The `b₁`-offset of the key edge. -/
noncomputable def kd (J : Merge.Junction) (e : ℕ) : ℕ := d0Of J (kr J e)

/-- The edge of the walk of `C₁` of the key edge. -/
noncomputable def ke₁ (J : Merge.Junction) (e : ℕ) : ℕ := (b₁ J + kd J e) % J.left.model.W.n

theorem win_offK_eq {P : Polygon} (he : e < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨e, h⟩) :
    P.offK J e h = (dOf J.whole.model.W.n (gW J) e) +
      J.whole.model.param P.sheared ⟨e, h⟩ := by
  exact off_key' win_gW_lt he hpp.1 hpp.2.1

/-- **The key in the walk of `C₁`.** -/
theorem key_map {P : Polygon} (hP : J.P.Simple) (hpw : P.PosW J e h)
    (hL : (Lst J) ≤ P.offK J e h) :
    P.offK J e h = (Lst J) + (kr J e) + J.whole.model.param P.sheared ⟨e, h⟩ ∧
      kd J e < E₁ J ∧ (0 < J.lδ → kd J e < lL1 J ∨ lL1 J + J.lδ ≤ kd J e) ∧
      ψ J (kd J e) = kr J e ∧ mEdge J (kd J e) = e ∧ MValid J (kd J e) (1 / 2) ∧
      J.left.model.param P.sheared ⟨ke₁ J e, h⟩ = J.whole.model.param P.sheared ⟨e, h⟩ ∧
      (∀ s, J.whole.model.W.sidePt e s = J.left.model.W.sidePt (ke₁ J e) s) := by
  obtain ⟨he, hpp, -⟩ := hpw
  have hg := win_gW_lt (J := J)
  have hLn := win_Lst_lt (J := J)
  set n := J.whole.model.W.n with hn
  set D := dOf n (gW J) e with hD
  have hDn : D < n := auto dOf_lt
  have hoff := win_offK_eq he hpp
  rw [← hD] at hoff
  have hLD : Lst J ≤ D := by
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast (show (Lst J : ℝ) < D + 1 by linarith [hpp.2.1]))
  have hr : kr J e = D - Lst J := by
    refine add_mod_inj (g := (gW J + Lst J) % n) (auto dOf_lt) (by omega) ?_
    unfold kr
    rw [← hn, add_dOf (auto Nat.mod_lt) he, Nat.mod_add_mod,
      show gW J + Lst J + (D - Lst J) = gW J + D by omega, hD, add_dOf hg he]
  have hE : kd J e < E₁ J := by
    rw [win_E₁_eq]; unfold kd d0Of; grind
  have hgap : 0 < J.lδ → kd J e < lL1 J ∨ lL1 J + J.lδ ≤ kd J e := by
    intro _; unfold kd d0Of; grind
  have hψ : ψ J (kd J e) = kr J e := by
    unfold kd d0Of ψ; grind
  have hm : mEdge J (kd J e) = e := by
    unfold mEdge; rw [hψ, hr, ← hn, show Lst J + (D - Lst J) = D by omega, hD, add_dOf hg he]
  have hv : MValid J (kd J e) (1 / 2) := by
    grind [MValid]
  refine ⟨?_, hE, hgap, hψ, hm, hv, ?_, fun s => ?_⟩
  · rw [hoff, hr]; push_cast [hLD]; ring
  · have := auto param_corr hP hv _ P.sheared h
    rw [hm] at this; exact this.symm
  · have := auto edge_corr hP hv _ s
    rw [hm] at this; exact this

/-- The key of the key position in the walk of `C₁` has `b₁`-offset `kd + t₀`. -/
theorem key₁_off {P : Polygon} (hP : J.P.Simple) (hpw : P.PosW J e h)
    (hL : (Lst J) ≤ P.offK J e h) :
    off J.left.model.W.n (b₁ J) (J.left.model.key P.sheared ⟨ke₁ J e, h⟩) =
      (kd J e) + J.whole.model.param P.sheared ⟨e, h⟩ := by
  obtain ⟨-, hE, -, -, -, -, hpar, -⟩ := auto key_map
  unfold Model.key
  simp only
  rw [hpar]
  exact off_key b₁_lt (lt_of_lt_of_le hE (E₁_le hP)) hpw.2.1.1 hpw.2.1.2.1

end Key

/-! ## Monotonicity of the part offsets -/

section Mono

variable {J : Merge.Junction}

/-- Gap property of a `b₁`-offset: not inside the gap and not at its start. -/
def GapOut (J : Merge.Junction) (d : ℕ) : Prop := 0 < J.lδ → d < lL1 J ∨ lL1 J + J.lδ ≤ d

theorem ψ_mono (h : d ≤ d') : ψ J d ≤ ψ J d' := by
  grind [ψ]

theorem ψ_step (h : d < d') (hd : GapOut J d) : ψ J d + 1 ≤ ψ J d' := by
  unfold GapOut at hd; grind [ψ]

/-- **Beyond the key**: a valid offset whose image is beyond the image of the key lies beyond it
in the walk of `C₁`. -/
theorem lex_lt (hd₀ : GapOut J d₀)
    (hv2 : ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ)) (hv3 : ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0))
    (ht0 : 0 ≤ t) (ht1 : t < 1) (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ < 1)
    (h : (ψ J d₀) + t₀ < ψ J d + t) : d₀ + t₀ < d + t := by
  by_contra hc
  rcases eq_or_lt_of_le (by
      have : (d : ℝ) < d₀ + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)) with e | hlt
  · grind
  · by_cases hs : 0 < J.lδ ∧ d = lL1 J
    · have : (ψ J d : ℝ) ≤ ψ J d₀ := by exact_mod_cast (ψ_mono hlt.le)
      grind
    · have hg : GapOut J d := fun hδ => by
        omega
      have := ψ_step hlt hg
      have : (ψ J d : ℝ) + 1 ≤ ψ J d₀ := by exact_mod_cast this
      linarith

/-- **Up to the window end**: an offset whose image is at most the image of `dE + tE` lies at
most there in the walk of `C₁`. -/
theorem lex_le (hdE : GapOut J dE) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (htE0 : 0 ≤ tE) (htE1 : tE < 1) (h : (ψ J d) + t ≤ ψ J dE + tE) :
    d + t ≤ dE + tE := by
  by_contra hc
  rcases eq_or_lt_of_le (by
      have : (dE : ℝ) < d + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)) with e | hlt
  · grind
  · have := ψ_step hlt hdE
    have : (ψ J dE : ℝ) + 1 ≤ ψ J d := by exact_mod_cast this
    linarith

/-- **Up to the gap start.** -/
theorem lex_le_gap (hδ : 0 < J.lδ)
    (hv2 : ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ)) (hv3 : ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0))
    (ht0 : 0 ≤ t) (ht1 : t < 1) (h : (ψ J d) + t ≤ lL1 J) :
    d + t ≤ lL1 J ∨ (d = lL1 J + J.lδ ∧ t = 0) := by
  by_cases h1 : d < lL1 J
  · left
    have : ((d + 1 : ℕ) : ℝ) ≤ lL1 J := by exact_mod_cast h1
    grind
  · by_cases h2 : d = lL1 J
    · grind
    · right
      rw [show ψ J d = d - J.lδ by
          grind [ψ]] at h
      have h5 : (lL1 J) ≤ ((d - J.lδ : ℕ) : ℝ) := by exact_mod_cast (by omega)
      refine ⟨?_, by linarith⟩
      have : ((d - J.lδ : ℕ) : ℝ) ≤ lL1 J := by linarith
      have : d - J.lδ ≤ lL1 J := by exact_mod_cast this
      omega

end Mono

/-- **The closed arc beyond a point of it**, in offsets from a base `g`: a point `y` beyond `x`
and not beyond the end `b` (or anywhere beyond `x` if the arc wraps past `g`). -/
theorem cIn_of_U (hg0 : 0 ≤ g) (hgn : g < n) (han : a < n) (hb0 : 0 ≤ b)
    (hbn : b < n) (hx0 : 0 ≤ x) (hxn : x < n) (hy0 : 0 ≤ y) (hyn : y < n) (hab : a ≠ b)
    (hx : sideInArc a b x ∨ a = x) (hxy : off n g x < off n g y)
    (hyb : off n g y ≤ off n g b ∨ off n g b < off n g x) : CIn a b y := by
  have e1 := off_eq_sub hx0 hyn hxy.le
  refine cIn_of_off han hb0 hbn hx0 hxn hy0 hyn hab hx ?_
  grind [off]

/-! ## The arc after the key -/

section Arc

variable {C : Chain} {Q : Polygon} {N : NF}

theorem not_sia_end (a b : ℝ) : ¬ sideInArc a b b := by
  grind [sideInArc]

/-- **The arc of a located key, if the key is not its end.** -/
theorem arc_of_loc
    (hne : (N.F C.model Q).Nonempty)
    (hl1 : ¬ C.model.IsCut (N.F C.model Q) x →
      N.F C.model Q = ∅ ∨
        sideInArc (OracleQ.sk C.model Q N o) (OracleQ.ek C.model Q N o) x)
    (hl2 : C.model.IsCut (N.F C.model Q) x →
      OracleQ.sk C.model Q N o = x ∨ OracleQ.ek C.model Q N o = x)
    (he : OracleQ.ek C.model Q N o ≠ x) :
    sideInArc (OracleQ.sk C.model Q N o) (OracleQ.ek C.model Q N o) x ∨
      OracleQ.sk C.model Q N o = x := by
  by_cases hc : C.model.IsCut (N.F C.model Q) x
  · grind
  · rcases hl1 hc with h | h
    · exact absurd h hne.ne_empty
    grind

/-- **The successor arc starts at the key** if the located arc ends there. -/
theorem arc_of_loc' (hP : C.P.Simple) (hN : C.model.IsNF Q N)
    (ho : o < N.arcs.length) (hne : (N.F C.model Q).Nonempty)
    (he : OracleQ.ek C.model Q N o = x) :
    OracleQ.sk C.model Q N (OracleQ.succP N.arcs.length o) = x := by
  rw [← auto OracleQ.ek_eq_sk_succ, he]

end Arc

/-! ## The window ends -/

section End

variable {J : Merge.Junction} {P : Polygon}

theorem win_pos_eq_sidePt (M : Model) (Q : Polygon) (x : WPos) :
    M.pos Q x = M.W.sidePt x.edge (M.param Q x) := rfl

theorem mvalid_half (hd : d < E₁ J) (hg : GapOut J d) : MValid J d (1 / 2) := by
  refine ⟨hd, fun h => ?_, fun h => ?_, by grind⟩
  · rcases hg h.1 with h' | h' <;> omega
  · rcases hg h.1 with h' | h' <;> omega

/-- **The window end at an arc end** of `N₁`: its image `(mEdge dE, hE)` in the walk of `C`. -/
theorem wend_map (hP : J.P.Simple) (hdE : dE < E₁ J) (hg : GapOut J dE)
    (heE : (b₁ J + dE) % J.left.model.W.n = eE)
    (hpp : J.left.model.ProperPos P.sheared P.n ⟨eE, hE⟩)
    (hy : |(J.left.model.pos P.sheared ⟨eE, hE⟩).2| < J.left.radius) :
    P.PosW J (mEdge J dE) hE ∧ P.offK J (mEdge J dE) hE =
      (Lst J) + ψ J dE + J.left.model.param P.sheared ⟨eE, hE⟩ := by
  have hv := mvalid_half hdE hg
  have hpar := auto param_corr hP hv _ P.sheared hE
  rw [heE] at hpar
  have hpt := auto edge_corr hP hv _ (J.left.model.param P.sheared ⟨eE, hE⟩)
  rw [heE] at hpt
  have hm : mEdge J dE < J.whole.model.W.n := by
    exact Nat.mod_lt _ (by grind [win_gW_lt])
  have hpp' : J.whole.model.ProperPos P.sheared P.n ⟨mEdge J dE, hE⟩ := by
    grind [Core.Model.ProperPos]
  refine ⟨posW_of_inner hm hpp' ?_, ?_⟩
  · rw [win_pos_eq_sidePt, hpar]
    rwa [hpt]
  · rw [win_offK_eq hm hpp', hpar]
    unfold mEdge
    rw [dOf_add_mod win_gW_lt (Lst_ψ_lt hP hdE)]
    grind

theorem win_pred_mod {n b : ℕ} (hb : b < n) (hd : d < n) (h1 : 1 ≤ d) (he : (b + d) % n = e)
    (he0 : e ≠ 0) : (b + (d - 1)) % n + 1 = e := by
  by_cases h : b + d < n
  · rw [Nat.mod_eq_of_lt h] at he
    rw [auto Nat.mod_eq_of_lt]; omega
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] at he
    rw_auto_2

/-- **The cut witness of a window end at an arc end.** -/
theorem wend_cut {G : Set (Set Point)} (hdE : dE < E₁ J)
    (hheE : (b₁ J + dE) % J.left.model.W.n = eE) (htE0 : 0 ≤ tE) (htE1 : tE ≤ 1)
    (hcut : J.left.model.IsCut G (eE + tE))
    (hg : GapOut J dE)
    (h0 : tE = 0 → 1 ≤ dE ∧ eE ≠ 0 ∧ (0 < J.lδ → dE < lL1 J ∨ lL1 J + J.lδ < dE))
    (hn₁ : dE < J.left.model.W.n) :
    ∃ d t, MValid J d t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (Lst J) + ψ J dE + tE = (Lst J) + ψ J d + t ∧
      J.left.model.IsCut G (((b₁ J + d) % J.left.model.W.n : ℕ) + t) := by
  rcases lt_or_eq_of_le htE0 with hpos | hz
  · refine ⟨dE, tE, ⟨hdE, fun h => ?_, fun h => ?_, by grind⟩, htE0, htE1,
      rfl, ?_⟩
    · rcases hg h.1 with h' | h' <;> omega
    · rcases hg h.1 with h' | h' <;> omega
    grind
  · obtain ⟨h1, he0, hg'⟩ := h0 hz.symm
    refine ⟨dE - 1, 1, ⟨by omega, fun h => ?_, fun h => ?_, by grind⟩,
      zero_le_one, le_rfl, ?_, ?_⟩
    · omega
    · omega
    · rw [← hz, ← show ψ J (dE - 1) + 1 = ψ J dE by
          unfold ψ; grind]; grind
    · rw [← hz, add_zero] at hcut
      rw [← win_pred_mod b₁_lt hn₁ h1 hheE he0] at hcut; grind

section
variable (hP : J.P.Simple) (hδ : 0 < J.lδ)
include hP hδ

/-- **The window end at the gap start.** -/
theorem wend_gap :
    P.PosW J ((((gW J + Lst J) % J.whole.model.W.n) + lL1 J) % J.whole.model.W.n) 0 ∧
      P.offK J ((((gW J + Lst J) % J.whole.model.W.n) + lL1 J) %
        J.whole.model.W.n) 0 = (Lst J) + lL1 J := by
  obtain ⟨-, -, -, -, -, -, hlt, heq, hlt'⟩ := gap_facts hP hδ
  rw [Nat.mod_add_mod, add_assoc, heq]
  refine ⟨⟨hlt', ⟨le_refl _, by simp [Model.param], Nat.zero_le _⟩, by omega⟩, ?_⟩
  rw [win_offK_eq hlt' ⟨le_refl _, by simp [Model.param], Nat.zero_le _⟩, ← heq, dOf_add_mod win_gW_lt hlt]
  simp [Model.param]

/-- **The two ends of the gap are the same point** (the copies of the top of `C₁`). -/
theorem gap_pt :
    J.left.model.W.sidePt ((b₁ J + (lL1 J + J.lδ)) % J.left.model.W.n) 0 =
      J.left.model.W.sidePt ((b₁ J + lL1 J) % J.left.model.W.n) 0 := by
  obtain ⟨-, h7, hl1, hb, hτp, hτl, -⟩ := gap_facts hP hδ
  have_hm1_2
  rw [hb, hl1, h7, win_n₁_eq (J := J), show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁ + 7) = 6 + (2 * J.left.m + 7) by
      omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt,
    show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁) = 2 * J.left.m + 6 by omega,
    auto Nat.mod_eq_of_lt]
  obtain ⟨a⟩ := sidePt_top_copies J.left
  grind

end

end End

/-! ## The gathered arcs -/

section Gath

/-- The arc list `l` is stored at `A` (normalised ends). -/
def Gath (M : Model) (Q : Polygon) (N : NF) (m : ℕ → ℕ) (A : ℕ) (l : List ℕ) : Prop :=
  ∀ k, k < l.length → ShotList.arcAt m A k = nArc M Q N (l.getD k 0)

theorem arc_mem_region {Q : Polygon} {N : NF} (hN : M.IsNF Q N)
    (hj : j < N.arcs.length) : (N.arc j).reg < N.nRegions ∧ j ∈ (N.region (N.arc j).reg).arcs := by
  obtain ⟨-, -, -, reg, -, -, hA, -⟩ := hN
  have h1 := (hA.1 j hj).1
  exact ⟨h1, (auto (hA.2.2.2 _ h1 j).2)⟩

/-- **A point of a gathered arc is in `loSet`.** -/
theorem mem_loSet {Q : Polygon} {N : NF}
 (hg : Gath M Q N m A l) (hl : ∀ a ∈ l, a < N.arcs.length)
    (hpp : ∀ j, j < N.arcs.length → M.ProperPos Q n' (N.arc j).s ∧ M.ProperPos Q n' (N.arc j).e)
    {a : ℕ} (ha : a ∈ l) (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : CIn (M.key Q (N.arc a).s) (M.key Q (N.arc a).e) (p + t)) :
    M.W.sidePt p t ∈ ShotList.loSet M Q m A l.length [] := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨hs, he⟩ := hpp _ (hl _ ha)
  refine ⟨p, t, hp, ht0, ht1, ⟨k, hk, ?_⟩, by grind, rfl⟩
  rw [hg k hk, show l.getD k 0 = l[k] by grind]
  unfold nArc
  rw [(Restore.normOf_facts hs).2.2.2.1, (Restore.normOf_facts he).2.2.2.1]
  omega

end Gath

/-! ## Coverage -/

section Cover

variable {J : Merge.Junction} {P : Polygon} {N₁ : NF}

theorem key₁_range {Q : Polygon} {x : WPos} (hx : x.edge < M.W.n)
    (hpp : M.ProperPos Q n' x) : 0 ≤ M.key Q x ∧ M.key Q x < M.W.n := by
  unfold Model.key
  have h1 := hpp.1; have h2 := hpp.2.1
  have : ((x.edge + 1 : ℕ) : ℝ) ≤ M.W.n := by exact_mod_cast hx
  grind

/-- **Coverage by the arc after the key.** -/
theorem cover_arc (hP : J.P.Simple) (hN : J.left.model.IsNF P.sheared N₁)
 (hg : Gath J.left.model P.sheared N₁ m A l)
    (hl : ∀ a ∈ l, a < N₁.arcs.length) (ho : o < N₁.arcs.length)
    (hol : OracleQ.sj N₁ o ∈ l) (hx0 : 0 ≤ x) (hxn : x < J.left.model.W.n)
    (hab : OracleQ.sk J.left.model P.sheared N₁ o ≠ OracleQ.ek J.left.model P.sheared N₁ o)
    (hin : sideInArc (OracleQ.sk J.left.model P.sheared N₁ o)
        (OracleQ.ek J.left.model P.sheared N₁ o) x ∨
      OracleQ.sk J.left.model P.sheared N₁ o = x)
 (hd : d < E₁ J) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlt : off J.left.model.W.n (b₁ J) x < d + t)
    (hup : d + t ≤ off J.left.model.W.n (b₁ J)
        (OracleQ.ek J.left.model P.sheared N₁ o) ∨
      off J.left.model.W.n (b₁ J) (OracleQ.ek J.left.model P.sheared N₁ o) <
        off J.left.model.W.n (b₁ J) x) :
    J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) t ∈
      ShotList.loSet J.left.model P.sheared m A l.length [] := by
  set M := J.left.model with hM
  have hpp : ∀ j, j < N₁.arcs.length → M.ProperPos P.sheared P.sheared.n (N₁.arc j).s ∧
      M.ProperPos P.sheared P.sheared.n (N₁.arc j).e := fun j hj => by
    obtain ⟨-, -, -, reg, -, -, -, -, -, -, h⟩ := hN; grind
  obtain ⟨reg, -, -, harc⟩ := OracleQ.isArc_sj hN ho
  obtain ⟨hs0, hsn, he0, hen, -⟩ := harc
  have hp := Nat.mod_lt (b₁ J + d) (show 0 < M.W.n by grind [win_n₁_eq])
  have hy : off M.W.n (b₁ J) (((b₁ J + d) % M.W.n : ℕ) + t) = d + t :=
    off_key b₁_lt (lt_of_lt_of_le hd (E₁_le hP)) ht0 ht1
  have hyr : 0 ≤ (((b₁ J + d) % M.W.n : ℕ)) + t ∧ (((b₁ J + d) % M.W.n : ℕ)) + t < M.W.n := by
    have : (((b₁ J + d) % M.W.n + 1 : ℕ) : ℝ) ≤ M.W.n := by exact_mod_cast hp
    grind
  have hb0 : (0 : ℝ) ≤ b₁ J := Nat.cast_nonneg _
  refine mem_loSet hg hl hpp hol hp ht0 ht1.le ?_
  refine cIn_of_U hb0 (by exact_mod_cast b₁_lt) hsn he0 hen hx0 hxn hyr.1 hyr.2 hab hin (by grind) ?_
  rwa [hy]
