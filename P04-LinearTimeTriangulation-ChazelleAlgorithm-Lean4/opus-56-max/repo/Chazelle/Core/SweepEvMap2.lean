module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMap

/-!
# The sweep (WP-D), stage 3: soundness of the reading of the `C₁` part in the walk of `C₁`

`map_sound`: a hit of `C` (from `a`, at parameter `τ`) arriving in the model of `C₁` at the
position of `b₁`-offset `d` (`MValid`) is the chord of `C` attached at the walk edge `mEdge d` of
`M`, at the offset `Lst + ψ d + t`.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

section MapSound

variable {σ τ t : ℝ}

variable {J : Merge.Junction}

theorem mEdge_def (d : ℕ) :
    mEdge J d = (gW J + (Lst J + ψ J d)) % J.whole.model.W.n := rfl

theorem oW_def (x : ℝ) : J.oW x = off J.whole.model.W.n ((gW J)) x := rfl

/-- The point of `v` in the walk of `C₁` at its tour position. -/
theorem left_v_pt :
    J.left.model.W.sidePt (6 + J.left.tpos J.m₁) 0 = J.shared := by
  rw [Chazelle.Chain.sidePt_zero, vtx_tpos' J.left (show J.m₁ ≤ J.left.m from le_refl _)]; rfl

/-- The points of the copies of the top of `C₁` (when `v` is the top of `C`). -/
theorem left_top_pts (hv : ¬ VNotTop J) :
    J.left.model.W.sidePt 6 0 = J.shared ∧
      J.left.model.W.sidePt (2 * J.left.m + 6) 0 = J.shared := by
  obtain ⟨h1, h2⟩ := sidePt_top_copies J.left
  rw [left_top_eq J hv] at h1 h2
  grind

/-- `lδ = 0` forces `lL2 = 0`. -/
theorem lL2_of_lδ (h : J.lδ = 0) : lL2 J = 0 := by
  unfold Merge.Junction.lδ lL2 at *; grind

/-- The left case G. -/
theorem left_G (h : 0 < J.lδ) :
    J.lδ = 7 ∧ lL1 J = 2 * J.m₁ - J.left.tpos J.m₁ ∧ lL2 J = J.left.tpos J.m₁ ∧
      0 < J.left.tpos J.m₁ ∧ J.left.tpos J.m₁ < 2 * J.m₁ := by
  have := tpos_lt J.left J.m₁
  grind [Merge.Junction.left, lL2, Merge.Junction.lδ, lL1]

set_option hygiene false

local macro "refine_hS" : tactic => `(tactic| (
    refine ⟨hS, ?_⟩
    rw [oW_def, show ((gW J : ℕ)) = ((6 + J.whole.tpos J.m₁ : ℕ)) from rfl, hO]))

/-- **Soundness of the reading of the `C₁` part.** -/
theorem map_sound (hP : J.P.Simple) {a : Point} (hσ : σ = 1 ∨ σ = -1)
    (hτ : 0 < τ) (hhit : J.whole.hitParam a σ = τ) {d : ℕ} (hv : MValid J d t)
    (hA : Sweep.Arrival J.left.model.W (rayPt a σ τ) σ
      ((b₁ J + d) % J.left.model.W.n) t) :
    J.whole.model.W.SideAttach (J.whole.shoot a σ) (mEdge J d) t ∧
      J.oW ((mEdge J d) + t) = (Lst J) + ψ J d + t := by
  have hn := cm_n J.whole
  have hn₁ := cm_n J.left
  have_hm
  have_hm1_2
  have h1 := J.one_le_m₁
  have hτ₁ := tpos_lt J.left J.m₁
  have hτw := tpos_lt J.whole J.m₁
  have ht0 := hA.2.1
  have ht1 := hA.2.2.1
  obtain ⟨hdE, hgap, hsplit, hnv⟩ := hv
  -- the left stretch, at position `d'` (`dq d' = D`)
  have viaGen : ∀ d' : ℕ, d' < lL1 J + lL2 J → (t = 0 → d' ≠ 0 ∧ d' ≠ lL1 J) →
      (b₁ J + d) % J.left.model.W.n =
        (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d') % J.left.model.W.n →
      lOff J + d' = Lst J + ψ J d →
      J.whole.model.W.SideAttach (J.whole.shoot a σ) (mEdge J d) t ∧
        J.oW ((mEdge J d) + t) = (Lst J) + ψ J d + t := by
    intro d' hd' hsec he hoff
    rw [he] at hA
    obtain ⟨hS, hO⟩ := auto cut_of_genuine_gen J
    rw [show mEdge J d = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d') % J.whole.model.W.n by
        rw [mEdge_def, left_edge_eq, hoff]]
    refine_hS
    have : ((lOff J + d' : ℕ)) = ((Lst J + ψ J d : ℕ) : ℝ) := by rw [hoff]
    grind
  -- the split vertex
  have viaSplit : lL1 J < lL1 J + lL2 J → t = 0 →
      ((b₁ J + d) % J.left.model.W.n = 6 ∨
        (b₁ J + d) % J.left.model.W.n = 2 * J.left.m + 6) →
      lOff J + lL1 J = Lst J + ψ J d →
      J.whole.model.W.SideAttach (J.whole.shoot a σ) (mEdge J d) t ∧
        J.oW ((mEdge J d) + t) = (Lst J) + ψ J d + t := by
    intro hlt ht hk hoff
    subst ht
    rw [show mEdge J d = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + lL1 J) %
        J.whole.model.W.n by
        rw [mEdge_def, left_edge_eq, hoff], show J.whole.shoot a σ = Chazelle.segment a (rayPt a σ τ) by
        grind [Chain.shoot]]
    refine ⟨auto attach_split_of_arrival J, ?_⟩
    rw [oW_def, show ((gW J : ℕ)) = ((6 + J.whole.tpos J.m₁ : ℕ)) from rfl,
      off_left_gen J (by grind [llen, lL2, lL1]) le_rfl one_pos]
    have : ((lOff J + lL1 J : ℕ)) = ((Lst J + ψ J d : ℕ) : ℝ) := by rw [hoff]
    grind
  -- the box block of `C`
  have viaBox : ∀ d'' : ℕ, (hv' : ¬ VNotTop J) → d'' < 7 → (t = 0 → 1 ≤ d'') →
      (b₁ J + d) % J.left.model.W.n = (2 * J.left.m + 6 + d'') % J.left.model.W.n →
      gW J + (Lst J + ψ J d) = 2 * J.whole.m + 6 + d'' →
      2 * J.whole.m - J.whole.tpos J.m₁ + d'' = Lst J + ψ J d →
      J.whole.model.W.SideAttach (J.whole.shoot a σ) (mEdge J d) t ∧
        J.oW ((mEdge J d) + t) = (Lst J) + ψ J d + t := by
    intro d'' hv' hd'' hsec he hidx hoff
    rw [he] at hA
    obtain ⟨hS, hO⟩ := auto cut_of_genuine_box J
    rw [show mEdge J d = (2 * J.whole.m + 6 + d'') % J.whole.model.W.n by
        rw [mEdge_def, hidx]]
    refine_hS
    have : ((2 * J.whole.m - J.whole.tpos J.m₁ + d'' : ℕ)) = ((Lst J + ψ J d : ℕ) : ℝ) := by
      rw [hoff]
    grind
  by_cases hVNT : VNotTop J
  · -- case a: the left stretch fills the `C₁` part
    have_hlOff
    have hL := lL1_add_lL2 J
    rw [show E₁ J = llen J + J.lδ by unfold E₁; omega] at hdE
    rw [hb] at hA hnv viaGen viaSplit
    by_cases hdl : d < lL1 J
    · have_hψ
      refine viaGen d (by omega) (fun ht => ⟨fun hd0 => ?_, by omega⟩) ?_ (by omega)
      · apply hnv ht
        rwd [hd0, add_zero, Nat.mod_eq_of_lt]
        exact left_v_pt
      · grind
    · by_cases hδ : J.lδ = 0
      · have := lL2_of_lδ hδ; omega
      · have hδ' : 0 < J.lδ := by omega
        obtain ⟨h7, hl1, hl2⟩ := left_G hδ'
        rw [h7] at hgap hsplit hdE
        by_cases hd1 : d = lL1 J
        · refine viaSplit (by omega) (by grind) (Or.inr ?_) ?_
          · rw [hd1, hl1, hn₁, hm1, auto Nat.mod_eq_of_lt]; omega
          grind [ψ]
        · have hd2 : lL1 J + 7 ≤ d := by
            omega
          have hψ : ψ J d = d - 7 := by
            unfold ψ; rwd [ite_eq_left, ite_eq_right, h7]
          by_cases hs : d = lL1 J + 7 ∧ t = 0
          · refine viaSplit (by omega) hs.2 (Or.inl ?_) ?_
            · rw [hs.1, hl1, hn₁, hm1, show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁ + 7) =
                6 + (2 * J.m₁ + 7) by omega, Nat.add_mod_right, auto Nat.mod_eq_of_lt]
            omega
          · refine viaGen (d - 7) (by omega) (fun ht => ⟨by omega, fun h => hs ⟨by omega, ht⟩⟩)
              ?_ (by omega)
            unfold dq; rwd [ite_eq_right, h7, show d - 7 + 7 = d by omega]
  · -- `v` is the top of `C`: no gap, `ψ = id`
    obtain ⟨hτ0, hδ0⟩ := nvt_left J hP hVNT
    have_hψ
    obtain ⟨hp6⟩ := left_top_pts hVNT
    by_cases hbox : Lst J < lOff J
    · obtain ⟨-, hlo⟩ := caseB_facts J hbox
      have_hb
      rw_E₁
      rw [hb] at hA hnv viaGen viaSplit
      by_cases hd7 : d < 7
      · refine viaBox d hVNT hd7 (fun ht => ?_) (by grind) (by rw [hψ]; unfold gW; omega)
          (by omega)
        by_contra h0
        apply hnv ht
        rw [show d = 0 by omega, add_zero, auto Nat.mod_eq_of_lt]
        omega
      · refine viaGen (d - 7) (by omega) (fun ht => ⟨fun h0 => ?_, by omega⟩) ?_
          (by omega)
        · apply hnv ht
          rw [hn₁, show 2 * J.left.m + 6 + d = 6 + (2 * J.left.m + 7) by omega, Nat.add_mod_right,
            auto Nat.mod_eq_of_lt]
          omega
        · unfold dq; rwd [ite_eq_left, hτ0, hn₁, show 2 * J.left.m + 6 + d = (6 + 0 + (d - 7)) + (2 * J.left.m + 7) by omega,
            Nat.add_mod_right]
    · obtain ⟨hτs⟩ := caseC_facts J hVNT hbox
      have_hb_2
      rw_E₁
      rw [hb, hτ0] at hA hnv viaGen viaSplit
      by_cases hd2 : d < 2 * J.m₁
      · refine viaGen d (by omega) (fun ht => ⟨fun h0 => ?_, by omega⟩) ?_ (by omega)
        · apply hnv ht
          rw [h0, auto Nat.mod_eq_of_lt]
          omega
        grind
      · refine viaBox (d - 2 * J.m₁) hVNT (by omega) (fun ht => ?_) ?_ ?_ ?_
        · by_contra h0
          apply hnv ht
          rw [show 6 + 0 + d = 2 * J.left.m + 6 by omega, auto Nat.mod_eq_of_lt]
          omega
        · grind
        · rw [hψ]; unfold gW; omega
        omega
