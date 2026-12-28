module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMap2

/-!
# The sweep (WP-D), stage 3: completeness of the reading of the `C₁` part in the walk of `C₁`

`map_complete`: a chord of `C` seen from `a` (not above the top of `C₁`) attached at a position
of the `C₁` part beyond the start, whose point is not `v`, is a genuine hit of the model of `C₁`,
arriving at the position of some valid `b₁`-offset `d` with `mEdge d = p`.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

section MapComplete

variable {σ t : ℝ}

variable {J : Merge.Junction}

set_option hygiene false

local macro "have_hE₁_2" : tactic => `(tactic| (
    have hE₁ : E₁ J = 2 * J.m₁ + 7 := by unfold E₁; omega
    have hrn : r < 2 * J.m₁ + 7 := by omega))

/-- **Completeness of the reading of the `C₁` part.** -/
theorem map_complete (hP : J.P.Simple) {a : Point} (ha₁ : a.2 ≤ J.left.top.2)
    (hσ : σ = 1 ∨ σ = -1) (hfree : J.whole.FreeAt a σ) {p : ℕ}
    (hA : J.whole.model.W.SideAttach (J.whole.shoot a σ) p t)
    (hend : J.whole.model.W.sidePt p t = rayPt a σ (J.whole.hitParam a σ))
    (hoff : (Lst J) < J.oW (p + t)) (hnv : J.whole.model.W.sidePt p t ≠ J.shared) :
    Genuine J.left a σ (J.whole.hitParam a σ) ∧ ∃ d, MValid J d t ∧ mEdge J d = p ∧
      Sweep.Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
        ((b₁ J + d) % J.left.model.W.n) t := by
  have hn := cm_n J.whole
  have hn₁ := cm_n J.left
  have_hm
  have_hm1_2
  have hτ₁ := tpos_lt J.left J.m₁
  have hτw := tpos_lt J.whole J.m₁
  have hτw' := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  have ht1 := hA.2.2.1
  set D := dOf J.whole.model.W.n (gW J) p with hDdef
  have hD := dOf_lt (show 0 < J.whole.model.W.n by omega) (gW J) p
  rw [show J.oW (p + t) = D + t by rw [oW_def, off_key' (by unfold gW; omega) hA.1 hA.2.1 ht1]] at hoff
  have hDL : Lst J ≤ D := by
    by_contra h
    have : (D : ℝ) + 1 ≤ Lst J := by exact_mod_cast (by omega)
    linarith
  have hpD : p = (gW J + (Lst J + (D - Lst J))) % J.whole.model.W.n := by
    rw [show Lst J + (D - Lst J) = D by omega, hDdef, add_dOf (by unfold gW; omega) hA.1]
  set r := D - Lst J with hr
  -- the left stretch
  have viaLeft : ∀ r' : ℕ, r' < llen J → p = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + r') %
      J.whole.model.W.n → (t = 0 → r' ≠ 0 ∧ r' ≠ lL1 J) →
      ∀ d, (b₁ J + d) % J.left.model.W.n =
        (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ r') % J.left.model.W.n →
      MValid J d t → mEdge J d = p →
      Genuine J.left a σ (J.whole.hitParam a σ) ∧ ∃ d, MValid J d t ∧ mEdge J d = p ∧
        Sweep.Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
          ((b₁ J + d) % J.left.model.W.n) t := by
    intro r' hr' hp' hsec d hd hvd hmd
    rw [hp'] at hA hend
    obtain ⟨hg'⟩ := auto genuine_of_attach J hP ha₁ hσ hfree (by rw [lL1_add_lL2]; omega)
    grind
  -- the box block of `C`
  have viaBox : ∀ (hv : ¬ VNotTop J) r'', r'' < 7 →
      p = (2 * J.whole.m + 6 + r'') % J.whole.model.W.n → (t = 0 → 1 ≤ r'') →
      ∀ d, (b₁ J + d) % J.left.model.W.n =
        (2 * J.left.m + 6 + r'') % J.left.model.W.n →
      MValid J d t → mEdge J d = p →
      Genuine J.left a σ (J.whole.hitParam a σ) ∧ ∃ d, MValid J d t ∧ mEdge J d = p ∧
        Sweep.Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
          ((b₁ J + d) % J.left.model.W.n) t := by
    intro hv r'' hr'' hp' hsec d hd hvd hmd
    rw [hp'] at hA hend
    obtain ⟨hg'⟩ := auto genuine_of_attach_box J
    grind
  -- the point of the arrival position is the point of `p`
  have hpt₁ : ∀ e₁, Sweep.Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ e₁ t →
      J.left.model.W.sidePt e₁ t ≠ J.shared := by
    grind [Arrival]
  have hvM : J.whole.model.W.sidePt (6 + J.whole.tpos (J.m₁ + 2 * J.m₂)) 0 = J.shared := by
    have := start_pt J hP
    rwa [add_zero, auto Nat.mod_eq_of_lt] at this
  by_cases hVNT : VNotTop J
  · have_hlOff
    have hE₁ : E₁ J = llen J + J.lδ := by unfold E₁; omega
    have hL := lL1_add_lL2 J
    have hrl : r < llen J := by omega
    have hpL : p = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + r) % J.whole.model.W.n := by
      rw [left_edge_eq, hlOff]; omega
    by_cases hsp : t = 0 ∧ r = lL1 J ∧ lL1 J < llen J
    · -- the split vertex
      obtain ⟨ht, hrl1, hlt⟩ := hsp
      obtain ⟨h7, hl1, hl2⟩ := left_G (show 0 < J.lδ by
          grind [lL2, Merge.Junction.lδ])
      have htop : J.whole.model.W.sidePt p t = J.left.top := by
        rw [hpL, hrl1, ht]
        exact auto sidePt_splitL0 J hP (empty_subset _)
      obtain ⟨hgen, hA1⟩ := auto genuine_of_split J
      obtain ⟨hp6, hp26⟩ := sidePt_top_copies J.left
      have hψ1 : ψ J (lL1 J) = lL1 J := by unfold ψ; grind
      have hψ2 : ψ J (lL1 J + 7) = lL1 J := by
        grind [ψ]
      have hvtop : J.left.top ≠ J.shared := by grind
      rcases hσ with hσ1 | hσ1
      · refine ⟨hgen, lL1 J, ⟨by omega, by omega, by grind, fun _ => ?_⟩, ?_, ?_⟩
        · rw [hb, hl1, hn₁, hm1, auto Nat.mod_eq_of_lt,
            show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁) = 2 * J.left.m + 6 by omega,
            hp26]
          omega
        · rw [mEdge_def, hψ1, hpD, hrl1]
        · rwd [hb, hl1, hn₁, hm1, Nat.mod_eq_of_lt,
            show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁) = 2 * J.left.m + 6 by omega,
            ht]
          grind
      · refine ⟨hgen, lL1 J + 7, ⟨by omega, by omega, by omega, fun _ => ?_⟩, ?_, ?_⟩
        · have e6 : (b₁ J + (lL1 J + 7)) % J.left.model.W.n = 6 := by
            rwd [hb, hl1, hn₁, hm1, show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁ + 7) =
              6 + (2 * J.m₁ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
          grind
        · rw [mEdge_def, hψ2, hpD, hrl1]
        · rwd [hb, hl1, hn₁, hm1, show 6 + J.left.tpos J.m₁ + (2 * J.m₁ - J.left.tpos J.m₁ + 7) =
            6 + (2 * J.m₁ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt, ht]
          grind
    · have hsec : t = 0 → r ≠ 0 ∧ r ≠ lL1 J := by
        intro ht
        refine ⟨fun h0 => hnv ?_, by grind⟩
        rw [hpL, h0, ht, add_zero, auto Nat.mod_eq_of_lt]
        omega
      -- the position `dq r` of the walk of `C₁`
      refine viaLeft r hrl hpL hsec (dq (lL1 J) J.lδ r) (by grind) ⟨by
          grind, ?_, ?_, ?_⟩ ?_
      · grind
      · grind
      · intro ht h
        have hArr := (auto genuine_of_attach J hP ha₁ hσ hfree _ hsec
          (hpL ▸ hA) (hpL ▸ hend)).2
        grind
      · rw [mEdge_def, show ψ J (dq (lL1 J) J.lδ r) = r by
            grind [ψ], ← hpD]
  · obtain ⟨hτ0, hδ0⟩ := nvt_left J hP hVNT
    have hψ : ∀ d, ψ J d = d := fun d => by unfold ψ; grind
    have htopC : J.whole.model.W.sidePt (2 * J.whole.m + 6) 0 = J.shared := by
      rw [(sidePt_top_copies J.whole).2, shared_eq_top J hVNT]
    have hsplit : ∀ d, ¬ (0 < J.lδ ∧ d = lL1 J ∧ t ≠ 0) := by omega
    have hgap : ∀ d, ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ) := by omega
    by_cases hbox : Lst J < lOff J
    · obtain ⟨-, hlo, hτs⟩ := caseB_facts J hbox
      have_hb
      have_hE₁_2
      by_cases hr7 : r < 7
      · have hpB : p = (2 * J.whole.m + 6 + r) % J.whole.model.W.n := by
          rw [hpD]; congr 1; unfold gW; omega
        have hsec : t = 0 → 1 ≤ r := by
          intro ht; by_contra h0
          apply hnv
          rw [hpB, ht, show r = 0 by omega, add_zero, auto Nat.mod_eq_of_lt]
          omega
        refine viaBox hVNT r hr7 hpB hsec r (by rw [hb]) ⟨by omega, hgap r, hsplit r, ?_⟩ ?_
        · intro ht h
          have hArr := (genuine_of_attach_box J hP hVNT ha₁ hσ hfree hr7 hsec (hpB ▸ hA)
            (hpB ▸ hend)).2
          grind
        · rw [mEdge_def, hψ, ← hpD]
      · have hpL : p = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + (r - 7)) % J.whole.model.W.n := by
          rw [left_edge_eq, hlo, hpD]; grind
        have hsec : t = 0 → r - 7 ≠ 0 ∧ r - 7 ≠ lL1 J := by
          intro ht
          refine ⟨fun h0 => hnv ?_, by omega⟩
          rw [hpL, h0, ht, add_zero, auto Nat.mod_eq_of_lt]
          omega
        refine viaLeft (r - 7) (by omega) hpL hsec r ?_ ⟨by omega, hgap r, hsplit r, ?_⟩ ?_
        · unfold dq; rwd [ite_eq_left, hb, hτ0, hn₁, show 2 * J.left.m + 6 + r = (6 + 0 + (r - 7)) + (2 * J.left.m + 7) by omega,
            Nat.add_mod_right]
        · intro ht h
          have hArr := (auto genuine_of_attach J hP ha₁ hσ hfree
            _ hsec (hpL ▸ hA) (hpL ▸ hend)).2
          rw [show (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ (r - 7)) %
              J.left.model.W.n = (b₁ J + r) % J.left.model.W.n by
              unfold dq; rwd [ite_eq_left, hb, hτ0, hn₁, show 2 * J.left.m + 6 + r = (6 + 0 + (r - 7)) + (2 * J.left.m + 7) by omega,
                Nat.add_mod_right]] at hArr
          exact auto hpt₁
        · rw [mEdge_def, hψ, ← hpD]
    · obtain ⟨hτs, hlo, hLst⟩ := caseC_facts J hVNT hbox
      have_hb_2
      have_hE₁_2
      by_cases hr2 : r < 2 * J.m₁
      · have hpL : p = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + r) % J.whole.model.W.n := by
          rw [left_edge_eq, hlo, hpD]
        have hsec : t = 0 → r ≠ 0 ∧ r ≠ lL1 J := by
          intro ht
          refine ⟨fun h0 => hnv ?_, by omega⟩
          rw [hpL, h0, ht, add_zero, auto Nat.mod_eq_of_lt]
          omega
        refine viaLeft r (by omega) hpL hsec r ?_ ⟨by omega, hgap r, hsplit r, ?_⟩ ?_
        · unfold dq; rwd [ite_eq_left, hb]
        · intro ht h
          have hArr := (auto genuine_of_attach J hP ha₁ hσ hfree
            _ hsec (hpL ▸ hA) (hpL ▸ hend)).2
          grind
        · rw [mEdge_def, hψ, ← hpD]
      · have hpB : p = (2 * J.whole.m + 6 + (r - 2 * J.m₁)) % J.whole.model.W.n := by
          rw [hpD]; congr 1; unfold gW; omega
        have hsec : t = 0 → 1 ≤ r - 2 * J.m₁ := by
          intro ht; by_contra h0
          apply hnv
          rw [hpB, ht, show r - 2 * J.m₁ = 0 by omega, add_zero, auto Nat.mod_eq_of_lt]
          omega
        have e : (b₁ J + r) % J.left.model.W.n =
            (2 * J.left.m + 6 + (r - 2 * J.m₁)) % J.left.model.W.n := by
          rw [hb, hτ0]; congr 1; omega
        refine viaBox hVNT (r - 2 * J.m₁) (by omega) hpB hsec r e
          ⟨by omega, hgap r, hsplit r, ?_⟩ ?_
        · intro ht h
          have hArr := (auto genuine_of_attach_box J hP hVNT ha₁ hσ hfree _ hsec (hpB ▸ hA)
            (hpB ▸ hend)).2
          exact auto hpt₁
        · rw [mEdge_def, hψ, ← hpD]
