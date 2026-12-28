module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseOraclePlan

/-!
# WP-M (E7-B, part 6): the chain arcs of a subarc

For a subarc of `L ≤ n - 1` walk edges of the interior walk (`SubOK`), the one or two arcs of
the chain model of its chain (`chain_arcSet_one`, `chain_arcSet_two`) satisfy everything the
chain oracles require (`CArc`: proper ends on the walk, inner points, weight at most `L`) and
have the point sets of the corresponding parts of the subarc (`chainArcs_one`,
`chainArcs_two`).
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideE)
open Chazelle.Geometry (lerp lerp_zero lerp_one)

variable {e γ : ℕ}

variable {Q : Polygon}

/-- **A chain arc query**: the ends are proper positions on the walk of the chain model, non-vertex
ends are inner points, the weight is at most `γ`, and the point set is `S`. -/
def CArc (Q : Polygon) (C : Chain) (s e : WPos) (γ : ℕ) (S : Set Point) : Prop :=
  C.model.ProperPos Q Q.n s ∧ C.model.ProperPos Q Q.n e ∧
    s.edge < C.model.W.n ∧ e.edge < C.model.W.n ∧
    (s.hgt = 0 ∨ C.model.InnerPt (C.model.pos Q s)) ∧
    (e.hgt = 0 ∨ C.model.InnerPt (C.model.pos Q e)) ∧
    C.model.arcWt (C.model.key Q s) (C.model.key Q e) ≤ γ ∧
    C.model.arcSet (C.model.key Q s) (C.model.key Q e) = S

/-- **A subarc of the interior walk** from `⟨u, sh⟩` to `⟨(u + ee) mod n, eh⟩` meeting `L ≤ n - 1`
walk edges (the end normalized). -/
structure SubOK (Q : Polygon) (u L sh ee eh : ℕ) : Prop where
  hu : u < Q.n
  h1 : 1 ≤ L
  h2 : L + 1 ≤ Q.n
  hs : Q.interiorModel.ProperPos Q Q.n ⟨u, sh⟩
  he : Q.interiorModel.ProperPos Q Q.n ⟨(u + ee) % Q.n, eh⟩
  hee : (eh = 0 ∧ ee = L) ∨
    (eh ≠ 0 ∧ ee + 1 = L ∧ 0 < Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩)
  hxy : Q.interiorModel.param Q ⟨u, sh⟩ < ee + Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩

theorem chain_counted (C : Chain) :
    ∀ p, p < C.model.W.n → (C.model.counted p ↔ 6 ≤ p ∧ p < 2 * C.m + 6) :=
  fun p hp => chainModel_counted_iff C p hp

theorem keyCeil_le_succ {f : ℝ} : keyCeil e f ≤ e + 1 := by
  grind [keyCeil]

/-- An inner point of the chain model from a proper interior position with the same point. -/
theorem innerPt_of_mi {C : Chain} (hC : C.P = Q) {p h : ℕ} (hp : p < Q.n)
    (hpp : Q.interiorModel.ProperPos Q Q.n ⟨p, h⟩) {z : Point}
    (hz : z = Q.interiorModel.pos Q ⟨p, h⟩) : C.model.InnerPt z := by
  obtain ⟨b1, b2⟩ := mi_pos_bound hp hpp
  rw [← hz, ← hC] at *
  exact innerPt_chain C b1 b2

section

variable {u L sh ee eh : ℕ} (h : SubOK Q u L sh ee eh)

include h in
theorem sub_ee_le : ee ≤ L := by
  rcases h.hee with ⟨-, h1⟩ | ⟨-, h1, -⟩ <;> omega

include h in
theorem sub_he' : ee < L ∨ (ee = L ∧ eh = 0) := by
  rcases h.hee with ⟨h0⟩ | ⟨-, h1, -⟩
  all_goals omega

include h in
theorem sub_keyCeil : keyCeil ee (Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩) = L := by
  grind [keyCeil, SubOK.hee, Model.param]

set_option hygiene false

local macro "have_ht_4" : tactic => `(tactic| (
    have ht : τ < 2 * L := tau_lt
    have hn : (MC Q u L h.h1 h.h2).W.n = 2 * L + 7 := cm_n'
    have hee := sub_ee_le h))

local macro "by_cases_h0" : tactic => `(tactic| (
    by_cases h0 : eh = 0
    · grind
    right
    have hel : ee < L := by rcases sub_he' h with h' | ⟨-, h'⟩; all_goals omega))

include h in
/-- **The chain arc of a subarc, no split.** -/
theorem chainArcs_one (hs : tau Q u L h.h1 h.h2 ≤ L) (hγ : L ≤ γ) :
    CArc Q (ch Q u L h.h1 h.h2) ⟨6 + tau Q u L h.h1 h.h2, sh⟩
      ⟨6 + tau Q u L h.h1 h.h2 + ee, eh⟩ γ
      (oset Q.interiorWalk u (Q.interiorModel.param Q ⟨u, sh⟩)
        (ee + Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩)) := by
  have hu := h.hu
  have h1 := h.h1
  set τ := tau Q u L h.h1 h.h2 with hτ
  have_ht_4
  have hps := param_start hu h.h1 h.h2 sh
  have hpe := param_end_one hu h.h1 h.h2 hs (sub_he' h)
  have hA := agree_pre hu h.h1 h.h2
  refine ⟨⟨by rw [hps]; exact h.hs.1, by rw [hps]; exact h.hs.2.1, h.hs.2.2⟩,
    ⟨by rw [hpe]; exact h.he.1, by rw [hpe]; exact h.he.2.1, h.he.2.2⟩,
    by grind, by grind, ?_, ?_, ?_,
    chain_arcSet_one hu h.h1 h.h2 hs ⟨h.hs.1, h.hs.2.1⟩ ⟨h.he.1, h.he.2.1⟩ (sub_he' h) h.hxy⟩
  · right
    have := auto pos_agree (M := Q.interiorModel) (M' := MC Q u L h.h1 h.h2) hA Q (d := 0)
      _ sh
    rwd [Nat.add_zero, Nat.add_zero, mi_n, Nat.mod_eq_of_lt hu, hn,
      Nat.mod_eq_of_lt] at this
    exact innerPt_of_mi ch_P hu h.hs this.symm
  · by_cases_h0
    have := auto pos_agree (M := Q.interiorModel) (M' := MC Q u L h.h1 h.h2) hA Q (d := ee)
      _ eh
    rw [mi_n, hn, Nat.mod_eq_of_lt (show 6 + τ + ee < 2 * L + 7 by omega)] at this
    exact innerPt_of_mi ch_P (auto Nat.mod_lt) h.he this.symm
  · have hk := sub_keyCeil h
    have hw := auto arcWt_off (ch Q u L h.h1 h.h2).model (hi := 2 * L + 6) (chain_counted (ch Q u L h.h1 h.h2))
      _ (u := 6 + τ) _ _
      h.hs.1 h.hs.2.1 h.he.1 h.he.2.1 h.hxy
    rwd [hn, Nat.mod_eq_of_lt, hk] at hw
    grind [Model.key]

include h in
/-- **The chain arcs of a subarc, split at the top.** -/
theorem chainArcs_two (hs : L < tau Q u L h.h1 h.h2) (hγ : L ≤ γ) :
    CArc Q (ch Q u L h.h1 h.h2) ⟨6 + tau Q u L h.h1 h.h2, sh⟩ ⟨2 * L + 6, 0⟩ γ
      (oset Q.interiorWalk u (Q.interiorModel.param Q ⟨u, sh⟩)
        ((2 * L - tau Q u L h.h1 h.h2 : ℕ))) ∧
    CArc Q (ch Q u L h.h1 h.h2) ⟨6, 0⟩ ⟨6 + (ee - (2 * L - tau Q u L h.h1 h.h2)), eh⟩ γ
      (oset Q.interiorWalk u ((2 * L - tau Q u L h.h1 h.h2 : ℕ))
        (ee + Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩)) := by
  have hu := h.hu
  have h1 := h.h1
  set τ := tau Q u L h.h1 h.h2 with hτ
  set L₁ := 2 * L - τ with hL₁
  have_ht_4
  have hle : L₁ ≤ ee := by rcases h.hee with ⟨-, h'⟩ | ⟨-, h', -⟩ <;> omega
  have hps := param_start hu h.h1 h.h2 sh
  have hpe := param_end_two hu h.h1 h.h2 hs hle (sub_he' h)
  have hxy2 : L₁ < ee + Q.interiorModel.param Q ⟨(u + ee) % Q.n, eh⟩ := by
    rcases h.hee with ⟨h0⟩ | ⟨h0, h', hp⟩
    · have : (L₁ : ℝ) < ee := by exact_mod_cast (by omega)
      grind [Model.param]
    · have : (L₁ : ℝ) ≤ ee := by exact_mod_cast hle
      linarith
  obtain ⟨hS1, hS2⟩ := chain_arcSet_two hu h.h1 h.h2 hs hle ⟨h.hs.1, h.hs.2.1⟩
    ⟨h.he.1, h.he.2.1⟩ (sub_he' h) hxy2
  have hc := chain_counted (ch Q u L h.h1 h.h2)
  have hk := sub_keyCeil h
  constructor
  · refine ⟨⟨by rw [hps]; exact h.hs.1, by rw [hps]; exact h.hs.2.1, h.hs.2.2⟩,
      ⟨le_rfl, zero_lt_one, Nat.zero_le _⟩,
      by grind, by grind, ?_,
      Or.inl rfl, ?_, hS1⟩
    · right
      have := auto pos_agree (M := Q.interiorModel) (M' := MC Q u L h.h1 h.h2) (agree_pre hu h.h1 h.h2) Q (d := 0)
        _ sh
      rwd [Nat.add_zero, Nat.add_zero, mi_n, Nat.mod_eq_of_lt hu, hn,
        Nat.mod_eq_of_lt] at this
      exact innerPt_of_mi ch_P hu h.hs this.symm
    · have hw := auto arcWt_off (ch Q u L h.h1 h.h2).model (hi := 2 * L + 6) hc
        _ (u := 6 + τ) (e := L₁) _ _
        h.hs.1 h.hs.2.1 le_rfl zero_lt_one
        (by have : (1 : ℝ) ≤ L₁ := by exact_mod_cast (by omega)
            linarith [h.hs.2.1])
        (Or.inr ⟨by grind [keyCeil], by grind⟩)
      rwd [hn, Nat.mod_eq_of_lt] at hw
      rw [key_eq, key_eq, hps, param_zero, add_zero,
        show ((2 * L + 6 : ℕ)) = ((6 + τ + L₁ : ℕ) : ℝ) + 0 by
          rw [add_zero]; congr 1; omega]
      grind [keyCeil]
  · refine ⟨⟨le_rfl, zero_lt_one, Nat.zero_le _⟩,
      ⟨by rw [hpe]; exact h.he.1, by rw [hpe]; exact h.he.2.1, h.he.2.2⟩,
      by grind, by grind, Or.inl rfl,
      ?_, ?_, hS2⟩
    · by_cases_h0
      have := auto pos_agree (M := Q.interiorModel) (M' := MC Q u L h.h1 h.h2) (agree_post hu h.h1 h.h2 hs) Q (d := ee - L₁)
        _ eh
      rw [mi_n, hn, Nat.mod_eq_of_lt (show 6 + (ee - L₁) < 2 * L + 7 by omega),
        show u + L₁ + (ee - L₁) = u + ee by omega] at this
      exact innerPt_of_mi ch_P (auto Nat.mod_lt) h.he this.symm
    · have hw := auto arcWt_off (ch Q u L h.h1 h.h2).model (hi := 2 * L + 6) hc
        _ (e := ee - L₁) _ le_rfl
        le_rfl zero_lt_one h.he.1 h.he.2.1 (by
          have e1 : ((ee - L₁ : ℕ) : ℝ) = ee - L₁ := Nat.cast_sub hle
          grind)
        (by grind [keyCeil_le_succ])
      rwd [hn, Nat.mod_eq_of_lt] at hw
      grind [Model.key, Model.param, keyCeil_le_succ]
