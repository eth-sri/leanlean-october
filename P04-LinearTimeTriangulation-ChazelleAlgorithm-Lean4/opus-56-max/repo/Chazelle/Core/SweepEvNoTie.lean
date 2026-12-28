module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvAnchor

/-!
# The sweep (WP-D), stage 3: no tie at a copy of the shared vertex beyond the start

* `noTie_top`: at the copies `6` and `2m + 6` of the top of a chain (next to the slit) at most one
  chord of an admissible family is attached (the sector between the vertical slit and the tour
  contains one horizontal direction only; the argument of `oneAt_right`, for any chain);
* `noTieV_arith`: the positions of the shared vertex `v` with an offset beyond the start `Lst` are
  the copies `6` and `2m + 6` of the top of `C` (then `v` is the top of `C`);
* `noTieV` (**`NoTieV`**): no two distinct chords of `F₂⁺` are attached at a position of `v` with
  offset `> Lst`.
-/

namespace Chazelle.Core

@[expose] public section

open Set WalkEmbed

namespace Sweep

variable {F S₂ : Set (Set Point)} {k m m₁ m₂ b i : ℕ}

/-- **No tie next to the slit**: at the copies `6` and `2m + 6` of the top of a chain at most one
chord of an admissible family is attached. -/
theorem noTie_top (C : Chain) (hP : C.P.Simple)
    (hF : F ⊆ C.model.Adm) {c c' : Set Point} (hc : c ∈ F) (hc' : c' ∈ F)
    (hk : k = 6 ∨ k = 2 * C.m + 6) (hA : C.model.W.SideAttach c k 0)
    (hA' : C.model.W.SideAttach c' k 0) : c = c' := by
  by_contra hne
  have hM := walkAx_chainModel hP
  have hn := cm_n C
  have hm := C.one_le
  have hRt := C.top_snd_lt_radius
  obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW⟩ : ∃ ce cw, ce ∈ F ∧ cw ∈ F ∧
      C.model.W.SideAttach ce k 0 ∧ C.model.W.SideAttach cw k 0 ∧
      (∀ z ∈ ce, (C.model.W.sidePt k 0).1 ≤ z.1) ∧
      (∀ z ∈ cw, z.1 ≤ (C.model.W.sidePt k 0).1) := by
    rcases hM.tie_pair hF hc hc' hne hA hA' with ⟨h1⟩ | ⟨h1⟩
    all_goals grind
  obtain ⟨-, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := auto hM.tie_setup (hF hce) (hF hcw)
  rcases hk with rfl | rfl
  · have e2 : (6 + C.model.W.n - 1) % C.model.W.n = 5 := by
      rw [hn, show 6 + (2 * C.m + 7) - 1 = 5 + (2 * C.m + 7) by omega, Nat.add_mod_right]
      exact auto Nat.mod_eq_of_lt
    rw [show C.model.wb 6 = C.model.W.vtx 7 by
        rwd [WalkAx.wb_eq, hn, Nat.mod_eq_of_lt], e2, WalkAx.wa_eq, show C.model.W.vtx 7 = C.sideTour C.sideBeta 1 by
        rwd [cm_W, show 7 = 1 + 6 from rfl, C.sideWalk_vtx_tour], show C.model.W.vtx 5 = C.slitTop by exact C.sideWalk_vtx_five _, show C.model.W.vtx 6 = C.top by
        rwd [cm_W, show 6 = 0 + 6 from rfl, C.sideWalk_vtx_tour, C.sideTour_zero], slitTop_sub_top] at hsW
    have := ccw_up_right (by linarith) (sideTour_sub_top_snd _ _ _) hsW
    linarith
  · have e2 : ((2 * C.m + 6) + C.model.W.n - 1) % C.model.W.n = 2 * C.m + 5 := by
      rw [hn, show 2 * C.m + 6 + (2 * C.m + 7) - 1 = (2 * C.m + 5) + (2 * C.m + 7) by omega,
        Nat.add_mod_right]
      exact auto Nat.mod_eq_of_lt
    rw [show C.model.wb (2 * C.m + 6) = C.model.W.vtx 0 by
        rw [WalkAx.wb_eq, hn, show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self], e2, WalkAx.wa_eq, show C.model.W.vtx 0 = C.slitTop by exact C.sideWalk_vtx_zero _, show C.model.W.vtx (2 * C.m + 5) = C.sideTour C.sideBeta (2 * C.m - 1) by
        rwd [cm_W, show 2 * C.m + 5 = (2 * C.m - 1) + 6 by omega, C.sideWalk_vtx_tour], show C.model.W.vtx (2 * C.m + 6) = C.top by
        rw [cm_W, C.sideWalk_vtx_tour _ le_rfl, C.sideTour_two_m], slitTop_sub_top] at hsE
    have := ccw_up_left (by linarith) (sideTour_sub_top_snd _ _ _) hsE
    linarith

/-- The arithmetic of the positions of the shared vertex beyond the start. -/
theorem noTieV_arith (hm : m = m₁ + m₂) (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    (hb : b ≤ 2 * m) (hi : i ≤ 2 * m) (hj : Chazelle.Chain.sideE m ((b + i) % (2 * m)) = m₁)
    (hL : (if 2 * m - (m₁ + 2 * m - b) % (2 * m) < 2 * m₂ then 2 * m₂ + 7 else 2 * m₂) <
      (i + 6 + (2 * m + 7) - (6 + (m₁ + 2 * m - b) % (2 * m))) % (2 * m + 7)) :
    i = 0 ∨ i = 2 * m := by
  have hm0 : 0 < 2 * m := by omega
  have d1 := Nat.div_add_mod (b + i) (2 * m)
  have d2 := Nat.div_add_mod (m₁ + 2 * m - b) (2 * m)
  have l1 := Nat.mod_lt (b + i) hm0
  have l2 := Nat.mod_lt (m₁ + 2 * m - b) hm0
  set q1 := (b + i) / (2 * m)
  set r1 := (b + i) % (2 * m)
  set q2 := (m₁ + 2 * m - b) / (2 * m)
  set r2 := (m₁ + 2 * m - b) % (2 * m)
  have hq1 : q1 ≤ 2 := by
    by_contra hc; push Not at hc
    have : 2 * m * 3 ≤ 2 * m * q1 := Nat.mul_le_mul_left _ hc
    omega
  have hq2 : q2 ≤ 1 := by
    by_contra hc; push Not at hc
    have : 2 * m * 2 ≤ 2 * m * q2 := Nat.mul_le_mul_left _ hc
    omega
  have d3 := Nat.div_add_mod (i + 6 + (2 * m + 7) - (6 + r2)) (2 * m + 7)
  have l3 := Nat.mod_lt (i + 6 + (2 * m + 7) - (6 + r2)) (show 0 < 2 * m + 7 by omega)
  set q3 := (i + 6 + (2 * m + 7) - (6 + r2)) / (2 * m + 7)
  set r3 := (i + 6 + (2 * m + 7) - (6 + r2)) % (2 * m + 7)
  have hq3 : q3 ≤ 1 := by
    by_contra hc; push Not at hc
    have : (2 * m + 7) * 2 ≤ (2 * m + 7) * q3 := Nat.mul_le_mul_left _ hc
    omega
  unfold Chazelle.Chain.sideE at hj
  interval_cases q1 <;> interval_cases q2 <;> interval_cases q3 <;> split_ifs at hj hL <;> omega

variable {J : Merge.Junction}

/-- **No tie at a copy of the shared vertex beyond the start.** -/
theorem noTieV (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) :
    NoTieV J S₂ := by
  intro e he e' he' hne p t hA hA' hpt hL
  obtain ⟨rfl, i, hi, rfl, hidx⟩ := pos_eq_vertex J.whole hP J.whole.sideBeta hA.1 hA.2.1 hA.2.2.1 (by grind [Merge.Junction.whole])
    (hpt.trans J.whole_vertex_m₁.symm)
  have_hn_6
  rw [show J.oW (((i + 6 : ℕ)) + 0) = (dOf J.whole.model.W.n (gW J) (i + 6)) by rw [Merge.Junction.oW, off_key' (by unfold gW; omega) hA.1 le_rfl one_pos, add_zero], Lst, rL1_add_rL2] at hL
  have hL' : rlen J < dOf J.whole.model.W.n (gW J) (i + 6) := by exact_mod_cast hL
  have hcase : i = 0 ∨ i = 2 * J.whole.m := by
    have h2 := J.right.one_le
    have h1 := J.one_le_m₁
    unfold rlen dOf gW Chain.tpos at hL'
    rw [hn] at hL'
    exact auto noTieV_arith rfl h1 h2
      (bS_le J.whole)
  exact hne (auto noTie_top J.whole hP (F₂plus_subset J hS₂) he he' _ hA hA')
