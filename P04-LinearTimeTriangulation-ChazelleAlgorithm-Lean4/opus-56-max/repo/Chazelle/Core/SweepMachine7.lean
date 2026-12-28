module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine6

/-!
# The sweep (WP-D), part 23: the abstract machine, the points of `C₂` lie on the right stretch

* `top_left_of_box`: if the box of the walk of `C` lies inside the left stretch, the top of `C` is
  a vertex of `C₁` (so the top of `C₂` is not above the top of `C₁`).
* `left_pos_cases`: a position of the left stretch corresponds (left correspondence) to a tour
  position of the walk of `C₁`, unless the box of `C` lies inside the left stretch.
* `left_stretch_pt`: a point of `C₂` at a position of the left stretch is the shared vertex.
* `off_right_pt` (**the points of `C₂` other than the shared vertex are on the right stretch**):
  every position of the walk of `C` whose point is such a point has its offset in `(0, L)`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open WalkEmbed

namespace Sweep

section Machine

variable {d p : ℕ} {t : ℝ} {S₂ : Set (Set Point)}

variable (J : Merge.Junction)

/-- **The top of `C` lies in `C₁` when the box of `C` lies inside the left stretch.** -/
theorem top_left_of_box (h : 2 * J.whole.m - J.whole.tpos (J.m₁ + 2 * J.m₂) < 2 * J.m₁) :
    J.right.top.2 ≤ J.left.top.2 := by
  have_h1_5
  have hT := J.whole.topIdx_le
  rw [show J.left.top = J.whole.top by
      unfold Chain.top
      rw [left_topIdx_eq J (by
          simp only [Merge.Junction.whole_m] at hT h
          unfold Chain.tpos bS Chain.sideS at h
          simp only [Merge.Junction.whole_m] at h
          cases_hb
          · by_contra hc
            rw_auto
            omega
          · rw_auto
            omega)]
      rfl]
  exact J.right_top_le

/-- **The positions of the left stretch in the walk of `C₁`**: tour positions, unless the box of `C`
lies inside the left stretch. -/
theorem left_pos_cases (hd : d < lL1 J + lL2 J) :
    (∃ i, i < 2 * J.m₁ ∧
      (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n = i + 6) ∨
    2 * J.whole.m - J.whole.tpos (J.m₁ + 2 * J.m₂) < 2 * J.m₁ := by
  have hn₁ := cm_n J.left
  have hτ := tpos_lt J.left J.m₁
  have_hm1_2
  rw [hm1] at hτ hn₁
  unfold lL1 lL2 Merge.Junction.lδ dq at *
  by_cases hA : 2 * J.whole.m - J.whole.tpos (J.m₁ + 2 * J.m₂) < 2 * J.m₁
  · omega
  · left
    simp only [ite_eq_right hA] at hd ⊢
    rw [hn₁]
    by_cases hN : 2 * J.m₁ ≤ 2 * J.left.m - J.left.tpos J.m₁
    · simp only [ite_eq_left hN] at hd ⊢
      rw [hm1] at hN
      refine ⟨d, by omega, ?_⟩
      rw [show J.left.tpos J.m₁ = 0 by omega]
      split_ifs <;> (rw [auto Nat.mod_eq_of_lt]; ring)
    · simp only [ite_eq_right hN] at hd ⊢
      rw [hm1] at hN hd ⊢
      split_ifs with hdl
      · exact ⟨J.left.tpos J.m₁ + d, by omega, by rw [auto Nat.mod_eq_of_lt]; ring⟩
      · refine ⟨J.left.tpos J.m₁ + d - 2 * J.m₁, by omega, ?_⟩
        rwd [show 6 + J.left.tpos J.m₁ + (d + 7) = (J.left.tpos J.m₁ + d - 2 * J.m₁ + 6) +
          (2 * J.m₁ + 7) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

section
variable (hP : J.P.Simple)
include hP

/-- **A point of `C₂` at a position of the left stretch is the shared vertex.** -/
theorem left_stretch_pt
    (hd : d < lL1 J + lL2 J) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : J.whole.model.W.sidePt
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t ∈ J.right.set) :
    J.whole.model.W.sidePt
      ((6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n) t = J.shared := by
  have_hC_5
  have hleft : ∀ y, y ∈ J.left.set → y ∈ J.right.set → y = J.shared := by
    intro y h1 h2
    have := auto (Set.ext_iff.1 (J.left_inter_right hP) y).1
    grind
  rw [hC.sidePt_eq hd t] at hx ⊢
  set q := (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d) % J.left.model.W.n with hq
  have hqn : q < J.left.model.W.n := Nat.mod_lt _ hC.n₂_pos
  -- a tour position gives a point of `C₁`
  have htour : ∀ i, i ≤ 2 * J.left.m → (i = 2 * J.left.m → t = 0) → q = i + 6 →
      J.left.model.W.sidePt q t = J.shared := by
    intro i hi hit hqi
    rw [hqi] at hx ⊢
    exact hleft _ (auto J.left.sideWalk_tour_pt_mem J.left.sideBeta) hx
  rcases left_pos_cases J hd with ⟨i, hi, hqi⟩ | hA
  · exact htour i (by grind [Merge.Junction.left]) (fun h => by
      grind [Merge.Junction.left]) hqi
  · -- the box of `C` in the left stretch: points of the box block of `C₁` are not on `C₂`
    have htop := top_left_of_box J hA
    rw [cm_W] at hx hqn
    have hb := J.right.abs_le_coordBound_of_mem_set hx
    have hR : J.right.P.coordBound < J.left.radius := by
      grind [Merge.Junction.right, Merge.Junction.left, Chain.radius]
    have htopR := J.left.top_snd_lt_radius
    have hx2 := J.right.snd_le_top_of_mem_set hx
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := J.left.sidePt_box J.left.sideBeta t
    rcases J.left.sideWalk_pos_cases J.left.sideBeta hqn ht0 with (hp5 | ⟨hq6, htp⟩) | ⟨i⟩
    · exfalso
      have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hq' with hq' | hq' | hq' | hq' | hq' | hq' <;> rw [hq'] at hx hb hx2
      · grind
      · grind
      · grind
      · grind
      · grind
      · -- down the slit of `C₁`: the point is the top of `C₁`
        rw [h5] at hx hx2 hb
        have ht1' : t ≤ 1 := ht1.le
        have hy : J.left.top.2 + (1 - t) * (J.left.radius - J.left.top.2) ≤ J.right.top.2 := by
          nlinarith
        have : 0 < (1 - t) * (J.left.radius - J.left.top.2) := mul_pos (by linarith) (by linarith)
        linarith
    · exfalso
      rw [hq6, h6] at hx hb hx2
      have hpos : 0 < t * (J.left.radius - J.left.top.2) := mul_pos htp (by linarith)
      linarith
    grind

/-- **The points of `C₂` other than the shared vertex are on the right stretch**: every position of
the walk of `C` whose point is such a point has its offset in `(0, L)`. -/
theorem off_right_pt_of_vnt
    (hv : VNotTop J) (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hx : J.whole.model.W.sidePt p t ∈ J.right.set)
    (hxv : J.whole.model.W.sidePt p t ≠ J.shared) :
    0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ)) := by
  have_hC_5
  have hCr := auto corr_right0 J
  set n := J.whole.model.W.n with hndef
  set gL := 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) with hgL
  set g := 6 + J.whole.tpos J.m₁ with hg
  have hsum := rlen_add_llen J hv
  have hrl := rL1_add_rL2 J
  have hll := lL1_add_lL2 J
  obtain ⟨hpd, -⟩ := auto hC.decomp
  set d := dOf n gL p with hd
  have hdn : d < n := auto dOf_lt
  by_cases hdl : d < llen J
  · exfalso
    apply hxv
    rw [← hpd] at hx ⊢
    exact auto left_stretch_pt J
  · -- the position is in the right stretch
    have e : p = (g + (d - llen J)) % n := by
      rw [← hpd, hgL, ← base_left J hv, Nat.mod_add_mod, ← hg, show g + rlen J + d = (g + (d - llen J)) + n by omega, Nat.add_mod_right]
    rw [show off n g (p + t) = ((d - llen J : ℕ)) + t by
        rw [e]
        exact auto off_key hCr.hg, hrl]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (d - llen J) with h0 | h0
      · rcases ht0.lt_or_eq with htp | htp
        · grind
        · exfalso
          apply hxv
          rw [e, h0, ← htp, add_zero]
          have := auto sidePt_off_zero J hP hS₂ hS₂f (p := g % n) _ le_rfl
            one_pos (by
              rw [show ((g % n : ℕ)) + 0 = ((((g + 0) % n : ℕ)) : ℝ) + 0 by simp, auto off_key hCr.hg]; simp)
          omega
      · have : 1 ≤ ((d - llen J : ℕ) : ℝ) := by exact_mod_cast h0
        linarith
    · have : ((d - llen J : ℕ)) + 1 ≤ (rlen J : ℝ) := by exact_mod_cast (by omega)
      linarith

/-- **The points of `C₂` other than the shared vertex are on the right stretch** (general form;
when the shared vertex is the top of `C`, the box block of `C` lies between the two stretches and
carries no point of `C₂`). -/
theorem off_right_pt
    (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hx : J.whole.model.W.sidePt p t ∈ J.right.set)
    (hxv : J.whole.model.W.sidePt p t ≠ J.shared) :
    0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ)) := by
  by_cases hv : VNotTop J
  · grind [off_right_pt_of_vnt]
  have hn := cm_n J.whole
  have_hm
  have hτ := tpos_lt J.whole J.m₁
  have h1 := J.one_le_m₁
  unfold VNotTop at hv
  have hT2' : J.whole.tpos (J.m₁ + 2 * J.m₂) = 2 * J.m₂ ∨
      J.whole.tpos (J.m₁ + 2 * J.m₂) = 0 := by
    rw [tpos_second J]
    rcases (show J.whole.tpos J.m₁ = 0 ∨ J.whole.tpos J.m₁ + 2 * J.m₂ = 2 * J.whole.m by omega)
      with h | h
    · left; rwd [h, zero_add, Nat.mod_eq_of_lt]
    · right; rw [h, Nat.mod_self]
  have hll : lL1 J + lL2 J = 2 * J.m₁ := by
    rw [lL1_add_lL2]; grind [llen]
  -- no box position carries a point of the chain
  have hbox : ¬ (p ≤ 5 ∨ (p = 2 * J.whole.m + 6 ∧ 0 < t)) := fun hb =>
    (auto J.whole.sideWalk_box_pt J.whole.sideBeta).1 (J.right_set_subset hx)
  have hv0 : J.whole.model.W.vtx (6 + J.whole.tpos J.m₁) = J.shared := by
    have := auto walk_tour J.whole J.m₁ 0
    rw [add_zero, auto Nat.mod_eq_of_lt, tourV_right J (Nat.zero_le _), tourV_right_zero] at this
    omega
  have htop6 : J.whole.model.W.vtx 6 = J.whole.model.W.vtx (2 * J.whole.m + 6) := by
    rw [cm_W, J.whole.sideWalk_vtx_six, J.whole.sideWalk_vtx_tour _ le_rfl,
      J.whole.sideTour_two_m]
  -- the left stretch carries no point of `C₂` but the shared vertex
  have hleft : ∀ d, d < 2 * J.m₁ →
      p = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d) % J.whole.model.W.n → False := by
    intro d hd hpd
    apply hxv
    rw [hpd] at hx ⊢
    exact auto left_stretch_pt J
  -- the right stretch
  have hright : ∀ d, d < 2 * J.m₂ → p = (6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n →
      0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ)) := by
    intro d hd hpd
    rwd [hpd, off_key, show J.rL1 + J.rL2 = 2 * J.m₂ by
        grind [Merge.Junction.rL1, Merge.Junction.rL2]]
    have hd' : d + 1 ≤ ((2 * J.m₂ : ℕ) : ℝ) := by exact_mod_cast hd
    refine ⟨?_, by linarith⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdp
    · rcases ht0.lt_or_eq with htp | htp
      · grind
      · exfalso; apply hxv
        rw [hpd, ← htp, Chazelle.Chain.sidePt_zero, add_zero, auto Nat.mod_eq_of_lt]
        omega
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hdp
      linarith
  rcases (show J.whole.tpos J.m₁ = 0 ∨ J.whole.tpos J.m₁ + 2 * J.m₂ = 2 * J.whole.m by omega)
    with hA | hB
  · -- the right stretch starts at the walk vertex `6`, the box block follows the left stretch
    rcases (show p = 2 * J.whole.m + 6 ∨ p < 2 * J.whole.m + 6 by omega) with hpe | hpe
    · grind [Polygon.sidePt, Polygon.vtx, off]
    · by_cases hi : p - 6 < 2 * J.m₂
      · exact hright (p - 6) hi (by rw [hA, auto Nat.mod_eq_of_lt]; omega)
      · exact (auto hleft (p - 6 - 2 * J.m₂) _
          (by rw [show J.whole.tpos (J.m₁ + 2 * J.m₂) = 2 * J.m₂ by
                  rwd [tpos_second J, hA, zero_add, Nat.mod_eq_of_lt], auto Nat.mod_eq_of_lt]; omega)).elim
  · -- the left stretch starts at the walk vertex `6`, the box block follows the right stretch
    rcases (show p = 2 * J.whole.m + 6 ∨ p < 2 * J.whole.m + 6 by omega) with hpe | hpe
    · exfalso
      apply hxv
      have := auto walk_tour J.whole J.m₁ (2 * J.m₂)
      rwd [tourV_right J le_rfl, tourV_right_end,
        Nat.mod_eq_of_lt] at this
      rw [hpe, show t = 0 by
          grind, Chazelle.Chain.sidePt_zero, ← this]
      grind
    · by_cases hi : J.whole.tpos J.m₁ ≤ p - 6
      · exact auto hright (p - 6 - J.whole.tpos J.m₁) _
          (by rw [auto Nat.mod_eq_of_lt]; omega)
      · exact (auto hleft (p - 6) _ (by rw [show J.whole.tpos (J.m₁ + 2 * J.m₂) = 0 by
                                                rw [tpos_second J, hB, Nat.mod_self], auto Nat.mod_eq_of_lt]; omega)).elim
