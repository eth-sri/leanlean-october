module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepRamTie

/-!
# The sweep RAM (WP-D), part 2: labels near a position, and the event log

The sweep writes an **event log**: a list of keys of the `C₁` part of the walk of `C` with labels.
A query at a position `y` of the `C₁` part is answered with the label of the last entry at or
before `y`; what the answer lemmas need is that the regions faced just after and just before `y`
have no other label (`LabOK`, the first half of `Valid`):

* `LabOK`, `NearLab`: the labels of a region, of the regions faced near a position;
* `nearLab_gap`: after an event key with `AfterOK`, every later position up to the next cut
  (`nearLab_gap`) and the next cut key from before (`beforeLab_next`) have the label;
* `faces_near_after`, `faces_near_before`: a region faced just after/before a position is faced at
  non-cut positions arbitrarily close (so an interval of unlabelled positions, a bracket or a
  pocket, gives `NearLab` for every label: `nearLab_of_unlabelled`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

/-! ## Non-cut positions near a position -/

section Near

variable {F : Set (Set Point)} {p n g : ℕ} {t ε s : ℝ} {U : Set Point}

variable {M : Model}

/-- **A region faced just after a position is faced at nearby later non-cut positions.** -/
theorem faces_near_after (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (ht1 : t < 1)
    (hW : AfterFaces M p t U) (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s < ε ∧ t + s < 1 ∧ ¬ M.IsCut F (p + (t + s)) ∧ M.Faces p (t + s) U := by
  obtain ⟨δ, hδ, hW'⟩ := hW
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_not_cut_after hM hF hfin (p + t))
  have hδ₁' : 0 < δ₁ := hδ₁
  set s := min (min δ δ₁) (min ε (1 - t)) / 2 with hs
  have hm : 0 < min (min δ δ₁) (min ε (1 - t)) :=
    by grind
  have h1 := min_le_left (min δ δ₁) (min ε (1 - t))
  have h2 := min_le_right (min δ δ₁) (min ε (1 - t))
  have_h3_3
  have h5 := min_le_left ε (1 - t)
  have h6 := min_le_right ε (1 - t)
  refine ⟨s, by linarith, by linarith, by linarith, ?_, hW' s (by linarith) (by linarith)
    (by linarith)⟩
  have_hsub_2
  grind

section
variable (hg : g < n) (hp : p < n) (hs0 : 0 < s)
include hg hp hs0

/-- The offset of the position just before a walk vertex. -/
theorem off_before_vertex
    (hs1 : s < 1) (hpos : 0 < off n g (p + 0)) :
    off n g ((((p + n - 1) % n : ℕ)) + (1 - s)) = off n g (p + 0) - s := by
  have hpg : p ≠ g := by
    grind [off]
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · have e : (0 + n - 1) % n = n - 1 := by rw [auto Nat.mod_eq_of_lt]; omega
    rw [e]
    have hn1 : ((n - 1 : ℕ)) = (n : ℝ) - 1 := by rwd [Nat.cast_sub]; simp
    rw [hn1]
    unfold off
    have hg0 : (0 : ℝ) < g := by
      have : 0 < g := by omega
      exact_mod_cast this
    have hgn : (g : ℝ) + 1 ≤ n := by exact_mod_cast hg
    grind
  · rw [show (p + n - 1) % n = p - 1 by
        rwd [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt], show ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 by rwd [Nat.cast_sub]; simp]
    unfold off
    rcases lt_or_gt_of_ne hpg with h | h
    · have h' : (p : ℝ) + 1 ≤ g := by exact_mod_cast h
      grind
    · have h' : (g : ℝ) + 1 ≤ p := by exact_mod_cast h
      grind

/-- The offset of a position before `(p, t)` on the same edge. -/
theorem off_before_edge
    (hst : s < t) (ht1 : t < 1) :
    off n g (p + (t - s)) = off n g (p + t) - s := by
  have := off_add_small hg hp (t := t - s) (by linarith) hs0.le (by linarith)
  grind

end

/-- **A region faced just before a position is faced at nearby earlier non-cut positions**
(at positive offset). -/
theorem faces_near_before (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hg : g < M.W.n) (hp : p < M.W.n) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hpos : 0 < off M.W.n g (p + t))
    (hW : BeforeFaces M p t U) (hε : 0 < ε) :
    ∃ q u, q < M.W.n ∧ u ∈ Ioo 0 1 ∧ ¬ M.IsCut F (q + u) ∧
      M.Faces q u U ∧ off M.W.n g (p + t) - ε < off M.W.n g (q + u) ∧
      off M.W.n g (q + u) < off M.W.n g (p + t) := by
  obtain ⟨δ, hδ, hWp⟩ := hW
  rcases ht0.lt_or_eq with htp | rfl
  · obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (eventually_not_cut_before hM hF hfin (p + t))
    have hδ₁' : 0 < δ₁ := hδ₁
    set s := min (min δ δ₁) (min ε t) / 2 with hs
    have hm : 0 < min (min δ δ₁) (min ε t) := by grind
    have h1 := min_le_left (min δ δ₁) (min ε t)
    have h2 := min_le_right (min δ δ₁) (min ε t)
    have_h3_3
    have h5 := min_le_left ε t
    have hoff := off_before_edge hg hp (by grind) (show s < t by grind) ht1
    refine ⟨p, t - s, hp, by grind, ?_, by grind⟩
    have_hsub_2
    rw [Set.mem_ofPred_eq] at this
    rwa [add_sub_assoc] at this
  · -- at a walk vertex: the end of the previous edge
    set q := (p + M.W.n - 1) % M.W.n with hq
    have hqn : q < M.W.n := Nat.mod_lt _ (by omega)
    obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((eventually_not_cut_before hM hF hfin p).and
        (eventually_not_cut_before hM hF hfin M.W.n))
    set s := min (min δ δ₁) (min ε 1) / 2 with hs
    have hm : 0 < min (min δ δ₁) (min ε 1) := lt_min (lt_min hδ hδ₁) (lt_min hε one_pos)
    have h1 := min_le_left (min δ δ₁) (min ε 1)
    have h2 := min_le_right (min δ δ₁) (min ε 1)
    have_h3_3
    have h5 := min_le_left ε 1
    have hs1 : s < 1 := by grind
    have hoff := off_before_vertex hg hp (by linarith) hs1 (by omega)
    simp only [add_zero] at hoff hpos ⊢
    refine ⟨q, 1 - s, hqn, by grind, ?_, by grind⟩
    have hns := hsub ⟨by linarith, show s < δ₁ by linarith⟩
    rcases (show ∀ s : ℝ, q + (1 - s) = p - s ∨ q + (1 - s) = M.W.n - s by
        intro s
        rcases Nat.eq_zero_or_pos p with rfl | hp1
        · right
          rwd [hq, show (0 + M.W.n - 1) % M.W.n = M.W.n - 1 by
              rw [auto Nat.mod_eq_of_lt]; omega, Nat.cast_sub]; grind
        · left
          rwd [hq, show (p + M.W.n - 1) % M.W.n = p - 1 by
              rwd [show p + M.W.n - 1 = (p - 1) + M.W.n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt], Nat.cast_sub]; grind) s with h | h <;> rw [h]
    · exact hns.1
    · exact hns.2

end Near

section Machine

variable (J : Merge.Junction)
