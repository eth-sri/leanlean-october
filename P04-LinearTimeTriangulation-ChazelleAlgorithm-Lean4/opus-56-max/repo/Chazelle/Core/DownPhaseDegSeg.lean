module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Facts2TrapDeg

/-!
# Degree bound on host curves, part 1: segment obstacles with horizontal segments and ties

A generalisation of `SegObs` (`Chazelle.Core.Facts2Trap`) for the down phase (`HostFullDegSpec`):
the obstacle segments may be **horizontal**, and several vertices may share a height, at most `t`
at each height inside the box (`GoodH`).  The trapezoid of a domain point off the chords
(`SegObs.Trap`) still exists (`exists_trapH`), lies in the domain and contains the region of the
point (`Trap.region_subsetH`); an obstacle point of an open horizontal side is a vertex or a point
of a horizontal segment on that side (`Trap.top_sideH`, `Trap.bot_sideH`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace HSegObs

open SegObs

variable {s : Point × Point} {p q : Point} {y a : ℝ}

/-- **The hypotheses on the obstacle segments**, allowing horizontal segments and up to `t`
vertices per height. -/
structure GoodH (R : ℝ) (S : Set (Point × Point)) (t : ℕ) : Prop where
  fin : S.Finite
  le : ∀ s ∈ S, s.1.2 ≤ s.2.2
  inbox : ∀ s ∈ S, ∀ p ∈ seg s, |p.1| ≤ R ∧ |p.2| ≤ R
  sideL : ((-R, -R), (-R, R)) ∈ S
  sideR : ((R, -R), (R, R)) ∈ S
  cross : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ p ∈ seg s, p ∈ seg s' → IsVert S p
  tmany : ∀ y : ℝ, |y| < R → {v | IsVert S v ∧ v.2 = y}.ncard ≤ t

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}

/-! ## Horizontal segments -/

theorem mem_seg_flat (hf : s.1.2 = s.2.2) :
    p ∈ seg s ↔ p.2 = s.1.2 ∧ min s.1.1 s.2.1 ≤ p.1 ∧ p.1 ≤ max s.1.1 s.2.1 := by
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨by grind, ?_, ?_⟩
    · simp only
      rcases le_total s.1.1 s.2.1 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · simp only
      rcases le_total s.1.1 s.2.1 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  · rintro_h1
    by_cases he : s.1.1 = s.2.1
    · refine ⟨0, le_rfl, zero_le_one, point_ext ?_ ?_⟩
      all_goals grind
    · have hd : s.2.1 - s.1.1 ≠ 0 := by grind
      refine ⟨(p.1 - s.1.1) / (s.2.1 - s.1.1), ?_, ?_, point_ext ?_ ?_⟩
      · rcases lt_or_gt_of_ne he with h | h
        · rw [min_eq_left h.le] at h2
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left h.le] at h3
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne he with h | h
        · rw [max_eq_right h.le] at h3
          exact (div_le_one (by linarith)).2 (by linarith)
        · rw [min_eq_right h.le] at h2
          exact (div_le_one_of_neg (by linarith)).2 (by linarith)
      all_goals grind

section
variable (hS : GoodH R S t)
include hS

theorem isOpen_domH : IsOpen (dom R S) := by
  refine (Chain.isOpen_box R).sdiff ?_
  refine hS.fin.isClosed_biUnion fun s _ => Geometry.isClosed_segment _ _

theorem finite_vertsH : {v | IsVert S v}.Finite := by
  refine ((hS.fin.image Prod.fst).union (hS.fin.image Prod.snd)).subset ?_
  grind [IsVert]

theorem abs_xAt_leH (hs : s ∈ S) (hu : s.1.2 < s.2.2)
 (h1 : s.1.2 ≤ y) (h2 : y ≤ s.2.2) : |xAt s y| ≤ R :=
  (hS.inbox s hs _ (pt_mem_seg hu h1 h2)).1

/-! ## Horizontal hits -/

theorem exists_hit_eastH (hq : q ∈ dom R S) :
    ∃ b, q.1 < b ∧ ((b, q.2)) ∉ dom R S ∧
      ∀ x, q.1 ≤ x → x < b → ((x, q.2)) ∈ dom R S := by
  obtain ⟨s, hs, hin, hout⟩ := exists_first_exit (isOpen_domH hS) hq
    fun x hx => (abs_lt.1 (box_of_dom hx).1).2
  refine ⟨q.1 + s, by linarith, hout, fun x h1 h2 => ?_⟩
  simpa using hin (x - q.1) ⟨by linarith, by linarith⟩

theorem exists_hit_westH (hq : q ∈ dom R S) :
    ∃ a, a < q.1 ∧ ((a, q.2)) ∉ dom R S ∧
      ∀ x, a < x → x ≤ q.1 → ((x, q.2)) ∈ dom R S := by
  set D' := {p : Point | ((-p.1, p.2) : Point) ∈ dom R S} with hD'
  have hD'o : IsOpen D' := (isOpen_domH hS).preimage (by fun_prop)
  obtain_s_2
  simpa using this

theorem hit_mem_obsH (hq : q ∈ dom R S)
    (hnot : ((a, q.2)) ∉ dom R S)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2)) ∈ dom R S) :
    ((a, q.2)) ∈ obs S := by
  obtain ⟨hq1, hq2⟩ := box_of_dom hq
  by_cases hab : |a| < R
  · by_contra hobs
    exact hnot ⟨⟨hab, hq2⟩, hobs⟩
  · push Not at hab
    have hq1' := abs_lt.1 hq1
    have hq2' := abs_lt.1 hq2
    rcases le_abs'.1 hab with ha | ha
    · have haR : a = -R := by
        by_contra hne
        have := box_of_dom (hin (-R) (by rw [min_eq_left (by linarith)]; exact lt_of_le_of_ne ha hne) (by
          rw [max_eq_right (by linarith)]; linarith))
        grind
      have hR0 : 0 < R := by linarith
      refine seg_subset_obs hS.sideL ((mem_seg_iff (by grind)).2
        ⟨by grind, by grind, ?_⟩)
      grind [xAt]
    · have haR : a = R := by
        by_contra hne
        have := box_of_dom (auto hin R (by
          rw [min_eq_right (by linarith)]; linarith))
        grind
      have hR0 : 0 < R := by linarith
      refine seg_subset_obs hS.sideR ((mem_seg_iff (by grind)).2
        ⟨by grind, by grind, ?_⟩)
      grind [xAt]

/-- **A horizontal hit that is not a vertex lies in the open part of a non-horizontal
segment** (a horizontal segment on the line would be entered at a vertex first). -/
theorem hit_wall (hobs : ((a, q.2)) ∈ obs S)
    (hv : ¬ IsVert S ((a, q.2))) (haq : a ≠ q.1)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2)) ∈ dom R S) :
    ∃ s ∈ S, s.1.2 < q.2 ∧ q.2 < s.2.2 ∧ a = xAt s q.2 := by
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hobs
  rcases (hS.le s hs).lt_or_eq with hu | hf
  · obtain ⟨h1, h2, h3⟩ := (mem_seg_iff hu).1 hps
    refine ⟨s, hs, lt_of_le_of_ne h1 fun e => hv ⟨s, hs, Or.inl (eq_lo hu hps e.symm)⟩,
      lt_of_le_of_ne h2 fun e => hv ⟨s, hs, Or.inr (auto eq_hi)⟩, h3⟩
  · exfalso
    obtain ⟨hy⟩ := (mem_seg_flat hf).1 hps
    have hne1 : a ≠ s.1.1 := fun e => hv ⟨s, hs, by grind⟩
    have hne2 : a ≠ s.2.1 := fun e => hv ⟨s, hs, by grind⟩
    have hmin' : min s.1.1 s.2.1 < a := by grind
    have hmax' : a < max s.1.1 s.2.1 := by grind
    rcases lt_or_gt_of_ne haq with hlt | hgt
    · set x := min (max s.1.1 s.2.1) ((a + q.1) / 2) with hx
      exact (auto hin x).2 (seg_subset_obs hs (auto (mem_seg_flat hf).2))
    · set x := max (min s.1.1 s.2.1) ((a + q.1) / 2) with hx
      exact (auto hin x).2 (seg_subset_obs hs (auto (mem_seg_flat hf).2))
