module

public import Chazelle.Core.FactsChain

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace SegObs

noncomputable def xAt (s : Point × Point) (y : ℝ) : ℝ :=
  s.1.1 + (y - s.1.2) / (s.2.2 - s.1.2) * (s.2.1 - s.1.1)

def seg (s : Point × Point) : Set Point := Chazelle.segment s.1 s.2
def obs (S : Set (Point × Point)) : Set Point := ⋃ s ∈ S, seg s
def dom (R : ℝ) (S : Set (Point × Point)) : Set Point := box R \ obs S
def IsVert (S : Set (Point × Point)) (v : Point) : Prop := ∃ s ∈ S, v = s.1 ∨ v = s.2

structure Good (R : ℝ) (S : Set (Point × Point)) : Prop where
  fin : S.Finite
  up : ∀ s ∈ S, s.1.2 < s.2.2
  inbox : ∀ s ∈ S, ∀ p ∈ seg s, |p.1| ≤ R ∧ |p.2| ≤ R
  sideL : ((-R, -R), (-R, R)) ∈ S
  sideR : ((R, -R), (R, R)) ∈ S
  cross : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ p ∈ seg s, p ∈ seg s' → IsVert S p
  distinct : ∀ v w, IsVert S v → IsVert S w → |v.2| < R → v.2 = w.2 → v = w

def FullAt (R : ℝ) (S : Set (Point × Point)) (G : Set (Set Point)) : Prop :=
  ∀ v, IsVert S v → |v.2| < R → ∀ z ∈ dom R S, z.2 = v.2 →
    (∀ x, min v.1 z.1 < x → x < max v.1 z.1 → ((x, v.2) : Point) ∈ dom R S) → z ∈ ⋃₀ G

end SegObs

namespace HSegObs

open SegObs

structure GoodH (R : ℝ) (S : Set (Point × Point)) (t : ℕ) : Prop where
  fin : S.Finite
  le : ∀ s ∈ S, s.1.2 ≤ s.2.2
  inbox : ∀ s ∈ S, ∀ p ∈ seg s, |p.1| ≤ R ∧ |p.2| ≤ R
  sideL : ((-R, -R), (-R, R)) ∈ S
  sideR : ((R, -R), (R, R)) ∈ S
  cross : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ∀ p ∈ seg s, p ∈ seg s' → IsVert S p
  tmany : ∀ y : ℝ, |y| < R → {v | IsVert S v ∧ v.2 = y}.ncard ≤ t

end HSegObs

namespace SegObs

open HSegObs

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}

theorem Good.toGoodH (hS : Good R S) : GoodH R S 1 where
  fin := hS.fin
  le s hs := (hS.up s hs).le
  inbox := hS.inbox
  sideL := hS.sideL
  sideR := hS.sideR
  cross := hS.cross
  tmany y hy := by
    by_cases hne : {v | IsVert S v ∧ v.2 = y}.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hsub : {v | IsVert S v ∧ v.2 = y} ⊆ {v₀} := fun v hv =>
        hS.distinct v v₀ hv.1 hv₀.1 (hv.2.symm ▸ hy) (hv.2.trans hv₀.2.symm)
      exact (ncard_le_ncard hsub (finite_singleton v₀)).trans (by simp)
    · simp [Set.not_nonempty_iff_eq_empty.1 hne]

theorem mem_seg_iff {s : Point × Point} (hs : s.1.2 < s.2.2) {p : Point} :
    p ∈ seg s ↔ s.1.2 ≤ p.2 ∧ p.2 ≤ s.2.2 ∧ p.1 = xAt s p.2 := by
  have hd := sub_pos.2 hs
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨by simp; nlinarith, by simp; nlinarith, ?_⟩
    simp only [xAt]; field_simp; ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(p.2 - s.1.2) / (s.2.2 - s.1.2), div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith), point_ext ?_ ?_⟩
    · rw [h3]; simp only [xAt]
    · simp only; field_simp; ring

theorem mem_seg_flat {s : Point × Point} (hf : s.1.2 = s.2.2) {p : Point} :
    p ∈ seg s ↔ p.2 = s.1.2 ∧ min s.1.1 s.2.1 ≤ p.1 ∧ p.1 ≤ max s.1.1 s.2.1 := by
  constructor
  · rintro ⟨u, hu0, hu1, rfl⟩
    refine ⟨by simp [← hf], ?_, ?_⟩
    · rcases le_total s.1.1 s.2.1 with h | h
      · simp [min_eq_left h]; nlinarith
      · simp [min_eq_right h]; nlinarith
    · rcases le_total s.1.1 s.2.1 with h | h
      · simp [max_eq_right h]; nlinarith
      · simp [max_eq_left h]; nlinarith
  · rintro ⟨h1, h2, h3⟩
    by_cases he : s.1.1 = s.2.1
    · refine ⟨0, le_rfl, zero_le_one, point_ext ?_ ?_⟩
      · simp; rw [he] at h2 h3; simp at h2 h3; linarith
      · simp [h1]
    · have hd : s.2.1 - s.1.1 ≠ 0 := sub_ne_zero.2 (Ne.symm he)
      refine ⟨(p.1 - s.1.1) / (s.2.1 - s.1.1), ?_, ?_, point_ext (by simp only; field_simp; ring) (by simp [h1, hf])⟩
      · rcases lt_or_gt_of_ne he with h | h
        · rw [min_eq_left h.le] at h2; exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left h.le] at h3; exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne he with h | h
        · rw [max_eq_right h.le] at h3; exact (div_le_one (by linarith)).2 (by linarith)
        · rw [min_eq_right h.le] at h2; exact (div_le_one_of_neg (by linarith)).2 (by linarith)

theorem xAt_lo (s : Point × Point) : xAt s s.1.2 = s.1.1 := by simp [xAt]

theorem xAt_hi {s : Point × Point} (hs : s.1.2 < s.2.2) : xAt s s.2.2 = s.2.1 := by
  simp [xAt, div_self (sub_pos.2 hs).ne']

theorem continuous_xAt (s : Point × Point) : Continuous (xAt s) := by unfold xAt; fun_prop

theorem lo_mem_seg (s : Point × Point) : s.1 ∈ seg s := Geometry.left_mem_segment _ _
theorem hi_mem_seg (s : Point × Point) : s.2 ∈ seg s := Geometry.right_mem_segment _ _

theorem pt_mem_seg {s : Point × Point} (hs : s.1.2 < s.2.2) {y : ℝ} (h1 : s.1.2 ≤ y)
    (h2 : y ≤ s.2.2) : ((xAt s y, y) : Point) ∈ seg s :=
  (mem_seg_iff hs).2 ⟨h1, h2, rfl⟩

theorem eq_lo {s : Point × Point} (hs : s.1.2 < s.2.2) {p : Point} (hp : p ∈ seg s)
    (h : p.2 = s.1.2) : p = s.1 :=
  point_ext (by rw [((mem_seg_iff hs).1 hp).2.2, h, xAt_lo]) h

theorem eq_hi {s : Point × Point} (hs : s.1.2 < s.2.2) {p : Point} (hp : p ∈ seg s)
    (h : p.2 = s.2.2) : p = s.2 :=
  point_ext (by rw [((mem_seg_iff hs).1 hp).2.2, h, xAt_hi hs]) h

theorem seg_subset_obs {s : Point × Point} (hs : s ∈ S) : seg s ⊆ obs S :=
  fun _ hp => mem_biUnion hs hp

theorem vert_mem_obs {v : Point} (hv : IsVert S v) : v ∈ obs S := by
  obtain ⟨s, hs, rfl | rfl⟩ := hv
  · exact seg_subset_obs hs (lo_mem_seg s)
  · exact seg_subset_obs hs (hi_mem_seg s)

theorem box_of_dom {p : Point} (hp : p ∈ dom R S) : |p.1| < R ∧ |p.2| < R := hp.1

theorem isOpen_domH (hS : GoodH R S t) : IsOpen (dom R S) :=
  (Chain.isOpen_box R).sdiff (hS.fin.isClosed_biUnion fun _ _ => Geometry.isClosed_segment _ _)

theorem finite_vertsH (hS : GoodH R S t) : {v | IsVert S v}.Finite :=
  ((hS.fin.image Prod.fst).union (hS.fin.image Prod.snd)).subset fun _ ⟨s, hs, h⟩ => by grind

theorem finite_verts (hS : Good R S) : {v | IsVert S v}.Finite := finite_vertsH hS.toGoodH

theorem abs_xAt_leH (hS : GoodH R S t) {s : Point × Point} (hs : s ∈ S) (hu : s.1.2 < s.2.2)
    {y : ℝ} (h1 : s.1.2 ≤ y) (h2 : y ≤ s.2.2) : |xAt s y| ≤ R :=
  (hS.inbox s hs _ (pt_mem_seg hu h1 h2)).1

theorem exists_hit_eastH (hS : GoodH R S t) {q : Point} (hq : q ∈ dom R S) :
    ∃ b, q.1 < b ∧ ((b, q.2) : Point) ∉ dom R S ∧
      ∀ x, q.1 ≤ x → x < b → ((x, q.2) : Point) ∈ dom R S := by
  obtain ⟨s, hs, hin, hout⟩ := exists_first_exit (isOpen_domH hS) hq (R := R)
    (fun x hx => (abs_lt.1 (box_of_dom hx).1).2)
  refine ⟨q.1 + s, by linarith, hout, fun x h1 h2 => ?_⟩
  simpa using hin (x - q.1) ⟨by linarith, by linarith⟩

theorem exists_hit_westH (hS : GoodH R S t) {q : Point} (hq : q ∈ dom R S) :
    ∃ a, a < q.1 ∧ ((a, q.2) : Point) ∉ dom R S ∧
      ∀ x, a < x → x ≤ q.1 → ((x, q.2) : Point) ∈ dom R S := by
  set D' := {p : Point | ((-p.1, p.2) : Point) ∈ dom R S}
  obtain ⟨s, hs, hin, hout⟩ := exists_first_exit ((isOpen_domH hS).preimage (by fun_prop))
    (show ((-q.1, q.2) : Point) ∈ D' by simpa [D'] using hq) (R := R)
    (fun x hx => by have := (abs_lt.1 (box_of_dom hx).1).1; simp at this; linarith)
  refine ⟨q.1 - s, by linarith, by simpa [D', sub_eq_add_neg, add_comm] using hout, fun x h1 h2 => ?_⟩
  have := hin (q.1 - x) ⟨by linarith, by linarith⟩
  simp_all

theorem hit_mem_obsH (hS : GoodH R S t) {q : Point} (hq : q ∈ dom R S) {a : ℝ}
    (hnot : ((a, q.2) : Point) ∉ dom R S)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2) : Point) ∈ dom R S) :
    ((a, q.2) : Point) ∈ obs S := by
  obtain ⟨hq1, hq2⟩ := box_of_dom hq
  by_cases hab : |a| < R
  · by_contra hobs; exact hnot ⟨⟨hab, hq2⟩, hobs⟩
  · push Not at hab
    have hq1' := abs_lt.1 hq1; have hq2' := abs_lt.1 hq2
    rcases le_abs'.1 hab with ha | ha
    · have haR : a = -R := by
        by_contra hne
        have := box_of_dom (hin (-R) (by rw [min_eq_left (by linarith)]; exact lt_of_le_of_ne ha hne)
          (by rw [max_eq_right (by linarith)]; linarith))
        simp [abs_neg] at this; exact lt_irrefl _ (this.1.trans_le (le_abs_self R))
      refine seg_subset_obs hS.sideL ((mem_seg_iff (by simp; linarith)).2
        ⟨by simp; linarith, by simp; linarith, by simp [xAt, haR]⟩)
    · have haR : a = R := by
        by_contra hne
        have := box_of_dom (hin R (by rw [min_eq_right (by linarith)]; linarith)
          (by rw [max_eq_left (by linarith)]; exact lt_of_le_of_ne ha (Ne.symm hne)))
        exact lt_irrefl _ (this.1.trans_le (le_abs_self R))
      refine seg_subset_obs hS.sideR ((mem_seg_iff (by simp; linarith)).2
        ⟨by simp; linarith, by simp; linarith, by simp [xAt, haR]⟩)

theorem hit_not_vert {G : Set (Set Point)} (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G) {a : ℝ}
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2) : Point) ∈ dom R S) :
    ¬ IsVert S ((a, q.2) : Point) :=
  fun hv => hqG (hfull _ hv (box_of_dom hq).2 q hq rfl hin)

theorem hit_wall (hS : GoodH R S t) {q : Point} {a : ℝ} (hobs : ((a, q.2) : Point) ∈ obs S)
    (hv : ¬ IsVert S ((a, q.2) : Point)) (haq : a ≠ q.1)
    (hin : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2) : Point) ∈ dom R S) :
    ∃ s ∈ S, s.1.2 < q.2 ∧ q.2 < s.2.2 ∧ a = xAt s q.2 := by
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hobs
  rcases (hS.le s hs).lt_or_eq with hu | hf
  · obtain ⟨h1, h2, h3⟩ := (mem_seg_iff hu).1 hps
    refine ⟨s, hs, lt_of_le_of_ne h1 fun e => hv ⟨s, hs, Or.inl (eq_lo hu hps e.symm)⟩,
      lt_of_le_of_ne h2 fun e => hv ⟨s, hs, Or.inr (eq_hi hu hps e)⟩, h3⟩
  · exfalso
    obtain ⟨hy, hmin, hmax⟩ := (mem_seg_flat hf).1 hps
    have hne1 : a ≠ s.1.1 := fun e => hv ⟨s, hs, Or.inl (point_ext e hy)⟩
    have hne2 : a ≠ s.2.1 := fun e => hv ⟨s, hs, Or.inr (point_ext e (hy.trans hf))⟩
    have hmin' : min s.1.1 s.2.1 < a := lt_of_le_of_ne hmin fun e => by
      rcases min_choice s.1.1 s.2.1 with h | h <;> rw [h] at e <;> [exact hne1 e.symm; exact hne2 e.symm]
    have hmax' : a < max s.1.1 s.2.1 := lt_of_le_of_ne hmax fun e => by
      rcases max_choice s.1.1 s.2.1 with h | h <;> rw [h] at e <;> [exact hne1 e; exact hne2 e]
    rcases lt_or_gt_of_ne haq with hlt | hgt
    · set x := min (max s.1.1 s.2.1) ((a + q.1) / 2)
      have hxD := hin x (by rw [min_eq_left hlt.le]; exact lt_min hmax' (by linarith))
        (by rw [max_eq_right hlt.le]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
      exact hxD.2 (seg_subset_obs hs ((mem_seg_flat hf).2 ⟨hy, by have := lt_min hmax' (by linarith : a < (a + q.1) / 2); linarith, min_le_left _ _⟩))
    · set x := max (min s.1.1 s.2.1) ((a + q.1) / 2)
      have hxD := hin x (by rw [min_eq_right hgt.le]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _))
        (by rw [max_eq_left hgt.le]; exact max_lt hmin' (by linarith))
      exact hxD.2 (seg_subset_obs hs ((mem_seg_flat hf).2 ⟨hy, le_max_left _ _, by have := max_lt hmin' (by linarith : (a + q.1) / 2 < a); linarith⟩))

structure Trap (R : ℝ) (S : Set (Point × Point)) (q : Point) (sL sR : Point × Point)
    (y₁ y₂ : ℝ) : Prop where
  hL : sL ∈ S
  hR : sR ∈ S
  lt_q : xAt sL q.2 < q.1
  q_lt : q.1 < xAt sR q.2
  hseg : ∀ x, xAt sL q.2 < x → x < xAt sR q.2 → ((x, q.2) : Point) ∈ dom R S
  bot_lt : y₁ < q.2
  lt_top : q.2 < y₂
  botL : sL.1.2 ≤ y₁
  botR : sR.1.2 ≤ y₁
  topL : y₂ ≤ sL.2.2
  topR : y₂ ≤ sR.2.2
  no_vertex : ∀ v, IsVert S v → y₁ < v.2 → v.2 < y₂ → xAt sL v.2 ≤ v.1 → v.1 ≤ xAt sR v.2 → False
  top_vertex : ∃ v, IsVert S v ∧ v.2 = y₂ ∧
    (xAt sL y₂ ≤ xAt sR y₂ → xAt sL y₂ ≤ v.1 ∧ v.1 ≤ xAt sR y₂)
  bot_vertex : ∃ v, IsVert S v ∧ v.2 = y₁ ∧
    (xAt sL y₁ ≤ xAt sR y₁ → xAt sL y₁ ≤ v.1 ∧ v.1 ≤ xAt sR y₁)

theorem exists_trapH (hS : GoodH R S t) {G : Set (Set Point)} (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G) : ∃ sL sR y₁ y₂, Trap R S q sL sR y₁ y₂ := by
  obtain ⟨a, ha, hanot, hain⟩ := exists_hit_westH hS hq
  obtain ⟨b, hb, hbnot, hbin⟩ := exists_hit_eastH hS hq
  have hina : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2) : Point) ∈ dom R S := by grind
  have hinb : ∀ x, min b q.1 < x → x < max b q.1 → ((x, q.2) : Point) ∈ dom R S := by grind
  obtain ⟨sL, hsL, hL1, hL2, hLx⟩ := hit_wall hS (hit_mem_obsH hS hq hanot hina)
    (hit_not_vert hfull hq hqG hina) ha.ne hina
  obtain ⟨sR, hsR, hR1, hR2, hRx⟩ := hit_wall hS (hit_mem_obsH hS hq hbnot hinb)
    (hit_not_vert hfull hq hqG hinb) hb.ne' hinb
  have hseg : ∀ x, a < x → x < b → ((x, q.2) : Point) ∈ dom R S := by grind
  have hnoq : ∀ v, IsVert S v → v.2 = q.2 → a ≤ v.1 → v.1 ≤ b → False := by
    intro v hv hvq h1 h2
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · have := hseg v.1 h1 h2
        rw [show ((v.1, q.2) : Point) = v from point_ext rfl hvq.symm] at this
        exact this.2 (vert_mem_obs hv)
      · exact hit_not_vert hfull hq hqG hinb (by rw [show ((b, q.2) : Point) = v from point_ext h2.symm hvq.symm]; exact hv)
    · exact hit_not_vert hfull hq hqG hina (by rw [show ((a, q.2) : Point) = v from point_ext h1 hvq.symm]; exact hv)
  have hV := finite_vertsH hS
  have hup := hL1.trans hL2; have hupR := hR1.trans hR2
  set C₂ : Set ℝ := {y | ∃ v, IsVert S v ∧ v.2 = y ∧ q.2 < y ∧ xAt sL y ≤ v.1 ∧ v.1 ≤ xAt sR y} ∪ {sL.2.2, sR.2.2}
  have hC₂f : C₂.Finite := ((hV.image Prod.snd).subset (by rintro _ ⟨v, hv, rfl, -⟩; exact ⟨v, hv, rfl⟩)).union ((finite_singleton _).insert _)
  obtain ⟨y₂, hy₂C, hmin⟩ := Set.exists_min_image C₂ id hC₂f ⟨sL.2.2, Or.inr (Or.inl rfl)⟩
  set C₁ : Set ℝ := {y | ∃ v, IsVert S v ∧ v.2 = y ∧ y < q.2 ∧ xAt sL y ≤ v.1 ∧ v.1 ≤ xAt sR y} ∪ {sL.1.2, sR.1.2}
  have hC₁f : C₁.Finite := ((hV.image Prod.snd).subset (by rintro _ ⟨v, hv, rfl, -⟩; exact ⟨v, hv, rfl⟩)).union ((finite_singleton _).insert _)
  obtain ⟨y₁, hy₁C, hmax⟩ := Set.exists_max_image C₁ id hC₁f ⟨sL.1.2, Or.inr (Or.inl rfl)⟩
  refine ⟨sL, sR, y₁, y₂, ⟨hsL, hsR, by rwa [← hLx], by rwa [← hRx], by rw [← hLx, ← hRx]; exact hseg,
    ?_, ?_, hmax _ (Or.inr (Or.inl rfl)), hmax _ (Or.inr (Or.inr rfl)),
    hmin _ (Or.inr (Or.inl rfl)), hmin _ (Or.inr (Or.inr rfl)), ?_, ?_, ?_⟩⟩
  · rcases hy₁C with ⟨_, _, _, h, _⟩ | h
    · exact h
    · simp at h; rcases h with rfl | rfl <;> assumption
  · rcases hy₂C with ⟨_, _, _, h, _⟩ | h
    · exact h
    · simp at h; rcases h with rfl | rfl <;> assumption
  · intro v hv h1 h2 h3 h4
    rcases lt_trichotomy v.2 q.2 with hlt | heq | hgt
    · have := hmax _ (Or.inl ⟨v, hv, rfl, hlt, h3, h4⟩); simp at this; linarith
    · rw [heq, ← hLx] at h3; rw [heq, ← hRx] at h4; exact hnoq v hv heq h3 h4
    · have := hmin _ (Or.inl ⟨v, hv, rfl, hgt, h3, h4⟩); simp at this; linarith
  · rcases hy₂C with ⟨v, hv, hvy, -, h3, h4⟩ | h
    · exact ⟨v, hv, hvy, fun _ => ⟨hvy ▸ h3, hvy ▸ h4⟩⟩
    · simp at h; rcases h with rfl | rfl
      · exact ⟨sL.2, ⟨sL, hsL, Or.inr rfl⟩, rfl, fun hle => ⟨by rw [xAt_hi hup], by rw [← xAt_hi hup]; exact hle⟩⟩
      · exact ⟨sR.2, ⟨sR, hsR, Or.inr rfl⟩, rfl, fun hle => ⟨by rw [← xAt_hi hupR]; exact hle, by rw [xAt_hi hupR]⟩⟩
  · rcases hy₁C with ⟨v, hv, hvy, -, h3, h4⟩ | h
    · exact ⟨v, hv, hvy, fun _ => ⟨hvy ▸ h3, hvy ▸ h4⟩⟩
    · simp at h; rcases h with rfl | rfl
      · exact ⟨sL.1, ⟨sL, hsL, Or.inl rfl⟩, rfl, fun hle => ⟨by rw [xAt_lo], by rw [← xAt_lo sL]; exact hle⟩⟩
      · exact ⟨sR.1, ⟨sR, hsR, Or.inl rfl⟩, rfl, fun hle => ⟨by rw [← xAt_lo sR]; exact hle, by rw [xAt_lo]⟩⟩

theorem exists_trap (hS : Good R S) {G : Set (Set Point)} (hfull : FullAt R S G) {q : Point}
    (hq : q ∈ dom R S) (hqG : q ∉ ⋃₀ G) : ∃ sL sR y₁ y₂, Trap R S q sL sR y₁ y₂ :=
  exists_trapH hS.toGoodH hfull hq hqG

def tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Set Point :=
  {p | y₁ < p.2 ∧ p.2 < y₂ ∧ xAt sL p.2 < p.1 ∧ p.1 < xAt sR p.2}

def ctr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Set Point :=
  {p | y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ xAt sL p.2 ≤ p.1 ∧ p.1 ≤ xAt sR p.2}

theorem isOpen_tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : IsOpen (tr sL sR y₁ y₂) := by
  have h : tr sL sR y₁ y₂ = {p : Point | y₁ < p.2} ∩ ({p : Point | p.2 < y₂} ∩
      ({p : Point | xAt sL p.2 < p.1} ∩ {p : Point | p.1 < xAt sR p.2})) := by ext p; simp [tr]
  rw [h]
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt ((continuous_xAt sL).comp continuous_snd) continuous_fst).inter
     (isOpen_lt continuous_fst ((continuous_xAt sR).comp continuous_snd))))

theorem isClosed_ctr (sL sR : Point × Point) (y₁ y₂ : ℝ) : IsClosed (ctr sL sR y₁ y₂) := by
  have h : ctr sL sR y₁ y₂ = {p : Point | y₁ ≤ p.2} ∩ ({p : Point | p.2 ≤ y₂} ∩
      ({p : Point | xAt sL p.2 ≤ p.1} ∩ {p : Point | p.1 ≤ xAt sR p.2})) := by ext p; simp [ctr]
  rw [h]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le ((continuous_xAt sL).comp continuous_snd) continuous_fst).inter
     (isClosed_le continuous_fst ((continuous_xAt sR).comp continuous_snd))))

theorem closure_tr_subset (sL sR : Point × Point) (y₁ y₂ : ℝ) :
    closure (tr sL sR y₁ y₂) ⊆ ctr sL sR y₁ y₂ :=
  closure_minimal (fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) (isClosed_ctr ..)

theorem xAt_combo (s : Point × Point) {a b : ℝ} (hab : a + b = 1) (y y' : ℝ) :
    xAt s (a * y + b * y') = a * xAt s y + b * xAt s y' := by
  have e : ∀ z, xAt s z = s.1.1 + (z - s.1.2) * ((s.2.1 - s.1.1) / (s.2.2 - s.1.2)) := fun z => by unfold xAt; ring
  rw [e, e, e]; grind

theorem combo_lt_combo {a b a' b' s s' : ℝ} (h1 : a < a') (h2 : b < b') (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (h : s + s' = 1) : s * a + s' * b < s * a' + s' * b' := by
  rcases eq_or_lt_of_le hs with rfl | hs; simp_all; nlinarith

theorem convex_tr (sL sR : Point × Point) (y₁ y₂ : ℝ) : Convex ℝ (tr sL sR y₁ y₂) := by
  rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
  refine ⟨by simp; exact Jordan.combo_lt hx1 hy1 ha hb hab,
    by simp; exact Jordan.combo_gt hx2 hy2 ha hb hab,
    by simp [xAt_combo sL hab]; exact combo_lt_combo hx3 hy3 ha hb hab,
    by simp [xAt_combo sR hab]; exact combo_lt_combo hx4 hy4 ha hb hab⟩

theorem exists_zero_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : 0 < f a)
    (hb : f b ≤ 0) : ∃ c, f c = 0 ∧ min a b ≤ c ∧ c ≤ max a b ∧ c ≠ a := by
  rcases le_total a b with hab | hab
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb, ha.le⟩
    grind
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf.continuousOn ⟨hb, ha.le⟩
    grind

theorem exists_clamp {lo hi p q : ℝ} (hp1 : lo ≤ p) (hp2 : p ≤ hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ min p q ≤ y ∧ y ≤ max p q ∧ (y = q ∨ y = lo ∨ y = hi) := by grind

namespace Trap

variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

theorem q_mem (h : Trap R S q sL sR y₁ y₂) : q ∈ tr sL sR y₁ y₂ := ⟨h.bot_lt, h.lt_top, h.lt_q, h.q_lt⟩
theorem y₁_lt_y₂ (h : Trap R S q sL sR y₁ y₂) : y₁ < y₂ := h.bot_lt.trans h.lt_top
theorem upL (h : Trap R S q sL sR y₁ y₂) : sL.1.2 < sL.2.2 := lt_of_le_of_lt h.botL (h.y₁_lt_y₂.trans_le h.topL)
theorem upR (h : Trap R S q sL sR y₁ y₂) : sR.1.2 < sR.2.2 := lt_of_le_of_lt h.botR (h.y₁_lt_y₂.trans_le h.topR)

theorem memLH (h : Trap R S q sL sR y₁ y₂) {p : Point} (h1 : y₁ ≤ p.2) (h2 : p.2 ≤ y₂)
    (hx : p.1 = xAt sL p.2) : p ∈ obs S :=
  seg_subset_obs h.hL ((mem_seg_iff h.upL).2 ⟨h.botL.trans h1, h2.trans h.topL, hx⟩)

theorem memRH (h : Trap R S q sL sR y₁ y₂) {p : Point} (h1 : y₁ ≤ p.2) (h2 : p.2 ≤ y₂)
    (hx : p.1 = xAt sR p.2) : p ∈ obs S :=
  seg_subset_obs h.hR ((mem_seg_iff h.upR).2 ⟨h.botR.trans h1, h2.trans h.topR, hx⟩)

theorem walls_ltH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {y : ℝ} (h1 : y₁ < y)
    (h2 : y < y₂) : xAt sL y < xAt sR y := by
  by_contra hle; push Not at hle
  have hne : sL ≠ sR := fun e => by rw [e] at h; exact lt_irrefl _ (h.lt_q.trans h.q_lt)
  obtain ⟨c, hc, hc1, hc2, -⟩ := exists_zero_between (f := fun y => xAt sR y - xAt sL y)
    ((continuous_xAt sR).sub (continuous_xAt sL)) (a := q.2) (b := y)
    (by have := h.lt_q; have := h.q_lt; linarith) (by linarith)
  have hc1' := lt_of_lt_of_le (lt_min h.bot_lt h1) hc1
  have hc2' := lt_of_le_of_lt hc2 (max_lt h.lt_top h2)
  exact h.no_vertex _ (hS.cross sL h.hL sR h.hR hne _
    (pt_mem_seg h.upL (h.botL.trans hc1'.le) (hc2'.le.trans h.topL))
    (by rw [show xAt sL c = xAt sR c by linarith]; exact pt_mem_seg h.upR (h.botR.trans hc1'.le) (hc2'.le.trans h.topR)))
    hc1' hc2' le_rfl (by linarith)

theorem no_obsH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {p : Point} (hp : p ∈ obs S)
    (h1 : y₁ < p.2) (h2 : p.2 < y₂) (h3 : xAt sL p.2 < p.1) (h4 : p.1 < xAt sR p.2) : False := by
  obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hp
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · obtain ⟨hp1, hp2, hpx⟩ := (mem_seg_iff hsu).1 hps
    obtain ⟨y', hy'1, hy'2, hb1, hb2, hcases⟩ := exists_clamp (q := q.2) hp1 hp2
    have hy'in1 := lt_of_lt_of_le (lt_min h1 h.bot_lt) hb1
    have hy'in2 := lt_of_le_of_lt hb2 (max_lt h2 h.lt_top)
    have hp' := pt_mem_seg hsu hy'1 hy'2
    by_cases hin : xAt sL y' < xAt s y' ∧ xAt s y' < xAt sR y'
    · rcases hcases with he | he | he
      · have := h.hseg (xAt s y') (he ▸ hin.1) (he ▸ hin.2)
        rw [← he] at this; exact this.2 (seg_subset_obs hs hp')
      · exact h.no_vertex _ ⟨s, hs, Or.inl (eq_lo hsu hp' he)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
      · exact h.no_vertex _ ⟨s, hs, Or.inr (eq_hi hsu hp' he)⟩ hy'in1 hy'in2 hin.1.le hin.2.le
    · rw [not_and_or, not_lt, not_lt] at hin
      rcases hin with hle | hge
      · have hne : s ≠ sL := fun e => by subst e; linarith
        obtain ⟨c, hc, hc1, hc2, -⟩ := exists_zero_between (f := fun y => xAt s y - xAt sL y)
          ((continuous_xAt s).sub (continuous_xAt sL)) (a := p.2) (b := y') (by linarith) (by linarith)
        have hc1' := lt_of_lt_of_le (lt_min h1 hy'in1) hc1
        have hc2' := lt_of_le_of_lt hc2 (max_lt h2 hy'in2)
        exact h.no_vertex _ (hS.cross s hs sL h.hL hne _
          (by rw [show xAt sL c = xAt s c by linarith]; exact pt_mem_seg hsu (le_trans (le_min hp1 hy'1) hc1) (le_trans hc2 (max_le hp2 hy'2)))
          (pt_mem_seg h.upL (h.botL.trans hc1'.le) (hc2'.le.trans h.topL)))
          hc1' hc2' le_rfl (h.walls_ltH hS hc1' hc2').le
      · have hne : s ≠ sR := fun e => by subst e; linarith
        obtain ⟨c, hc, hc1, hc2, -⟩ := exists_zero_between (f := fun y => xAt sR y - xAt s y)
          ((continuous_xAt sR).sub (continuous_xAt s)) (a := p.2) (b := y') (by linarith) (by linarith)
        have hc1' := lt_of_lt_of_le (lt_min h1 hy'in1) hc1
        have hc2' := lt_of_le_of_lt hc2 (max_lt h2 hy'in2)
        exact h.no_vertex _ (hS.cross s hs sR h.hR hne _
          (by rw [show xAt sR c = xAt s c by linarith]; exact pt_mem_seg hsu (le_trans (le_min hp1 hy'1) hc1) (le_trans hc2 (max_le hp2 hy'2)))
          (pt_mem_seg h.upR (h.botR.trans hc1'.le) (hc2'.le.trans h.topR)))
          hc1' hc2' (h.walls_ltH hS hc1' hc2').le le_rfl
  · obtain ⟨hy, hmin, hmax⟩ := (mem_seg_flat hf).1 hps
    have hwl := h.walls_ltH hS h1 h2
    have e1 : IsVert S ((s.1.1, p.2) : Point) := ⟨s, hs, Or.inl (point_ext rfl hy)⟩
    have e2 : IsVert S ((s.2.1, p.2) : Point) := ⟨s, hs, Or.inr (point_ext rfl (hy.trans hf))⟩
    have out : ∀ x, x = s.1.1 ∨ x = s.2.1 → x < xAt sL p.2 ∨ xAt sR p.2 < x := fun x hx => by
      by_contra hc; push Not at hc
      rcases hx with rfl | rfl; exact h.no_vertex _ e1 h1 h2 hc.1 hc.2; exact h.no_vertex _ e2 h1 h2 hc.1 hc.2
    have hlo : min s.1.1 s.2.1 < xAt sL p.2 := by grind
    have hhi : xAt sR p.2 < max s.1.1 s.2.1 := by grind
    have hne : s ≠ sL := fun e => absurd (e ▸ hf) h.upL.ne
    have hmS : ((xAt sL p.2, p.2) : Point) ∈ seg s := (mem_seg_flat hf).2 ⟨hy, hlo.le, by linarith⟩
    exact h.no_vertex _ (hS.cross s hs sL h.hL hne _ hmS
      (pt_mem_seg h.upL (h.botL.trans h1.le) (h2.le.trans h.topL))) h1 h2 le_rfl hwl.le

theorem tr_subset_domH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) : tr sL sR y₁ y₂ ⊆ dom R S := by
  rintro p ⟨h1, h2, h3, h4⟩
  have hlo := (abs_le.1 (hS.inbox sL h.hL _ (lo_mem_seg sL)).2).1
  have hhi := (abs_le.1 (hS.inbox sL h.hL _ (hi_mem_seg sL)).2).2
  have hL := (abs_le.1 (abs_xAt_leH hS h.hL h.upL (h.botL.trans h1.le) (h2.le.trans h.topL))).1
  have hR := (abs_le.1 (abs_xAt_leH hS h.hR h.upR (h.botR.trans h1.le) (h2.le.trans h.topR))).2
  have := h.botL; have := h.topL
  exact ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩, fun hp => h.no_obsH hS hp h1 h2 h3 h4⟩

theorem no_obs (hS : Good R S) (h : Trap R S q sL sR y₁ y₂) {p : Point} (hp : p ∈ obs S)
    (h1 : y₁ < p.2) (h2 : p.2 < y₂) (h3 : xAt sL p.2 < p.1) (h4 : p.1 < xAt sR p.2) : False :=
  h.no_obsH hS.toGoodH hp h1 h2 h3 h4

def SideOK (S : Set (Point × Point)) (sL sR : Point × Point) (Y : ℝ) : Prop :=
  ∀ w ∈ obs S, w.2 = Y → xAt sL Y < w.1 → w.1 < xAt sR Y →
    IsVert S w ∨ ∃ s ∈ S, s.1.2 = s.2.2 ∧ w ∈ seg s

theorem sideOK_top (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) : SideOK S sL sR y₂ := by
  intro w hw hwy h3 h4
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · by_cases hv : IsVert S w; exact Or.inl hv
    obtain ⟨hs1, hs2, hsx⟩ := (mem_seg_iff hsu).1 hws
    have hs1' := lt_of_le_of_ne hs1 fun e => hv ⟨s, hs, Or.inl (eq_lo hsu hws e.symm)⟩
    have hs2' := lt_of_le_of_ne hs2 fun e => hv ⟨s, hs, Or.inr (eq_hi hsu hws e)⟩
    rw [hwy] at hs1' hs2' hsx; exfalso
    have hev : ∀ᶠ y in 𝓝 y₂, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
      ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt (by grind)).and
      ((continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt (by grind))
    have e1 : ∀ᶠ y in 𝓝[<] y₂, y ∈ Ioo (max y₁ s.1.2) y₂ := Ioo_mem_nhdsLT (max_lt h.y₁_lt_y₂ hs1')
    obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ := (e1.and (nhdsWithin_le_nhds hev)).exists
    exact h.no_obsH hS (seg_subset_obs hs (pt_mem_seg hsu (le_of_max_le_right hy1.le) (hy2.le.trans hs2'.le)))
      (lt_of_le_of_lt (le_max_left _ _) hy1) hy2 hy3 hy4
  · grind

theorem sideOK_bot (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) : SideOK S sL sR y₁ := by
  intro w hw hwy h3 h4
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  rcases (hS.le s hs).lt_or_eq with hsu | hf
  · by_cases hv : IsVert S w; exact Or.inl hv
    obtain ⟨hs1, hs2, hsx⟩ := (mem_seg_iff hsu).1 hws
    have hs1' := lt_of_le_of_ne hs1 fun e => hv ⟨s, hs, Or.inl (eq_lo hsu hws e.symm)⟩
    have hs2' := lt_of_le_of_ne hs2 fun e => hv ⟨s, hs, Or.inr (eq_hi hsu hws e)⟩
    rw [hwy] at hs1' hs2' hsx; exfalso
    have hev : ∀ᶠ y in 𝓝 y₁, xAt sL y < xAt s y ∧ xAt s y < xAt sR y :=
      ((continuous_xAt sL).continuousAt.eventually_lt (continuous_xAt s).continuousAt (by grind)).and
      ((continuous_xAt s).continuousAt.eventually_lt (continuous_xAt sR).continuousAt (by grind))
    have e1 : ∀ᶠ y in 𝓝[>] y₁, y ∈ Ioo y₁ (min y₂ s.2.2) := Ioo_mem_nhdsGT (lt_min h.y₁_lt_y₂ hs2')
    obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ := (e1.and (nhdsWithin_le_nhds hev)).exists
    exact h.no_obsH hS (seg_subset_obs hs (pt_mem_seg hsu (hs1'.le.trans hy1.le) (lt_of_lt_of_le hy2 (min_le_right _ _)).le))
      hy1 (lt_of_lt_of_le hy2 (min_le_left _ _)) hy3 hy4
  · grind

end Trap

end SegObs

end

end Chazelle.Core
