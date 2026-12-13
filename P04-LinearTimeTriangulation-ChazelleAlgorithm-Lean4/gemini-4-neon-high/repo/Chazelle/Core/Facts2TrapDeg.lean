module

public import Chazelle.Core.Facts2Trap

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace SegObs

def HCD (D : Set Point) (c : Set Point) : Prop :=
  ∃ y a b : ℝ, IsHChordIn D y a b ∧ c = hseg y a b

theorem open_of_mem {D : Set Point} {y a b : ℝ} (h : IsHChordIn D y a b) {z : Point}
    (hz : z ∈ hseg y a b) (hzD : z ∈ D) : a < z.1 ∧ z.1 < b := by
  obtain ⟨hzy, hza, hzb⟩ := hz
  refine ⟨lt_of_le_of_ne hza fun e => h.left_not ?_, lt_of_le_of_ne hzb fun e => h.right_not ?_⟩
  all_goals grind

theorem eq_of_common {D : Set Point} {c c' : Set Point} (hc : HCD D c) (hc' : HCD D c')
    {z : Point} (hz : z ∈ c) (hz' : z ∈ c') (hzD : z ∈ D) : c = c' := by
  obtain ⟨y, a, b, h, rfl⟩ := hc
  obtain ⟨y', a', b', h', rfl⟩ := hc'
  rcases Chazelle.Chain.hchordIn_inter h h' hz hz' with ⟨rfl, rfl, rfl⟩ | ⟨h1 | h1, -⟩
  · rfl
  · exact absurd (h1 ▸ hzD) h.left_not
  · exact absurd (h1 ▸ hzD) h.right_not

theorem mem_of_joined {D : Set Point} {y a b : ℝ} (h : IsHChordIn D y a b) {z : Point}
    (hz : z ∈ hseg y a b) (hzD : z ∈ D) {w : Point} (hw : w.2 = y)
    (hj : ∀ s : ℝ, min z.1 w.1 ≤ s → s ≤ max z.1 w.1 → ((s, y) : Point) ∈ D) :
    w ∈ hseg y a b := by
  obtain ⟨hza, hzb⟩ := open_of_mem h hz hzD
  refine ⟨hw, ?_, ?_⟩
  · by_contra hwa; push Not at hwa
    exact h.left_not (hj a (by have := min_le_right z.1 w.1; linarith) (by have := le_max_left z.1 w.1; linarith))
  · by_contra hwb; push Not at hwb
    exact h.right_not (hj b (by have := min_le_left z.1 w.1; linarith) (by have := le_max_right z.1 w.1; linarith))

namespace Trap

open HSegObs

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}
variable {q : Point} {sL sR : Point × Point} {y₁ y₂ : ℝ}

private theorem flat_vertex {s : Point × Point} (hs : s ∈ S) (hf : s.1.2 = s.2.2) {w z : Point}
    (hws : w ∈ seg s) (hz : z ∉ obs S) (hzy : z.2 = w.2) (hzw : z.1 < w.1) :
    ∃ v, IsVert S v ∧ v.2 = w.2 ∧ z.1 < v.1 ∧ v.1 ≤ w.1 := by
  obtain ⟨hy, hmin, hmax⟩ := (mem_seg_flat hf).1 hws
  have hzmin : z.1 < min s.1.1 s.2.1 := by
    by_contra hc; push Not at hc
    exact hz (seg_subset_obs hs ((mem_seg_flat hf).2 ⟨hzy.trans hy, hc, by linarith⟩))
  rcases min_choice s.1.1 s.2.1 with e | e <;> rw [e] at hzmin hmin
  · exact ⟨s.1, ⟨s, hs, Or.inl rfl⟩, hy.symm, hzmin, hmin⟩
  · exact ⟨s.2, ⟨s, hs, Or.inr rfl⟩, (hy.trans hf).symm, hzmin, hmin⟩

private theorem flat_vertex' {s : Point × Point} (hs : s ∈ S) (hf : s.1.2 = s.2.2) {w z : Point}
    (hws : w ∈ seg s) (hz : z ∉ obs S) (hzy : z.2 = w.2) (hzw : w.1 < z.1) :
    ∃ v, IsVert S v ∧ v.2 = w.2 ∧ w.1 ≤ v.1 ∧ v.1 < z.1 := by
  obtain ⟨hy, hmin, hmax⟩ := (mem_seg_flat hf).1 hws
  have hzmax : max s.1.1 s.2.1 < z.1 := by
    by_contra hc; push Not at hc
    exact hz (seg_subset_obs hs ((mem_seg_flat hf).2 ⟨hzy.trans hy, by linarith, hc⟩))
  rcases max_choice s.1.1 s.2.1 with e | e <;> rw [e] at hzmax hmax
  · exact ⟨s.1, ⟨s, hs, Or.inl rfl⟩, hy.symm, hmax, hzmax⟩
  · exact ⟨s.2, ⟨s, hs, Or.inr rfl⟩, (hy.trans hf).symm, hmax, hzmax⟩

theorem side_full (hS : GoodH R S t) (_h : Trap R S q sL sR y₁ y₂) {G : Set (Set Point)}
    (hfull : FullAt R S G) {Y : ℝ} (hside : SideOK S sL sR Y)
    {v : Point} (hv : IsVert S v) (hvY : v.2 = Y) (hvL : xAt sL Y ≤ v.1) (hvR : v.1 ≤ xAt sR Y)
    {p : Point} (hp : p ∈ dom R S) (hpy : p.2 = Y) (h3 : xAt sL Y < p.1)
    (h4 : p.1 < xAt sR Y) : p ∈ ⋃₀ G := by
  have hpv : p.1 ≠ v.1 := fun e => (point_ext e.symm (hvY.trans hpy.symm) ▸ hp).2 (vert_mem_obs hv)
  have hYR := hpy ▸ (box_of_dom hp).2
  rcases lt_or_gt_of_ne hpv with hlt | hgt
  · obtain ⟨b, hb, hbnot, hbin⟩ := exists_hit_eastH hS hp
    have hinb : ∀ x, min b p.1 < x → x < max b p.1 → ((x, p.2) : Point) ∈ dom R S := by grind
    have hbv : b ≤ v.1 := by
      by_contra hc; push Not at hc
      have := hbin v.1 hlt.le hc
      rw [show ((v.1, p.2) : Point) = v from point_ext rfl (hpy.trans hvY.symm)] at this
      exact this.2 (vert_mem_obs hv)
    have hw := hit_mem_obsH hS hp hbnot hinb
    have hwv : IsVert S ((b, p.2) : Point) := by
      rcases lt_or_eq_of_le (hbv.trans hvR) with hbR | hbR
      · rcases hside _ hw hpy (by simp; linarith) hbR with hv' | ⟨s, hs1, hf, hws⟩
        · exact hv'
        · obtain ⟨u, hu, huy, hu1, hu2⟩ := flat_vertex hs1 hf hws hp.2 rfl hb
          rcases hu2.lt_or_eq with hu2 | hu2
          · have := hbin u.1 hu1.le hu2
            rw [show ((u.1, p.2) : Point) = u from point_ext rfl huy.symm] at this
            exact absurd (vert_mem_obs hu) this.2
          · rw [show ((b, p.2) : Point) = u from point_ext hu2.symm huy.symm]; exact hu
      · rw [show ((b, p.2) : Point) = v from point_ext (le_antisymm hbv (hbR ▸ hvR)) (hpy.trans hvY.symm)]; exact hv
    exact hfull _ hwv (by grind) p hp rfl (by grind)
  · obtain ⟨a, ha, hanot, hain⟩ := exists_hit_westH hS hp
    have hina : ∀ x, min a p.1 < x → x < max a p.1 → ((x, p.2) : Point) ∈ dom R S := by grind
    have hav : v.1 ≤ a := by
      by_contra hc; push Not at hc
      have := hain v.1 hc hgt.le
      rw [show ((v.1, p.2) : Point) = v from point_ext rfl (hpy.trans hvY.symm)] at this
      exact this.2 (vert_mem_obs hv)
    have hw := hit_mem_obsH hS hp hanot hina
    have hwv : IsVert S ((a, p.2) : Point) := by
      rcases lt_or_eq_of_le (hvL.trans hav) with haL | haL
      · rcases hside _ hw hpy haL (by simp; linarith) with hv' | ⟨s, hs1, hf, hws⟩
        · exact hv'
        · obtain ⟨u, hu, huy, hu1, hu2⟩ := flat_vertex' hs1 hf hws hp.2 rfl ha
          rcases hu1.lt_or_eq with hu1 | hu1
          · have := hain u.1 hu1 hu2.le
            rw [show ((u.1, p.2) : Point) = u from point_ext rfl huy.symm] at this
            exact absurd (vert_mem_obs hu) this.2
          · rw [show ((a, p.2) : Point) = u from point_ext hu1 huy.symm]; exact hu
      · rw [show ((a, p.2) : Point) = v from point_ext (le_antisymm (haL ▸ hvL) hav) (hpy.trans hvY.symm)]; exact hv
    exact hfull _ hwv (by grind) p hp rfl (by grind)

theorem region_subsetH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {G : Set (Set Point)}
    (hfull : FullAt R S G) (hq : q ∈ freeIn (dom R S) G) :
    connectedComponentIn (freeIn (dom R S) G) q ⊆ tr sL sR y₁ y₂ := by
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_tr ..)
    ⟨q, mem_connectedComponentIn hq, h.q_mem⟩ ?_
  rintro p ⟨hpc, hpU⟩
  have hpf := connectedComponentIn_subset _ _ hpU
  obtain ⟨hp1, hp2, hp3, hp4⟩ := closure_tr_subset _ _ _ _ hpc
  have hx3 := lt_of_le_of_ne hp3 fun e => hpf.1.2 (h.memLH hp1 hp2 e.symm)
  have hx4 := lt_of_le_of_ne hp4 fun e => hpf.1.2 (h.memRH hp1 hp2 e)
  refine ⟨lt_of_le_of_ne hp1 fun e => ?_, lt_of_le_of_ne hp2 fun e => ?_, hx3, hx4⟩
  · obtain ⟨v, hv, hvy, hvx⟩ := h.bot_vertex
    rw [← e] at hx3 hx4; obtain ⟨hv1, hv2⟩ := hvx (by linarith)
    exact hpf.2 (h.side_full hS hfull (sideOK_bot hS h) hv hvy hv1 hv2 hpf.1 e.symm hx3 hx4)
  · obtain ⟨v, hv, hvy, hvx⟩ := h.top_vertex
    rw [e] at hx3 hx4; obtain ⟨hv1, hv2⟩ := hvx (by linarith)
    exact hpf.2 (h.side_full hS hfull (sideOK_top hS h) hv hvy hv1 hv2 hpf.1 e hx3 hx4)

theorem region_subset (hS : Good R S) (h : Trap R S q sL sR y₁ y₂) {G : Set (Set Point)}
    (hfull : FullAt R S G) (hq : q ∈ freeIn (dom R S) G) :
    connectedComponentIn (freeIn (dom R S) G) q ⊆ tr sL sR y₁ y₂ :=
  h.region_subsetH hS.toGoodH hfull hq

theorem ncard_sideH (hS : GoodH R S t) (h : Trap R S q sL sR y₁ y₂) {Y : ℝ} (hY1 : y₁ ≤ Y)
    (hY2 : Y ≤ y₂) (hside : SideOK S sL sR Y) {E : Set (Set Point)}
    (hE : ∀ c ∈ E, HCD (dom R S) c ∧ ∃ z ∈ c, z ∈ dom R S ∧ z.2 = Y ∧
      xAt sL Y ≤ z.1 ∧ z.1 ≤ xAt sR Y) : E.ncard ≤ t + 1 := by
  classical
  by_cases hne : E.Nonempty
  swap; · rw [Set.not_nonempty_iff_eq_empty.1 hne, ncard_empty]; omega
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨-, z₀, -, hz₀D, hz₀y, -⟩ := hE c₀ hc₀
  have hYR : |Y| < R := hz₀y ▸ (box_of_dom hz₀D).2
  have hstrict : ∀ w : Point, w ∈ dom R S → w.2 = Y → xAt sL Y ≤ w.1 → w.1 ≤ xAt sR Y →
      xAt sL Y < w.1 ∧ w.1 < xAt sR Y := fun w hw hwy h1 h2 =>
    ⟨lt_of_le_of_ne h1 fun e => hw.2 (h.memLH (hwy ▸ hY1) (hwy ▸ hY2) (by simp_all)),
     lt_of_le_of_ne h2 fun e => hw.2 (h.memRH (hwy ▸ hY1) (hwy ▸ hY2) (by simp_all))⟩
  let zc : Set Point → Point := fun c => if hc : c ∈ E then Classical.choose (hE c hc).2 else (0, 0)
  have hzc : ∀ c ∈ E, zc c ∈ c ∧ zc c ∈ dom R S ∧ (zc c).2 = Y ∧
      xAt sL Y ≤ (zc c).1 ∧ (zc c).1 ≤ xAt sR Y := fun c hc => by
    simp [zc, dite_eq_left hc]; exact Classical.choose_spec (hE c hc).2
  set V := {v | IsVert S v ∧ v.2 = Y}
  have hVf : V.Finite := (finite_vertsH hS).subset fun _ hv => hv.1
  let g : Set Point → ℕ := fun c => {v | v ∈ V ∧ v.1 < (zc c).1}.ncard
  have hlt : ∀ c ∈ E, ∀ c' ∈ E, c ≠ c' → (zc c).1 < (zc c').1 → g c < g c' := by
    intro c hc c' hc' hcc' hlt
    obtain ⟨hz, hzD, hzy, hzx⟩ := hzc c hc
    obtain ⟨hz', hz'D, hz'y, hz'x⟩ := hzc c' hc'
    obtain ⟨y, a, b, hh, hceq⟩ := (hE c hc).1
    have hzc1 : zc c ∈ Visibility.hseg y a b := hceq ▸ hz
    have hy : y = Y := by rw [← hzy, hzc1.1]
    have hs1 := hstrict _ hzD hzy hzx.1 hzx.2
    have hs2 := hstrict _ hz'D hz'y hz'x.1 hz'x.2
    by_cases hall : ∀ s : ℝ, (zc c).1 ≤ s → s ≤ (zc c').1 → ((s, Y) : Point) ∈ dom R S
    · exfalso
      have hz'c := mem_of_joined hh hzc1 hzD (by linarith) (by grind)
      exact hcc' (eq_of_common (hE c hc).1 (hE c' hc').1 (hceq ▸ hz'c) hz' hz'D)
    · push Not at hall
      obtain ⟨s₀, h1, h2, hnot⟩ := hall
      have h1' := lt_of_le_of_ne h1 fun e => hnot (by rw [← e, show (((zc c).1, Y) : Point) = zc c from point_ext rfl hzy.symm]; exact hzD)
      have h2' := lt_of_le_of_ne h2 fun e => hnot (by rw [e, show (((zc c').1, Y) : Point) = zc c' from point_ext rfl hz'y.symm]; exact hz'D)
      have hb1 := abs_lt.1 (box_of_dom hzD).1; have hb2 := abs_lt.1 (box_of_dom hz'D).1
      have hw : ((s₀, Y) : Point) ∈ obs S := by
        by_contra hc; exact hnot ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, hYR⟩, hc⟩
      have hv_ex : ∃ v, IsVert S v ∧ v.2 = Y ∧ (zc c).1 < v.1 ∧ v.1 < (zc c').1 := by
        rcases hside _ hw rfl (by grind) (by grind) with hv | ⟨s, hs1, hf, hws⟩
        · grind
        · obtain ⟨v, hv, hvy, hv1, hv2⟩ := flat_vertex hs1 hf hws hzD.2 hzy h1'
          grind
      obtain ⟨v, hv, hvy, hv1, hv2⟩ := hv_ex
      exact ncard_lt_ncard (ssubset_of_subset_of_ne (fun w hw => ⟨hw.1, hw.2.trans hlt⟩)
        fun e => by have hv' : v ∈ {w | w ∈ V ∧ w.1 < (zc c).1} := e ▸ ⟨⟨hv, hvy⟩, hv2⟩; linarith [hv'.2])
        (hVf.subset fun _ hw => hw.1)
  have hinj : InjOn g E := fun c hc c' hc' hgg => by
    by_contra hcc'
    obtain ⟨hz, hzD, hzy, -⟩ := hzc c hc
    obtain ⟨hz', -, hz'y, -⟩ := hzc c' hc'
    have hne : (zc c).1 ≠ (zc c').1 := fun e =>
      hcc' (eq_of_common (hE c hc).1 (hE c' hc').1 hz (point_ext e (hzy.trans hz'y.symm) ▸ hz') hzD)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hlt c hc c' hc' hcc' h1; omega
    · have := hlt c' hc' c hc (Ne.symm hcc') h1; omega
  calc E.ncard ≤ (Set.Iic t).ncard :=
        ncard_le_ncard_of_injOn g (fun c _ => (ncard_le_ncard (fun _ hv => hv.1) hVf).trans (hS.tmany Y hYR))
          hinj (Set.finite_Iic t)
    _ = t + 1 := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_Iic]; simp

end Trap

end SegObs

namespace HSegObs

open SegObs SegObs.Trap

theorem deg_leH {R : ℝ} {S : Set (Point × Point)} {t : ℕ} (hS : GoodH R S t)
    {G : Set (Set Point)} (hG : ∀ c ∈ G, HCD (dom R S) c) (hGfin : G.Finite)
    (hfull : FullAt R S G) {U : Set Point} (hU : U ∈ regionsIn (dom R S) G) :
    {c | c ∈ G ∧ TouchesIn (dom R S) c U}.ncard ≤ 2 * (t + 1) := by
  classical
  set D := dom R S
  obtain ⟨q, hqf, rfl⟩ := hU
  obtain ⟨sL, sR, y₁, y₂, h⟩ := exists_trapH hS hfull hqf.1 hqf.2
  set T := tr sL sR y₁ y₂
  set U := connectedComponentIn (freeIn D G) q
  have hUT := h.region_subsetH hS hfull hqf
  have hTD := h.tr_subset_domH hS
  have hqT := hUT (mem_connectedComponentIn hqf)
  have hfreeU : U ⊆ freeIn D G := connectedComponentIn_subset _ _
  have hcl := (closure_mono hUT).trans (closure_tr_subset ..)
  have hmid : ∀ z ∈ D, z ∈ ctr sL sR y₁ y₂ → y₁ < z.2 → z.2 < y₂ → z ∈ T := fun z hzD ⟨h1, h2, h3, h4⟩ hz1 hz2 =>
    ⟨hz1, hz2, lt_of_le_of_ne h3 fun e => hzD.2 (h.memLH h1 h2 e.symm),
      lt_of_le_of_ne h4 fun e => hzD.2 (h.memRH h1 h2 e)⟩
  have hslice : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ w ∈ T, w.2 = z.2 → w ∈ c := by
    intro c hc z hz hzT w hwT hwz
    obtain ⟨y, a, b, hh, rfl⟩ := hG c hc
    refine mem_of_joined hh hz (hTD hzT) (hwz.trans hz.1) fun s h1 h2 => hTD ?_
    apply Geometry.segment_subset_of_convex (convex_tr ..) hzT hwT
    rw [Visibility.segment_horizontal_eq_hseg hwz.symm]; exact ⟨hz.1.symm, h1, h2⟩
  have hno : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ p ∈ U, p.2 ≠ z.2 := fun c hc z hz hzT p hp he =>
    (hfreeU hp).2 ⟨c, hc, hslice c hc z hz hzT p (hUT hp) he⟩
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hbelow : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → q.2 < z.2 → ∀ p ∈ U, p.2 < z.2 := fun c hc z hz hzT hqz =>
    hUc.subset_left_of_subset_union (isOpen_lt continuous_snd continuous_const)
      (isOpen_lt continuous_const continuous_snd) (Set.disjoint_left.2 fun _ (h1 : _ < _) (h2 : _ < _) => lt_asymm h1 h2)
      (fun p hp => (lt_or_gt_of_ne (hno c hc z hz hzT p hp)).elim Or.inl Or.inr)
      ⟨q, mem_connectedComponentIn hqf, hqz⟩
  have habove : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → z.2 < q.2 → ∀ p ∈ U, z.2 < p.2 := fun c hc z hz hzT hqz =>
    hUc.subset_left_of_subset_union (isOpen_lt continuous_const continuous_snd)
      (isOpen_lt continuous_snd continuous_const) (Set.disjoint_left.2 fun _ (h1 : _ < _) (h2 : _ < _) => lt_asymm h1 h2)
      (fun p hp => (lt_or_gt_of_ne (hno c hc z hz hzT p hp)).elim Or.inr Or.inl)
      ⟨q, mem_connectedComponentIn hqf, hqz⟩
  have hclle : ∀ y : ℝ, (∀ p ∈ U, p.2 < y) → ∀ p ∈ closure U, p.2 ≤ y := fun _ hy _ hp =>
    closure_minimal (fun x hx => (hy x hx).le) (isClosed_le continuous_snd continuous_const) hp
  have hclge : ∀ y : ℝ, (∀ p ∈ U, y < p.2) → ∀ p ∈ closure U, y ≤ p.2 := fun _ hy _ hp =>
    closure_minimal (fun x hx => (hy x hx).le) (isClosed_le continuous_const continuous_snd) hp
  set E₁ := {c | c ∈ G ∧ ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ (z.2 = y₂ ∨ (q.2 < z.2 ∧ z.2 < y₂))}
  set E₂ := {c | c ∈ G ∧ ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ (z.2 = y₁ ∨ (y₁ < z.2 ∧ z.2 < q.2))}
  have hsub : {c | c ∈ G ∧ TouchesIn D c U} ⊆ E₁ ∪ E₂ := by
    rintro c ⟨hc, z, ⟨hz, hzD⟩, hzU⟩
    obtain ⟨h1, h2, -, -⟩ := hcl hzU
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · rcases lt_or_gt_of_ne (hno c hc z hz (hmid z hzD (hcl hzU) h1 h2) q (mem_connectedComponentIn hqf)) with h3 | h3
        · exact Or.inl ⟨hc, z, hz, hzD, hzU, Or.inr ⟨h3, h2⟩⟩
        · exact Or.inr ⟨hc, z, hz, hzD, hzU, Or.inr ⟨h1, h3⟩⟩
      · exact Or.inr ⟨hc, z, hz, hzD, hzU, Or.inl h1.symm⟩
    · exact Or.inl ⟨hc, z, hz, hzD, hzU, Or.inl h2⟩
  have hE₁ : E₁.ncard ≤ t + 1 := by
    by_cases hA : ∃ c₀ ∈ E₁, ∃ z₀ ∈ c₀, z₀ ∈ D ∧ z₀ ∈ closure U ∧ q.2 < z₀.2 ∧ z₀.2 < y₂
    · obtain ⟨c₀, hc₀, z₀, hz₀, hz₀D, hz₀U, hq0, h0⟩ := hA
      have hz₀T := hmid z₀ hz₀D (hcl hz₀U) (hqT.1.trans hq0) h0
      have hU0 := hbelow c₀ hc₀.1 z₀ hz₀ hz₀T hq0
      have hsub1 : E₁ ⊆ {c₀} := by
        rintro c ⟨hc, z, hz, hzD, hzU, hzc⟩
        have hz0 := hclle _ hU0 z hzU
        have hmz := hzc.elim (fun e => by rw [e] at hz0; linarith) id
        have hzT := hmid z hzD (hcl hzU) (hqT.1.trans hmz.1) hmz.2
        have hz0' := hclle _ (hbelow c hc z hz hzT hmz.1) z₀ hz₀U
        exact eq_of_common (hG c hc) (hG c₀ hc₀.1) (hslice c hc z hz hzT z₀ hz₀T (le_antisymm hz0' hz0)) hz₀ hz₀D
      exact (ncard_le_ncard hsub1 (finite_singleton _)).trans (by simp)
    · push Not at hA
      refine h.ncard_sideH hS h.y₁_lt_y₂.le le_rfl (sideOK_top hS h) fun c ⟨hcG, z, hz, hzD, hzU, hzc⟩ => ?_
      have hzy := hzc.elim id fun e => absurd e.2 (not_lt.2 (hA c ⟨hcG, z, hz, hzD, hzU, Or.inr e⟩ z hz hzD hzU e.1))
      obtain ⟨-, -, h3, h4⟩ := hcl hzU; rw [hzy] at h3 h4
      exact ⟨hG c hcG, z, hz, hzD, hzy, h3, h4⟩
  have hE₂ : E₂.ncard ≤ t + 1 := by
    by_cases hA : ∃ c₀ ∈ E₂, ∃ z₀ ∈ c₀, z₀ ∈ D ∧ z₀ ∈ closure U ∧ y₁ < z₀.2 ∧ z₀.2 < q.2
    · obtain ⟨c₀, hc₀, z₀, hz₀, hz₀D, hz₀U, h0, hq0⟩ := hA
      have hz₀T := hmid z₀ hz₀D (hcl hz₀U) h0 (hq0.trans hqT.2.1)
      have hU0 := habove c₀ hc₀.1 z₀ hz₀ hz₀T hq0
      have hsub1 : E₂ ⊆ {c₀} := by
        rintro c ⟨hc, z, hz, hzD, hzU, hzc⟩
        have hz0 := hclge _ hU0 z hzU
        have hmz := hzc.elim (fun e => by rw [e] at hz0; linarith) id
        have hzT := hmid z hzD (hcl hzU) hmz.1 (hmz.2.trans hqT.2.1)
        have hz0' := hclge _ (habove c hc z hz hzT hmz.2) z₀ hz₀U
        exact eq_of_common (hG c hc) (hG c₀ hc₀.1) (hslice c hc z hz hzT z₀ hz₀T (le_antisymm hz0 hz0')) hz₀ hz₀D
      exact (ncard_le_ncard hsub1 (finite_singleton _)).trans (by simp)
    · push Not at hA
      refine h.ncard_sideH hS le_rfl h.y₁_lt_y₂.le (sideOK_bot hS h) fun c ⟨hcG, z, hz, hzD, hzU, hzc⟩ => ?_
      have hzy := hzc.elim id fun e => absurd e.2 (not_lt.2 (hA c ⟨hcG, z, hz, hzD, hzU, Or.inr e⟩ z hz hzD hzU e.1))
      obtain ⟨-, -, h3, h4⟩ := hcl hzU; rw [hzy] at h3 h4
      exact ⟨hG c hcG, z, hz, hzD, hzy, h3, h4⟩
  have hfin12 : (E₁ ∪ E₂).Finite := (hGfin.subset fun _ hc => hc.1).union (hGfin.subset fun _ hc => hc.1)
  calc {c | c ∈ G ∧ TouchesIn D c U}.ncard ≤ (E₁ ∪ E₂).ncard := ncard_le_ncard hsub hfin12
    _ ≤ E₁.ncard + E₂.ncard := ncard_union_le _ _
    _ ≤ 2 * (t + 1) := by omega

end HSegObs

namespace SegObs

theorem deg_le_four {R : ℝ} {S : Set (Point × Point)} (hS : Good R S) {G : Set (Set Point)}
    (hG : ∀ c ∈ G, HCD (dom R S) c) (hGfin : G.Finite) (hfull : FullAt R S G) {U : Set Point}
    (hU : U ∈ regionsIn (dom R S) G) :
    {c | c ∈ G ∧ TouchesIn (dom R S) c U}.ncard ≤ 4 :=
  HSegObs.deg_leH hS.toGoodH hG hGfin hfull hU

end SegObs

end

end Chazelle.Core
