module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseDegChain

/-!
# The degree of the revised fusion, part 5: the pieces of the walk and the classification

* `side_two_pieces`: the stretch of the walk of `C` along one side chain is covered by (at most)
  two pieces, starting at a copy of the shared vertex or of the top of the side chain.
* `glue_subset_aug`: the glue chords are augmented chords of `C`.
* `classify`: an exit chord of `R` of the fusion, attached inside a piece next to a position
  faced by `R`, with all attachments on counted edges and not through the shared vertex, is of
  type (I) (a chord of `Sᵢ` is attached at the side position) or crosses out of the piece.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft TouchesIn freeIn regionsIn)
open Chazelle.Geometry (lerp)
open WalkEmbed FuseMath

namespace FuseDeg

variable {p g g' L n s J₀ J₀' ℓ d : ℕ} {t : ℝ} {W Q : Polygon} {f c R : Set Point} {C' : Chain}

variable (J : Merge.Junction)

/-- **The points of counted walk edges of a chain model are on the chain.** -/
theorem counted_mem_set (C : Chain) (hp : p < C.model.W.n)
    (hc : C.model.counted p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    C.model.W.sidePt p t ∈ C.set := by
  obtain ⟨h6⟩ := hc
  obtain_i
  have hi : i < 2 * C.m := by omega
  rw [cm_W]
  unfold Polygon.sidePt
  rwd [C.sideWalk_next_tour _ hi, C.sideWalk_vtx_tour _ hi.le, C.sideWalk_vtx_tour]
  unfold Chain.sideTour
  rcases C.sideTour_step C.sideBeta i with h | h
  · exact C.sideLerp_mem_set (Or.inl h) (C.sideIdx_le _ i) (C.sideIdx_le _ _) ht0 ht1
  · exact C.sideLerp_mem_set (Or.inr h) (C.sideIdx_le _ i) (C.sideIdx_le _ _) ht0 ht1

/-- **A chord containing an attached chord from its point is attached there too.** -/
theorem attach_sup (hA : W.SideAttach f p t)
    {e b : Point} (hfe : f = Chazelle.segment (W.sidePt p t) e) (he : e ≠ W.sidePt p t)
    (hcb : c = Chazelle.segment (W.sidePt p t) b) (hec : e ∈ c) : W.SideAttach c p t := by
  obtain ⟨hp, ht, ht1, -, r, hr, hl⟩ := hA
  set q := W.sidePt p t with hq
  have hd : 0 < dist e q := dist_pos.2 he
  refine ⟨hp, ht, ht1, by rw [hcb]; exact Geometry.left_mem_segment _ _, min r (dist e q),
    lt_min hr hd, fun x hx hxq hxd => hl x ?_ hxq (by grind)⟩
  have hxd' : dist x q < dist e q := by grind
  have hdist : ∀ u : ℝ, 0 ≤ u → dist (lerp q b u) q = u * dist b q := by
    intro u hu
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    have : q - lerp q b u = u • (q - b) := by
      apply Geometry.point_ext <;> simp [lerp] <;> ring
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, norm_sub_rev]
  rw [hcb] at hx hec
  obtain_s_3
  obtain ⟨se, hse0, hse1, hese⟩ := Geometry.mem_segment_iff_lerp.1 hec
  rw [hese] at hxd' hd
  rw [hdist s hs0, hdist se hse0] at hxd'
  rw [hdist se hse0] at hd
  have hbq : 0 < dist b q := by
    rcases (dist_nonneg : 0 ≤ dist b q).lt_or_eq with h | h
    all_goals grind
  have hsse : s < se := lt_of_mul_lt_mul_right hxd' hbq.le
  have hse : 0 < se := lt_of_le_of_lt hs0 hsse
  rw [hfe, hese]
  refine Geometry.mem_segment_iff_lerp.2 ⟨s / se, div_nonneg hs0 hse.le,
    (div_le_one hse).2 hsse.le, ?_⟩
  grind

/-- An agreement with a side walk, with the lengths in range, is a piece. -/
theorem pieceAt_of_agree (hC'P : C'.P = J.P)
    (hg : g < J.whole.model.W.n) (hg' : g' < C'.model.W.n)
    (hL : L < J.whole.model.W.n) (hL' : L ≤ C'.model.W.n)
    (hA : Agree J.whole.model.W C'.model.W g g' L) : PieceAt J C' g g' L := by
  have hR := radius_of_P J hC'P
  refine ⟨hg, hg', hL, hL', hA, fun d hd hc => ?_⟩
  rw_counted_iff_box
  grind

/-- The offset from a later base of a stretch. -/
theorem dOf_shift (hg : g < n) (hp : p < n) (hs : s ≤ dOf n g p) :
    dOf n ((g + s) % n) p = dOf n g p - s := by
  have h2 := off_key' (g := (g + s) % n) (auto Nat.mod_lt) hp le_rfl one_pos
  rw [auto off_shift, add_zero, add_zero] at h2
  exact_mod_cast h2.symm

/-- **Two pieces along one side**: the stretch of the walk of `C` read from the copy of the shared
vertex left towards a side chain `C'` is covered by two pieces (equal, unless only the box of
`C'` lies inside the stretch), each starting at a copy of the shared vertex or of the top of
`C'`. -/
theorem side_two_pieces (hC'P : C'.P = J.P)
 (hT : ∀ e, e ≤ ℓ → J.whole.tourV J₀ e = C'.tourV J₀' e)
    (hv0 : J.whole.tourV J₀ 0 = J.sharedV) (hℓ' : ℓ ≤ 2 * C'.m) (hℓ : ℓ < 2 * J.whole.m)
    (hbox : 2 * J.whole.m - J.whole.tpos J₀ < ℓ →
      2 * C'.m - C'.tpos J₀' = 2 * J.whole.m - J.whole.tpos J₀) :
    ∃ gA gA' LA gB gB' LB, PieceAt J C' gA gA' LA ∧ PieceAt J C' gB gB' LB ∧
      (J.whole.model.W.vtx gA = J.shared ∨ J.whole.model.W.vtx gA = C'.top) ∧
      (J.whole.model.W.vtx gB = J.shared ∨ J.whole.model.W.vtx gB = C'.top) ∧
      ∀ p, p < J.whole.model.W.n →
        dOf J.whole.model.W.n (6 + J.whole.tpos J₀) p <
          (if 2 * J.whole.m - J.whole.tpos J₀ < ℓ then ℓ + 7 else ℓ) →
        dOf J.whole.model.W.n gA p < LA ∨ dOf J.whole.model.W.n gB p < LB := by
  set_C_2
  set W' := C'.model.W with hW'
  have hn := cm_n C
  have hn' := cm_n C'
  set τ := C.tpos J₀ with hτ
  set τ' := C'.tpos J₀' with hτ'
  have hτlt := tpos_lt C J₀
  have hτ'lt := tpos_lt C' J₀'
  set g := 6 + τ with hg_def
  set g' := 6 + τ' with hg'_def
  have_hg
  have hstart : W.vtx g = J.shared := by
    have := auto walk_tour C J₀ 0
    rw [add_zero, Nat.mod_eq_of_lt hg] at this
    rw [this, hv0]; rfl
  by_cases hsl : s < ℓ
  · -- case Sh
    have hss : s = s' := by omega
    have hpc := auto pieceAt_of_agree J hC'P hg hg' (by rw [hn]; omega) _ (agree_Sh hT (radius_of_P J hC'P).symm hℓ.le hℓ' hss hsl)
    refine ⟨g, g', ℓ + 7, g, g', ℓ + 7, hpc, hpc, Or.inl hstart, Or.inl hstart,
      fun p _ hin => Or.inl ?_⟩
    rw [ite_eq_left hsl] at hin; exact hin
  push Not at hsl
  by_cases hsl' : ℓ ≤ s'
  · -- case N
    have hpc := auto pieceAt_of_agree J hC'P hg hg' (by rw [hn]; omega) _ (agree_N hT hsl hsl')
    refine ⟨g, g', ℓ, g, g', ℓ, hpc, hpc, Or.inl hstart, Or.inl hstart, fun p _ hin => Or.inl ?_⟩
    rw [ite_eq_right (not_lt.2 hsl)] at hin; exact hin
  -- case G
  push Not at hsl'
  have hA1 := agree_G1 hT hsl hsl'
  have hA2 := agree_G2 hT hℓ' hsl hsl'
  refine ⟨g, g', s', _, _, ℓ - s', auto pieceAt_of_agree J hC'P hg hg' (by rw [hn]; omega), auto pieceAt_of_agree J hC'P (auto Nat.mod_lt)
      (auto Nat.mod_lt), Or.inl hstart, Or.inr (by
      rw [hA1 s' le_rfl]
      have := auto walk_box C' J₀' 0
      grind [boxPt]), fun p hp hin => ?_⟩
  by_cases hD : dOf W.n g p < s'
  · omega
  · push Not at hD
    right
    rw [auto dOf_shift]
    grind

/-- **The glue chords are augmented chords of `C`.** -/
theorem glue_subset_aug (hgen : SharedGeneric J) : J.glueChords ⊆ J.whole.augChords := by
  rintro d (hd | ⟨hext, hfree, rfl⟩)
  · exact Merge.chords_subset_augChords _ (topChords_subset_chords J hd)
  · obtain ⟨hτ0, hτ1, hnear, hnf⟩ := cap_param J hgen hext
    have hm₁ := J.one_le_m₁
    have hm₂ := J.one_le_m₂
    have_hwm
    exact Merge.shoot_mem_augChords J.whole (by
        rw [show J.capOrigin.2 = J.capNear.2 by
            grind [Merge.Junction.capOrigin]]
        rcases hnf with ⟨hn, -⟩ | ⟨hn, -⟩
        · rw [hn]; exact auto J.whole.vertex_snd_le_top
        · rw [hn]; exact auto J.whole.vertex_snd_le_top) (fun h => J.whole.not_mem_set_of_mem_dom h (by
        unfold Merge.Junction.capOrigin
        generalize ((J.capNear.2 - J.sharedV.2) / (J.capFar.2 - J.sharedV.2)) = τ
          at hτ0 hτ1 ⊢
        rcases hnf with ⟨-, hf⟩ | ⟨-, hf⟩
        · rw [hf]
          exact auto J.whole.sideLerp_mem_set (Or.inl rfl) _
            _ hτ0.le hτ1.le
        · rw [hf]
          exact auto J.whole.sideLerp_mem_set _
            _ _ hτ0.le hτ1.le)) (by grind [Merge.Junction.capDir]) hfree


/-- **Classification of the exit chords faced inside a piece**: a chord of the fusion with a
parent chord `c` in `Sᵢ ∪ Sⱼ` (containing it and one of whose ends it contains), with all its
attachments on counted edges and not through the shared vertex, attached at an offset in
`(0, L)` of a piece of side `i` next to which `R` is faced, is of type (I) or crossing. -/
theorem classify (hP : J.P.Simple) {Si Sj S' : Set (Set Point)}
    (hS : SideOK J C' Q Si S') (hpc : PieceAt J C' g g' L)
    (hjend : ∀ c ∈ Sj, ∀ q, (q = Merge.lend c ∨ q = Merge.rend c) → q ∈ C'.set →
      q = J.shared)
    (hjnd : ∀ c ∈ Sj, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
 (hf : f ∈ exits J.whole.model S' R)
    (hpar : ∃ c ∈ Si ∪ Sj, f ⊆ c ∧ (Merge.lend c ∈ f ∨ Merge.rend c ∈ f))
    (hcnt : ∀ pb tb, J.whole.model.W.SideAttach f pb tb →
      J.whole.model.counted pb)
    (hsh : J.shared ∉ f) (hd : d < L) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdt : 0 < d + t)
    (hA : J.whole.model.W.SideAttach f ((g + d) % J.whole.model.W.n) t)
    (hadj : Adj J.whole.model S' R ((g + d) % J.whole.model.W.n) t) :
    f ∈ TypeI J C' Si S' R g g' L ∨ f ∈ CrossX J.whole.model S' R g L := by
  obtain ⟨c, hc, hfc, hnear⟩ := hpar
  obtain ⟨hg, hg', hLn, hLn', hAg, hcntP⟩ := hpc
  set_M
  have hM' : WalkAx M' := walkAx_chainModel hS.simple
  have hn : 0 < M.W.n := by omega
  have hn' : 0 < M'.W.n := by omega
  have hdt' : t = 0 → 1 ≤ d := fun h => by
    rw [h, add_zero] at hdt; exact_mod_cast hdt
  have hq' :=
    hAg.sidePt_eq hd t
  have hAf' :=
    (hAg.sideAttach_iff hn hn' hd hdt' f).1 hA
  have hfA := hS.adm hf.1
  rcases hc with hci | hcj
  · left
    refine ⟨hf.1, d, t, hd, ht0, ht1, hdt, hA, hadj, c, hci, ?_⟩
    set q := M'.W.sidePt ((g' + d) % M'.W.n) t with hq
    have hqf : q ∈ f := hAf'.2.2.2.1
    have hqD : q ∉ M.D := by rw [← hq']; exact hM.trace _ hA.1 t ht0 ht1.le
    have hqD' : q ∉ C'.dom := hM'.trace _ hAf'.1 t ht0 ht1.le
    obtain ⟨e, hfe, he, -⟩ := chord_through hM hfA hqf hqD
    obtain ⟨y, a, b, hH, -, hceq, -⟩ := Merge.augChords_spec (hS.fam.2.1 hci)
    have hqc := hfc hqf
    rw [hceq] at hqc
    obtain ⟨hq2, hqa, hqb⟩ := hqc
    have hseg := FactsChain.hseg_eq_segment (y := y) hH.lt.le
    have hec : e ∈ c := hfc (by grind [segment])
    rcases hqa.lt_or_eq with h1 | h1
    · rcases hqb.lt_or_eq with h2 | h2
      · exact absurd (by rw [show q = (q.1, y) from Prod.ext rfl hq2]; exact hH.open_mem q.1 h1 h2)
          hqD'
      · refine attach_sup hAf' hfe he (b := ((a, y) : Point)) ?_ hec
        rw [hceq, hseg, Geometry.segment_comm, ← show q = ((b, y) : Point) from Prod.ext h2 hq2]
    grind [attach_sup]
  · obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach hfA hA
    by_cases hX : off M.W.n g (pb + tb) = 0 ∨ L ≤ off M.W.n g (pb + tb)
    · exact Or.inr ⟨hf, d, t, hd, ht0, ht1, hdt, hA, hadj, pb, tb, hB, hBne, hX⟩
    exfalso
    push Not at hX
    set dB := dOf M.W.n g pb with hdB
    have hpb : (g + dB) % M.W.n = pb := add_dOf hg hB.1
    have hoB : off M.W.n g (pb + tb) = dB + tb := off_key' hg hB.1 hB.2.1 hB.2.2.1
    have hdBL : dB < L := by
      have : (dB : ℝ) < L := by linarith [hX.2, hB.2.1]
      exact_mod_cast this
    have hmemB : M.W.sidePt pb tb ∈ C'.set := by
      rw [← hpb, hAg.sidePt_eq hdBL tb]
      exact counted_mem_set C' (Nat.mod_lt _ hn') (auto hcntP dB)
        hB.2.1 hB.2.2.1.le
    have hmemA : M.W.sidePt ((g + d) % M.W.n) t ∈ C'.set := by
      rw [hq']
      exact counted_mem_set C' (Nat.mod_lt _ hn') (hcntP d hd (auto hcnt)) ht0 ht1.le
    -- the near end of `f` is one of them
    obtain ⟨u, w, -, hends⟩ := seg_end hM hfA
    have hA0 := hends _ hA.2.2.2.1 (hM.trace _ hA.1 t ht0 ht1.le)
    have hB0 := hends _ hB.2.2.2.1 (hM.trace _ hB.1 tb hB.2.1 hB.2.2.1.le)
    obtain ⟨q₀, hq₀, hq₀f⟩ : ∃ q₀, (q₀ = Merge.lend c ∨ q₀ = Merge.rend c) ∧ q₀ ∈ f := by
      grind
    have hq₀D : q₀ ∉ M.D := by
      rcases hq₀ with rfl | rfl
      · exact (hjnd c hcj).1
      · exact (hjnd c hcj).2
    grind
