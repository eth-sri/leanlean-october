module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsAttach
public import Chazelle.Core.NFLocateMath

/-!
# WP-B, part 2: arc cover (C9) and the side faced after an attachment (C10)

* `arcCover : NFLoc.ArcCoverSpec` (finding C9): every chord family of a good model has an arc,
  and every cut key is the start of an arc.  For `F = ∅` the domain is the only region and the
  pinned arc `(0, 0)` covers the walk; otherwise the gap after a cut key is an arc
  (`WalkAx.attach_face`).
* `UpSideSpec` and `upSide : UpSideSpec` (finding C10): for a chord `c` of an admissible family
  attached at a walk position `A` at which no other chord of the family is attached, the walk
  just after `A` faces the region **below** `c` and just before `A` the region **above** `c`
  when the point of `A` is the **left** (lower-`x`) endpoint of `c`, and the other way round when
  it is the right endpoint.

  For `BuildNF`: with a chord record `r` (left endpoint at `r.lpos`, right endpoint at `r.rpos`),
  the region faced just **before** the left endpoint and just **after** the right endpoint is
  `r.up`; the region faced just **after** the left endpoint and just **before** the right endpoint
  is `r.dn`.

  Why: the walk keeps the domain on its left.  At the left endpoint `a` the chord leaves eastward
  into the left sector of the walk; the side-aware Lemma 2.1 (`Chain.sideArc_split`) says that the
  positions strictly between the attachment at `a` and the attachment at the right endpoint `b`
  have their left sectors in the component `K₁` of `D \ c` lying on the left of `b → a`, i.e.
  *below* the chord (the left normal of a westward segment points down).  Sanity check on a
  counterclockwise square with a chord from the west side to the east side: the walk goes down
  the west side, so just after the chord's left endpoint it is below the chord.  The same holds in
  the chain model (the walk is `sideWalk`, domain on the left, `sideArc_split` is generic).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc SideFaces freeIn regionsIn TouchesIn sideArc_split)
open Chazelle.Jordan (offset nrm)
open Chazelle.Geometry (lerp point_ext lerp_mem_segment)

/-! ## C9: the arc cover -/

variable {w ta tb t : ℝ} {c U : Set Point} {pa pb p : ℕ}

/-- **WP-B (finding C9): the arc cover.**  Every chord family of a good model has an arc, and
every cut key is the start of an arc. -/
theorem arcCover : NFLoc.ArcCoverSpec := by
  intro M Q F hM hF
  have_hW_3
  have hstart : ∀ y : ℝ, M.IsCut F y → ∃ U ∈ M.regions F, ∃ b : ℝ, M.IsArc F U y b := by
    rintro y ⟨c, hc, p, t, hA, rfl⟩
    obtain ⟨U, -, -, r, hU, -, -, harc, -⟩ := auto hW.attach_face
    grind
  refine ⟨?_, hstart⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨z, hz⟩ := hW.nonempty
    have hfree : freeIn M.D ∅ = M.D := by simp [freeIn]
    have hall : ∀ U ∈ M.regions (∅), U = M.D := by
      rintro U ⟨z', hz', rfl⟩
      rw [hfree] at hz' ⊢
      exact hW.preconn.connectedComponentIn hz'
    have hU : connectedComponentIn M.D z ∈ M.regions (∅) :=
      ⟨z, by grind⟩
    have hnocut : ∀ x, ¬ M.IsCut ∅ x := fun x ⟨c, hc, _⟩ => hc
    obtain ⟨p₀, -, hp₀, -⟩ := hW.exists_faces (empty_subset _) finite_empty hU
    refine ⟨_, hU, 0, 0, le_rfl, by exact_mod_cast (Nat.zero_lt_of_lt hp₀), le_rfl, by exact_mod_cast (Nat.zero_lt_of_lt hp₀), by grind,
      by grind, fun p t hp ht0 ht1 _ => ?_⟩
    obtain ⟨U'⟩ :=
      hW.exists_faces_of_not_cut (empty_subset _) finite_empty hp ⟨ht0, ht1⟩ (hnocut _)
    grind
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨-, -, -, -, -, -, ⟨⟨p, t, hA, -⟩, -⟩, -⟩ := hW.ends c (hAdm hc)
    obtain ⟨U⟩ := hstart _ ⟨c, hc, p, t, hA, rfl⟩
    grind

/-! ## C10: which side the walk faces after an attachment -/

/-- Rescaling a right-neighbourhood of `0` by a positive factor. -/
theorem eventually_mul_pos {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, P ε) (hw : 0 < w) :
    ∀ᶠ δ in 𝓝[>] 0, P (δ * w) := (show Tendsto (fun δ : ℝ => δ * w) (𝓝[>] 0) (𝓝[>] 0) by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun δ : ℝ => δ * w) (𝓝 0) (𝓝 (0 * w)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact mul_pos hδ hw).eventually h

/-- The offsets of the midpoint of a horizontal segment. -/
theorem offset_mid_ab {a b : Point} (hy : a.2 = b.2) (δ : ℝ) :
    offset a b (1 / 2) δ = ((lerp a b (1 / 2)).1, (lerp a b (1 / 2)).2 + δ * (b.1 - a.1)) := by
  apply point_ext <;> simp [offset, nrm, lerp, hy]

namespace WalkAx

variable {M : Model}

/-- **The side faced after an attachment** (walk-axiom form).  Let `c ∈ F` be attached at `A`
(point `a`) and at `B` (point `b ≠ a`).  If a region `U` faces the walk at a position strictly
between `A` and `B` (inside a walk edge), then `U` does not contain the points just on the left of
`a → b` at the midpoint of `c` (equivalently: those points are on the other side of `c`). -/
theorem not_left_of_after (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
 (hc : c ∈ F) (hA : M.W.SideAttach c pa ta)
    (hB : M.W.SideAttach c pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
 (hU : U ∈ M.regions F) (hp : p < M.W.n)
    (ht : t ∈ Ioo 0 1) (hin : sideInArc (pa + ta) (pb + tb) (p + t)) (hf : M.Faces p t U) :
    ¬ ∀ᶠ δ in 𝓝[>] 0, offset (M.W.sidePt pa ta) (M.W.sidePt pb tb) (1 / 2) δ ∈ U := by
  intro hleft
  have hcA := hF hc
  obtain ⟨hcab, hy, hopen, hEA, hEB⟩ := hM.attach_seg hcA hA hB hAB
  have hA' := hA
  have hB' := hB
  rw [hcab] at hA' hB'
  have hsep := auto hM.hsep
  obtain ⟨K₁, K₂, -, ⟨c₁, hK₁⟩, -, hsec₁, -, hF₁, -⟩ := sideArc_split M.W hM.isOpen hAB hM.nd
    hM.trace hM.clean hopen hA' rfl hB' rfl
    (fun p hp t ht ht1 hne' heq => auto hEA.2 pa p ta t hA.1 hA.2.1 hA.2.2.1 hp ht ht1
      _ rfl)
    (fun p hp t ht ht1 hne' heq => auto hEB.2 pb p tb t hB.1 hB.2.1 hB.2.2.1 hp ht ht1
      _ rfl)
    hsep
  rw [← hcab] at hK₁
  subst hK₁
  have hsub : U ⊆ connectedComponentIn (M.D \ c) c₁ :=
    auto hM.region_subset_of_sector hc hU hp ht hf
  obtain ⟨δ, h1, h2, h3⟩ := (hleft.and (hF₁.and hsep)).exists
  rw [← hcab] at h3
  apply h3
  rw [← connectedComponentIn_eq (hsub h1), ← connectedComponentIn_eq h2]

end WalkAx

/-- **WP-B (finding C10): the side faced after an attachment.** -/
theorem upSide : UpSideSpec := by
  intro M Q F hM hF c hc p t hA hsole
  have hW := walkAx_of_goodModel hM
  have hAdm := hF.2.1
  obtain ⟨U, V, hU, hV, hUV, hcU, hcV, δ, hδ, hfac⟩ := attachFaceNC M Q F hM hF c hc p t hA hsole
  obtain ⟨Up, Dn, hUp, hDn, hUD, hside, htouch⟩ := chordSides M Q F hM hF c hc
  have hU2 := (htouch U hU).1 hcU
  obtain ⟨pb, tb, hB, hBne⟩ := hW.other_attach (hAdm hc) hA
  have hAB := Ne.symm hBne
  obtain ⟨hcab, hy, hopen, -⟩ := hW.attach_seg (hAdm hc) hA hB hAB
  have hkne := WalkAx.key_ne_of_pt_ne hA hB hAB
  -- a position just after `A`, facing `U`
  obtain ⟨ε, hε1, hε2⟩ := ((WalkAx.exists_pos_after hA.2.1 hA.2.2.1).and
    ((WalkAx.eventually_after_start hkne).and (Ioo_mem_nhdsGT hδ))).exists
  have hin : sideInArc (p + t) (pb + tb) (p + (t + ε)) := by grind
  have hfU := auto (hfac p (t + ε) hA.1 hε1.1 hε1.2).1
  have hnot := hW.not_left_of_after hAdm hc hA hB hAB hU hA.1 hε1 hin hfU
  -- the midpoint of the chord
  set a := M.W.sidePt p t with ha
  set b := M.W.sidePt pb tb with hb
  have hmid : lerp a b (1 / 2) ∈ c := by
    rw [hcab]; exact auto lerp_mem_segment
  have hmidD : lerp a b (1 / 2) ∈ M.D := hopen _ ⟨by norm_num, by norm_num⟩
  have hsm := auto hside
  have hbc : b ∈ c := by rw [hcab]; exact Geometry.right_mem_segment _ _
  have hpt : lerp (M.wa p) (M.wb p) t = a := rfl
  have hBelow : M.BelowOf c Dn := fun z hz hzD => auto (hside z hz hzD).mono
  have hAbove : M.AboveOf c Up := fun z hz hzD => auto (hside z hz hzD).mono
  refine ⟨U, V, hU, hV, hUV, ⟨δ, hδ, hfac⟩, fun hleft => ?_, fun hright => ?_⟩
  · -- `a` is the left endpoint: `U` is below
    have hlt : a.1 < b.1 := by grind
    have hUDn : U = Dn := by
      rcases hU2 with h | h
      · exfalso
        apply hnot
        have := eventually_mul_pos (hsm.mono fun _ h => h.1) (sub_pos.2 hlt)
        rw [h]
        refine this.mono fun δ' h' => ?_
        rwa [offset_mid_ab hy]
      omega
    grind
  · -- `a` is the right endpoint: `U` is above
    have hlt : b.1 < a.1 := by grind
    have hUUp : U = Up := by
      rcases hU2 with h | h
      · omega
      · exfalso
        apply hnot
        have := eventually_mul_pos (hsm.mono fun _ h => h.2) (sub_pos.2 hlt)
        rw [h]
        refine this.mono fun δ' h' => ?_
        rw [offset_mid_ab hy]
        convert h' using 2
        ring
    grind
