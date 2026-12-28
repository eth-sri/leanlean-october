module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvInv

/-!
# The sweep (WP-D), stage 3: regions between non-enclosed positions, and sides of chords

Two facts about the regions of `F₂⁺` faced along the `C₁` part, used by the step lemmas of the
event loop:

* `evGL`: two non-cut positions that are not enclosed (`EvEncl`), with only bracket chords
  (`EvBrk`) attached between them, face the same region (no chord separates them);
* `side_comp` (any model): a region on a side of a chord `Z` attached at a position of one arc of
  a chord `c` is not faced at a position of the other arc (the two arcs have their sectors in the
  two components of `D \ c`, and `Z` lies in the second); `side_comp_off` in offsets.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc SideSectorIn)
open WalkEmbed

namespace Sweep

/-! ## Sides of a chord and the components of the split -/

section Comp

variable {F : Set (Set Point)} {c Z R : Set Point} {pz pa pb py : ℕ} {tz ρ ta tb ty : ℝ}

variable {M : Model}

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm)
include hM hF

/-- **A region on a side of a chord lies in the component of the chord's attachment** (with
respect to the split by another chord `c`): if `Z ∈ F`, `Z ≠ c`, is attached at `P` and the small
left sector at `P` lies in the component `K` of `D \ c`, every region on a side of `Z` meets `K`. -/
theorem side_meets_comp
    (hZ : Z ∈ F) (hP : M.W.SideAttach Z pz tz) {k : Point}
    (hsec : SideSectorIn M.W (connectedComponentIn (M.D \ c) k) pz tz)
    (hcl : IsClosed c) (hRs : M.SideOf ρ Z R) :
    (R ∩ connectedComponentIn (M.D \ c) k).Nonempty := by
  obtain ⟨a, b, hab, hZab, -, hopen, -⟩ := hM.ends Z (hF hZ)
  have hPZ := hP
  rw [hZab] at hPZ
  obtain ⟨r, hr, hs⟩ := hsec
  obtain ⟨-, -, -, -, r', hr', hleft⟩ := hP
  -- an endpoint `e` of `Z` at `P` and the other endpoint `f`
  obtain ⟨e, f, hef, hZef, hPe, hopen'⟩ : ∃ e f : Point, e ≠ f ∧ Z = Chazelle.segment e f ∧
      M.W.sidePt pz tz = e ∧ ∀ s ∈ Ioo 0 1, Geometry.lerp e f s ∈ M.D := by
    rcases hM.attach_endpoint hopen hPZ with h | h
    · grind
    · refine ⟨b, a, hab.symm, by rw [hZab]; exact Chazelle.Jordan.segment_comm a b, h, fun s hs => ?_⟩
      rw [Geometry.lerp_symm]
      grind
  have hball : ∀ᶠ s in 𝓝[>] 0, Geometry.lerp e f s ∈ ball e (min r r') :=
    (show Tendsto (fun s : ℝ => Geometry.lerp e f s) (𝓝[>] 0) (𝓝 e) by
      have := (Geometry.continuous_lerp e f).tendsto 0
      rw [Geometry.lerp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds) (ball_mem_nhds e (lt_min hr hr'))
  obtain ⟨s, hsb, hs1⟩ := (hball.and (Ioo_mem_nhdsGT (show 0 < 1 by norm_num))).exists
  set z := Geometry.lerp e f s with hz
  have hzZ : z ∈ Z := by
    grind [segment]
  have hzD : z ∈ M.D := hopen' s hs1
  have hze : z ≠ e := by
    intro h
    have hzD' := hzD
    rw [h] at hzD'
    exact hM.trace pz (by have := hPZ.1; omega) tz hPZ.2.1 hPZ.2.2.1.le (hPe ▸ hzD')
  have hdist : dist z e < min r r' := hsb
  obtain ⟨δ, h1, h2⟩ := ((hRs z hzZ hzD).and (show ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + ρ * δ) : Point) ∈ connectedComponentIn (M.D \ c) k by
      have_show
      rw [show ((z.1, z.2 + ρ * 0) : Point) = z by simp] at this
      exact (this.mono_left nhdsWithin_le_nhds) (((hM.isOpen.sdiff hcl).connectedComponentIn).mem_nhds (auto hs z (by rw [mem_ball, hPe]; grind))))).exists
  exact ⟨_, h1, h2⟩

/-- **A region on a side of a chord attached in one arc of `c` is not faced in the other arc.** -/
theorem side_comp
    (hc : c ∈ F) (hZ : Z ∈ F) (hA : M.W.SideAttach c pa ta)
    (hB : M.W.SideAttach c pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (hP : M.W.SideAttach Z pz tz) (hPin : sideInArc (pb + tb) (pa + ta) (pz + tz))
 (hR : R ∈ M.regions F) (hRs : M.SideOf ρ Z R)
    (hpy : py < M.W.n) (hty : ty ∈ Ioo 0 1) (hyin : sideInArc (pa + ta) (pb + tb) (py + ty))
    (hfy : M.Faces py ty R) : False := by
  obtain ⟨K₁, K₂, hne, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩, h₁, h₂⟩ := hM.split (hF hc) hA hB hAB
  obtain ⟨w, hwR, hw2⟩ := side_meets_comp hM hF hZ hP (h₂ pz hP.1 tz hP.2.1 hP.2.2.1 hPin) (by
      obtain ⟨a, b, -, hcab, -⟩ := hM.ends c (hF hc)
      rw [hcab]; exact Chazelle.Geometry.isClosed_segment a b) hRs
  exact hne ((connectedComponentIn_eq ((hM.region_subset_of_sector hc hR hpy hty hfy (h₁ py hpy ty hty.1.le hty.2 hyin)) hwR)).trans (connectedComponentIn_eq hw2).symm)

end

end Comp

/-! ## The junction: offsets -/

section Junction

variable {J : Merge.Junction}

/-- **`side_comp` in offsets** (from the base `gW`): `c` attached at offsets `oA < oB`, `Z ≠ c`
attached at an offset outside `[oA, oB]`; a region on a side of `Z` is not faced at a position with
offset in `(oA, oB)`. -/
theorem side_comp_off (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {c Z : Set Point}
    (hc : c ∈ J.F₂plus S₂) (hZ : Z ∈ J.F₂plus S₂) {pa pb : ℕ} {ta tb : ℝ}
    (hA : J.whole.model.W.SideAttach c pa ta) (hB : J.whole.model.W.SideAttach c pb tb)
    (hAB : J.oW (pa + ta) < J.oW (pb + tb)) {pz : ℕ} {tz : ℝ}
    (hPz : J.whole.model.W.SideAttach Z pz tz)
    (hPout : J.oW (pz + tz) < J.oW (pa + ta) ∨ J.oW (pb + tb) < J.oW (pz + tz)) {ρ : ℝ}
    {R : Set Point} (hR : R ∈ J.whole.model.regions (J.F₂plus S₂))
    (hRs : J.whole.model.SideOf ρ Z R) {py : ℕ} {ty : ℝ}
    (hpy : py < J.whole.model.W.n) (hty : ty ∈ Ioo 0 1)
    (hy1 : J.oW (pa + ta) < J.oW (py + ty)) (hy2 : J.oW (py + ty) < J.oW (pb + tb))
    (hfy : J.whole.model.Faces py ty R) : False := by
  have hC := auto corr_right0 J
  have_hgn
  obtain_a0_2
  obtain ⟨z0, z1⟩ := Corr.key_mem hPz.1 hPz.2.1 hPz.2.2.1
  obtain ⟨y0, y1⟩ := Corr.key_mem hpy hty.1.le hty.2
  refine side_comp hC.hM hC.hF hc hZ hA hB (by
      intro h
      obtain ⟨rfl, rfl⟩ := hC.hM.attach_unique (hC.hF hc) hA hB h
      grind) hPz
    ((sideInArc_rev_iff_off (Nat.cast_nonneg _) hgn a0 a1 b0 b1 z0 z1 hAB).2 hPout) hR hRs hpy hty
    ((sideInArc_iff_off (Nat.cast_nonneg _) hgn a0 a1 b0 b1 y0 y1 hAB).2 ⟨hy1, hy2⟩) hfy

/-- Two attachments of a chord with distinct offsets have distinct points. -/
theorem pt_ne_of_off_ne (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {c : Set Point}
    (hc : c ∈ J.F₂plus S₂) {pa pb : ℕ} {ta tb : ℝ}
    (hA : J.whole.model.W.SideAttach c pa ta) (hB : J.whole.model.W.SideAttach c pb tb)
    (hne : J.oW (pa + ta) ≠ J.oW (pb + tb)) :
    J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb := by
  have hC := auto corr_right0 J
  intro h
  obtain ⟨rfl, rfl⟩ := hC.hM.attach_unique (hC.hF hc) hA hB h
  grind

/-- **Regions between two non-enclosed positions** (`GL`): two non-cut positions on the walk, not
enclosed, with only bracket chords attached at offsets strictly between them, face the same
region. -/
theorem evGL (hP : J.P.Simple) {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) {p p' : ℕ} {t t' : ℝ} (hp : p < J.whole.model.W.n)
    (hp' : p' < J.whole.model.W.n) (ht : t ∈ Ioo 0 1) (ht' : t' ∈ Ioo 0 1)
    (hnc : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + t))
    (hnc' : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p' + t'))
    (hlt : J.oW (p + t) < J.oW (p' + t')) (hE : ¬ EvEncl J S₂ (J.oW (p + t)))
    (hE' : ¬ EvEncl J S₂ (J.oW (p' + t')))
    (hbr : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      J.oW (p + t) < J.oW (q + s) → J.oW (q + s) < J.oW (p' + t') → EvBrk J e)
    {G G' : Set Point} (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hG' : G' ∈ J.whole.model.regions (J.F₂plus S₂))
    (hf : J.whole.model.Faces p t G) (hf' : J.whole.model.Faces p' t' G') :
    G = G' := by
  have hC := auto corr_right0 J
  have_hg0
  have_hgn
  refine (hC.hM.eq_iff_not_separates hC.hF hC.hfin hG hG' hp hp' ht ht' hnc hnc' hf hf').2
    fun c hc ⟨pa, pb, ta, tb, hA, hB, hAB, hsep⟩ => ?_
  obtain_a0_2
  obtain_x0
  obtain ⟨y0, y1⟩ := Corr.key_mem hp' ht'.1.le ht'.2
  have hxa : p + t ≠ pa + ta := fun h => hnc ⟨c, hc, pa, ta, hA, h⟩
  have hxb : p + t ≠ pb + tb := fun h => hnc ⟨c, hc, pb, tb, hB, h⟩
  have hya : p' + t' ≠ pa + ta := fun h => hnc' ⟨c, hc, pa, ta, hA, h⟩
  have hyb : p' + t' ≠ pb + tb := fun h => hnc' ⟨c, hc, pb, tb, hB, h⟩
  have hs := (auto sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 (WalkAx.key_ne_of_pt_ne hA hB hAB)).1 hsep
  have hne : ∀ {u w : ℝ}, 0 ≤ u → u < J.whole.model.W.n → 0 ≤ w →
      w < J.whole.model.W.n → u ≠ w → J.oW u ≠ J.oW w :=
    fun hu hun hw hwn huw h => huw (off_inj hg0 hgn hu hun hw hwn h)
  have key : ∀ {qa qb : ℕ} {sa sb : ℝ}, J.whole.model.W.SideAttach c qa sa →
      J.whole.model.W.SideAttach c qb sb →
      J.whole.model.W.sidePt qa sa ≠ J.whole.model.W.sidePt qb sb →
      J.oW (p + t) < J.oW (qa + sa) → J.oW (qa + sa) < J.oW (p' + t') →
      J.oW (qb + sb) ≠ J.oW (p + t) → J.oW (qb + sb) ≠ J.oW (p' + t') →
      ¬ (J.oW (p + t) < J.oW (qb + sb) ∧ J.oW (qb + sb) < J.oW (p' + t')) → False := by
    intro qa qb sa sb hQA hQB hQAB h1 h2 h3 h4 hout
    have hbrk := hbr c hc qa sa hQA h1 h2
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · rcases lt_or_gt_of_ne h3 with h6 | h6
      · -- the other end before `x`: `x` is enclosed
        exact hE ⟨c, hc, qb, qa, sb, sa, hQB, hQA, hQAB.symm, hbrk qb sb hQB, h6, Or.inl h1⟩
      grind
    · -- the other end after `y`: `y` is enclosed
      exact hE' ⟨c, hc, qa, qb, sa, sb, hQA, hQB, hQAB, hbrk qa sa hQA, h2, Or.inl h5⟩
  by_cases ha : J.oW (p + t) < J.oW (pa + ta) ∧ J.oW (pa + ta) < J.oW (p' + t')
  · exact key hA hB hAB ha.1 ha.2 (hne x0 x1 b0 b1 hxb).symm (hne y0 y1 b0 b1 hyb).symm (by
        intro hb
        exact (hs.1 (Or.inl ha)) (Or.inl hb))
  · have hb : J.oW (p + t) < J.oW (pb + tb) ∧ J.oW (pb + tb) < J.oW (p' + t') := by
      by_contra hb
      have h1 : ¬ ((J.oW (p + t) < J.oW (pa + ta) ∧ J.oW (pa + ta) < J.oW (p' + t')) ∨
          (J.oW (p' + t') < J.oW (pa + ta) ∧ J.oW (pa + ta) < J.oW (p + t))) := by
        rintro (h | h)
        all_goals grind
      exact h1 (hs.2 (show ¬ ((J.oW (p + t) < J.oW (pb + tb) ∧ J.oW (pb + tb) < J.oW (p' + t')) ∨
          (J.oW (p' + t') < J.oW (pb + tb) ∧ J.oW (pb + tb) < J.oW (p + t))) by
          rintro (h | h)
          all_goals grind))
    exact key hB hA hAB.symm hb.1 hb.2 (hne x0 x1 a0 a1 hxa).symm (hne y0 y1 a0 a1 hya).symm ha
