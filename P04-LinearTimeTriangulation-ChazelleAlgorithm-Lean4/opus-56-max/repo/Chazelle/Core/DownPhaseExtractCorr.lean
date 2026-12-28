module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExtractTop

/-!
# WP-M (X, part 14): the key correspondence along an arc

For an arc `(l, r)` of the region `R` and the host chain `C = hostChain Q S R g` of a chord gap
`g`, the piecewise linear key map `kmap` (breakpoints: the unwrapped host keys of the arc, image:
the side-`A` run of the arc on the chain walk) is an arc correspondence (`ArcT.ArcCorr`, result
`arcCorr`) between the chain model with any admissible family `F₁` and the interior model with
`S ∪ kept R F₁`.  Here the kept chords are those of `F₁` meeting `R`.

* The points of corresponding positions agree, and their left sectors are positively scaled
  (`pos_data`, `corner_inner`).
* A chord of `F₁` attached on side `A` is attached at the corresponding interior position, and it
  meets `R` there (`kept_of_attach`), so it is kept.
* Offsets agree up to a positive scaling, so facing transfers.
-/

namespace Chazelle.Core.Extract

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf)
open Chazelle.Geometry (lerp)
open Chazelle.Jordan (offset)
open Chazelle.Visibility (hseg)
open DownHost
open ArcT (wrapK NonVtx)

variable {l r t y₀ a b ρ x : ℝ} {i_l d p : ℕ} {c U V : Set Point}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
  {h3 : 3 ≤ nk Q.interiorModel S R}

/-- **The kept chords** of a chain family: those meeting the region. -/
def kept (R : Set Point) (F₁ : Set (Set Point)) : Set (Set Point) :=
  {c | c ∈ F₁ ∧ (c ∩ R).Nonempty}

/-- The chain walk key of the start of the side-`A` run of an arc. -/
noncomputable def cStart (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (g : ℕ)
    (h3 : 3 ≤ nk Q.interiorModel S R) (i_l : ℕ) : ℕ :=
  TourA.tourA (hostChain Q S R g h3) (hostChain Q S R g h3).sideBeta
    (kIdx (nk Q.interiorModel S R) g i_l) + 6

/-- **The key map of an arc.** -/
noncomputable def kmap (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (g : ℕ)
    (h3 : 3 ≤ nk Q.interiorModel S R) (i_l d : ℕ) : ℝ → ℝ :=
  ArcT.brk (ukey Q.interiorModel S R i_l) d (cStart Q S R g h3 i_l)

theorem brkInc (X : Ctx Q S R)
    (hA : ArcData Q.interiorModel S R l r i_l d) :
    ArcT.BrkInc (ukey Q.interiorModel S R i_l) d := fun j hj =>
  ukey_mono (U := R) X.walkAx X.hFam.2.1 X.hFam.1 hA.hil (Nat.lt_succ_self j)
    (by have := hA.hdN; omega)

/-- **The keys just after a position inside an arc face the region.** -/
theorem faces_after (harc : Q.interiorModel.IsArc S R l r)
    (hp : p < Q.interiorModel.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hin : sideInArc l r (p + t)) :
    ∀ᶠ s in 𝓝[>] 0, Q.interiorModel.Faces p (t + s * (1 - t)) R := by
  have h1 := (Loc.tendsto_mul_const_nhdsGT (show 0 < 1 - t by linarith)).eventually
    (cyc_open hin)
  filter_upwards [h1, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s h1 hs1
  have hs0 : 0 < s := hs1.1
  refine harc.2.2.2.2.2.2 p _ hp (by nlinarith) (by nlinarith [hs1.2]) ?_
  grind

/-- A point of a horizontal segment near a given point of it. -/
theorem exists_near_mem (hab : a < b) {P : Point} (hP : P ∈ hseg y₀ a b)
    (hρ : 0 < ρ) : ∃ y ∈ hseg y₀ a b, y ≠ P ∧ dist y P < ρ := by
  obtain ⟨hP2, hPa, hPb⟩ := hP
  rcases hPb.lt_or_eq with hPb | hPb
  · set ε := min (b - P.1) ρ / 2 with hεd
    have_hε0_2
    have hε1 : ε < b - P.1 := by
      grind
    refine ⟨(P.1 + ε, y₀), ⟨rfl, by linarith, by linarith⟩, fun e => ?_, ?_⟩
    · grind
    · rw_dist_eq
      grind
  · set ε := min (P.1 - a) ρ / 2 with hεd
    have_hε0_2
    have hε1 : ε < P.1 - a := by
      grind
    refine ⟨(P.1 - ε, y₀), ⟨rfl, by linarith, by linarith⟩, fun e => ?_, ?_⟩
    · grind
    · rw_dist_eq
      grind

section
variable (X : Ctx Q S R)
include X

/-- **A chord attached at a position inside an arc meets the region.** -/
theorem kept_of_attach (harc : Q.interiorModel.IsArc S R l r)
 (hc : ∃ y₀ a b, a < b ∧ c = hseg y₀ a b)
    (hp : p < Q.interiorModel.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hin : sideInArc l r (p + t)) (hA₂ : Q.interiorModel.W.SideAttach c p t) :
    (c ∩ R).Nonempty := by
  obtain ⟨hWs, hWb, hWf, hWo⟩ := FactsInterior.interiorWalk_spec X.hQ
  obtain ⟨r₀, hr₀, hnear⟩ := Loc.near_sub_region X.hQ X.hFam.2.1 X.hFam.1 hp ht0 ht1 (harc.2.2.2.2.2.1 _ hin) X.hR
    (auto faces_after)
  obtain ⟨rC, hrC⟩ := auto FactsInterior.clean
  obtain ⟨-, -, -, hmem, rA, hrA⟩ := hA₂
  obtain ⟨y₀, a, b, hab, rfl⟩ := hc
  set ρ := min rA (min r₀ rC)
  have hρ : 0 < ρ := by grind
  obtain ⟨y, hyc, hne, hyd⟩ := exists_near_mem hab hmem hρ
  have hyC : y ∈ ball (Q.interiorModel.W.sidePt p t) rC :=
    auto lt_of_lt_of_le hyd
  exact ⟨y, hyc, hnear y (auto lt_of_lt_of_le hyd) (by grind [Polygon.interiorModel])⟩

/-- **The positions of an arc key**: its piece `j`, its interior walk edge `p` (mod `n`), its
chain walk edge and parameter. -/
theorem pos_data (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g)
    (harc : Q.interiorModel.IsArc S R l r) (hA : ArcData Q.interiorModel S R l r i_l d)
 (hx : x ∈ Ioo (ukey Q.interiorModel S R i_l 0) (ukey Q.interiorModel S R i_l d)) :
    ∃ j p, j < d ∧ p < 2 * Q.interiorModel.W.n ∧
      p ≤ ukey Q.interiorModel S R i_l j ∧ ukey Q.interiorModel S R i_l j ≤ x ∧
      x < ukey Q.interiorModel S R i_l (j + 1) ∧
      ukey Q.interiorModel S R i_l (j + 1) ≤ p + 1 ∧
      ⌊kmap Q S R g h3 i_l d x⌋₊ = TourA.tourA (hostChain Q S R g h3)
        (hostChain Q S R g h3).sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6 ∧
      kmap Q S R g h3 i_l d x - ⌊kmap Q S R g h3 i_l d x⌋₊ =
        (x - ukey Q.interiorModel S R i_l j) /
          (ukey Q.interiorModel S R i_l (j + 1) - ukey Q.interiorModel S R i_l j) ∧
      (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j) =
        lerp (Q.interiorModel.W.vtx (p % Q.interiorModel.W.n))
          (Q.interiorModel.W.vtx ((p % Q.interiorModel.W.n + 1) % Q.interiorModel.W.n))
          (ukey Q.interiorModel S R i_l j - p) ∧
      (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j + 1) =
        lerp (Q.interiorModel.W.vtx (p % Q.interiorModel.W.n))
          (Q.interiorModel.W.vtx ((p % Q.interiorModel.W.n + 1) % Q.interiorModel.W.n))
          (ukey Q.interiorModel S R i_l (j + 1) - p) ∧
      wrapK Q.interiorModel.W.n x = (((p % Q.interiorModel.W.n : ℕ))) + (x - p) := by
  obtain ⟨hjd, hj1, hj2⟩ := ArcT.seg_spec (brkInc X hA) hA.hd0 hx.1.le hx.2
  obtain ⟨p, hpn, hp1, hp2, hv0, hv1, -⟩ := auto piece (g := g) (h3 := h3)
  have hκ : kmap Q S R g h3 i_l d x = (cStart Q S R g h3 i_l) +
      (ArcT.seg (ukey Q.interiorModel S R i_l) d x) +
      (x - ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) /
        (ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x + 1) -
          ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) := rfl
  have hf0 : 0 ≤ (x - ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) /
      (ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x + 1) -
        ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) :=
    div_nonneg (by linarith) (by linarith)
  have hf1 : (x - ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) /
      (ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x + 1) -
        ukey Q.interiorModel S R i_l (ArcT.seg (ukey Q.interiorModel S R i_l) d x)) < 1 := by
    rw_div_lt_one
  have hfl : ⌊kmap Q S R g h3 i_l d x⌋₊ =
      cStart Q S R g h3 i_l + ArcT.seg (ukey Q.interiorModel S R i_l) d x := by
    rw [hκ, Nat.floor_eq_iff (by positivity)]
    grind
  have htour := auto tourA_arc (h3 := h3)
  refine ⟨ArcT.seg (ukey Q.interiorModel S R i_l) d x, p, hjd, hpn, hp1, hj1, hj2, hp2, ?_, ?_,
    hv0, hv1, auto wrapK_edge hpn (le_trans hp1 hj1) (lt_of_lt_of_le hj2 hp2)⟩
  · grind [cStart]
  · rw [hfl, hκ]; grind

end

set_option hygiene false

local macro "obtain_j_3" : tactic => `(tactic| (
    obtain ⟨j, p, hjd, hpn, hp1, hj1, hj2, hp2, hfl, hfr, hv0, hv1, hwr⟩ :=
      auto pos_data (h3 := h3)
    set W := Q.interiorModel.W with hW
    set C := hostChain Q S R g h3 with hC))

/-- **The key correspondence of an arc** (`ArcT.ArcCorr`). -/
theorem arcCorr (X : Ctx Q S R) (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g)
    (harc : Q.interiorModel.IsArc S R l r) (hA : ArcData Q.interiorModel S R l r i_l d)
    {F₁ : Set (Set Point)} (hF₁ : F₁ ⊆ (hostChain Q S R g h3).model.Adm)
 (hVU : V ⊆ U) :
    ArcT.ArcCorr (hostChain Q S R g h3).model Q.interiorModel F₁ (S ∪ kept R F₁) U V
      (ukey Q.interiorModel S R i_l 0) (ukey Q.interiorModel S R i_l d)
      (kmap Q S R g h3 i_l d) := by
  have hM := X.walkAx
  have hF := X.hFam.2.1
  have hfin := X.hFam.1
  have hd1 : 1 ≤ d := hA.hd0
  have hinc := brkInc X hA
  have hl0 : ukey Q.interiorModel S R i_l 0 = l := by rw [ukey_zero hA.hil, hA.hl]
  have hlb :=
    hA.hl ▸ hostKeys_bounds (hk_mem hM hF hfin hA.hil)
  have hrb :=
    hA.hr ▸ hostKeys_bounds (hk_mem hM hF hfin (auto Nat.mod_lt))
  have hwn : 0 < Q.interiorModel.W.n := by
    exact_mod_cast (lt_of_le_of_lt hlb.1 hlb.2)
  have hP : (hostChain Q S R g h3).P.Simple := hostPts_simple X.hQ X.hFam X.hne X.hR
  have_hwrap
  have hwrap' : kIdx (nk Q.interiorModel S R) g i_l + d ≤ (hostChain Q S R g h3).m := by
    grind [hostChain]
  have hbot : kmap Q S R g h3 i_l d (ukey Q.interiorModel S R i_l 0) =
      (cStart Q S R g h3 i_l) := ArcT.brk_bot hinc
  have htop : kmap Q S R g h3 i_l d (ukey Q.interiorModel S R i_l d) =
      (cStart Q S R g h3 i_l) + d := ArcT.brk_top hinc hd1
  have hmono : StrictMonoOn (kmap Q S R g h3 i_l d)
      (Icc (ukey Q.interiorModel S R i_l 0) (ukey Q.interiorModel S R i_l d)) :=
    ArcT.brk_strictMonoOn hinc hd1
  have hcs : cStart Q S R g h3 i_l + d ≤ 2 * (hostChain Q S R g h3).m + 6 := by
    have h1 := tourA_arc (h3 := h3) X hg hgc harc hA (show d - 1 < d by omega)
    have h2 := TourA.tourA_lt (C := hostChain Q S R g h3) (β := (hostChain Q S R g h3).sideBeta)
      (kIdx (nk Q.interiorModel S R) g i_l + (d - 1))
    unfold cStart; omega
  have hlr' : unwrapK Q.interiorModel.W.n l l < unwrapK Q.interiorModel.W.n l r := by
    rw [unwrapK_self, ← hA.hud, ← hl0]
    exact ukey_mono hM hF hfin hA.hil hA.hd0 hA.hdN
  -- the interior position of a key of the arc lies inside the arc
  have hinarc : ∀ x ∈ Ioo (ukey Q.interiorModel S R i_l 0) (ukey Q.interiorModel S R i_l d),
      sideInArc l r (wrapK Q.interiorModel.W.n x) := by
    intro x hx
    rw [hl0, hA.hud] at hx
    grind [sideInArc, unwrapK, wrapK]
  refine ⟨?_, ?_, ?_, hmono, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · rw [hA.hud, hl0]; grind [unwrapK]
  · -- range
    intro x hx
    have h1 := auto hmono.monotoneOn _ hx hx.1
    have h2 := auto hmono.monotoneOn hx _ hx.2
    rw [hbot] at h1
    rw [htop] at h2
    refine ⟨by grind, lt_of_le_of_lt h2 ?_⟩
    rw [show (hostChain Q S R g h3).model.W.n = 2 * (hostChain Q S R g h3).m + 7 from Chain.sideWalk_n _ _]
    exact_mod_cast (by omega)
  · -- onto
    intro y h1 h2
    rw [hbot] at h1
    rw [htop] at h2
    exact auto ArcT.brk_onto
  · -- vertices to vertices
    intro x hx hv k hk
    obtain ⟨j, hj, rfl⟩ := (ArcT.brk_int_iff hinc hd1 hx.1.le
      hx.2).1 ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · grind
    · obtain ⟨K, hK⟩ := auto ukey_inner_int
      exact hv K hK
  · -- vertex keys to vertex keys
    intro x hx hnv hnv'
    simp only [NonVtx, not_forall, not_not] at hnv
    obtain ⟨K, hK⟩ := hnv
    have hx' := hx
    rw [hl0, hA.hud] at hx'
    have hxl : x < l + Q.interiorModel.W.n := lt_trans hx'.2 (unwrapK_bounds hlb hrb).2
    have hx2 : x < 2 * (Q.interiorModel.W.n) := by grind
    obtain ⟨j, hj0, hjd, hjx⟩ := hA.vtx _ (ArcT.wrapK_nonneg (le_trans hlb.1 hx'.1.le) hx2) (auto ArcT.wrapK_lt _ (le_trans hlb.1 hx'.1.le)) (hinarc x hx)
      ⟨K % Q.interiorModel.W.n, by rw [hK, wrapK_nat hwn (by
                                         have : K < ((2 * Q.interiorModel.W.n : ℕ) : ℝ) := by grind
                                         exact_mod_cast this)]⟩
    have hu : ukey Q.interiorModel S R i_l j = x := by
      rw [auto ukey_eq_unwrap hM hF hfin hA.hil, hA.hl, hjx,
        auto unwrapK_wrapK hlb.1 _ hx'.1.le]
    obtain ⟨k, hk⟩ := auto (ArcT.brk_int_iff hinc hd1 (c₀ := cStart Q S R g h3 i_l) hx.1.le
      hx.2).2
    exact hnv' k hk
  · -- cuts
    rintro x hx ⟨c, hc, p₁, t₁, hA₁, he⟩
    obtain_j_3
    set s := (x - ukey Q.interiorModel S R i_l j) /
      (ukey Q.interiorModel S R i_l (j + 1) - ukey Q.interiorModel S R i_l j) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
    have hkm : kIdx (nk Q.interiorModel S R) g i_l + j < C.m := by omega
    -- the chain position
    obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hA₁.2.1 hA₁.2.2.1 hs0 hs1 (show ((p₁ : ℕ)) + t₁ =
        ((TourA.tourA C C.sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6 : ℕ)) + s by
        rw [← he, ← hfl, ← hfr]; ring)
    -- the interior position
    set p₂ := p % W.n with hp₂
    set t₂ := x - p with ht₂
    have hp₂n : p₂ < W.n := Nat.mod_lt _ hwn
    have ht₂0 : 0 ≤ t₂ := by grind
    have ht₂1 : t₂ < 1 := by grind
    have hpt : W.sidePt p₂ t₂ = (C.sideWalk C.sideBeta).sidePt
        (TourA.tourA C C.sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6) s := by
      rw [TourA.sidePt_tourA hkm, hv0, hv1, lerp_lerp]
      unfold Polygon.sidePt
      grind
    -- the sectors agree
    have hsec : ∀ y, sideLeft (C.sideWalk C.sideBeta)
        (TourA.tourA C C.sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6) s y →
        sideLeft W p₂ t₂ y := by
      intro y hy
      rcases hs0.lt_or_eq with hs0' | hs0'
      · -- inside a piece
        have ht₂0' : 0 < t₂ := by grind
        rw [TourA.sideLeft_tourA_edge hP hkm ⟨hs0', hs1⟩, hv0, hv1, ExtG.det_lerp_pair] at hy
        rw [Chazelle.Chain.sideLeft_edge (hM.nd p₂ hp₂n) ⟨ht₂0', ht₂1⟩]
        exact pos_of_mul_pos_right hy (show 0 < ukey Q.interiorModel S R i_l (j + 1) - p -
            (ukey Q.interiorModel S R i_l j - p) by linarith).le
      · -- at an inner host key
        have hxj : x = ukey Q.interiorModel S R i_l j := by
          grind
        have hj0 : 0 < j := by
          grind
        obtain ⟨P, hPn⟩ := auto corner_inner (g := g) (h3 := h3)
        have hP₂ : p₂ = P ∧ t₂ = 0 := auto Chazelle.Chain.sideKey_inj
        rw [← hs0', TourA.sideLeft_tourA_vtx (by omega) hkm
          (no_split X hg hgc harc hA hj0 hjd)] at hy
        grind
    have hin2 : sideInArc l r (p₂ + t₂) := by grind
    exact ⟨c, Or.inr ⟨hc, kept_of_attach X harc (by
          obtain ⟨y₀, a, b, hh, -, e⟩ := hF₁ hc
          exact ⟨y₀, a, b, hh.lt, e⟩) hp₂n ht₂0 ht₂1 hin2 (auto ExtG.attach_of_sector)⟩, p₂, t₂, auto ExtG.attach_of_sector, hwr⟩
  · -- faces
    intro x hx hv hfa
    obtain_j_3
    have hxj : ukey Q.interiorModel S R i_l j < x := by
      rcases hj1.lt_or_eq with h | h
      · omega
      · exfalso
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · grind
        · obtain ⟨K, hK⟩ := auto ukey_inner_int
          exact auto hv K
    set t₂ := x - p with ht₂
    have hfl2 : ⌊wrapK W.n x⌋₊ = p % W.n := by rw [hwr]; exact auto floor_add
    rw [show wrapK W.n x - ⌊wrapK W.n x⌋₊ = t₂ by grind, hfl2] at hfa
    rw [hfr, hfl]
    refine ExtG.faces_of_offset (c := ukey Q.interiorModel S R i_l (j + 1) - p -
      (ukey Q.interiorModel S R i_l j - p)) (by linarith) (fun δ => ?_) hVU hfa
    show Chazelle.Jordan.offset ((C.sideWalk C.sideBeta).vtx
        (TourA.tourA C C.sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6))
      ((C.sideWalk C.sideBeta).vtx
        ((TourA.tourA C C.sideBeta (kIdx (nk Q.interiorModel S R) g i_l + j) + 6 + 1) %
          (C.sideWalk C.sideBeta).n)) _ δ = _
    rwd [TourA.vtx_tourA, TourA.vtx_tourA_succ, hv0, hv1, ExtG.offset_lerp_pair]
    grind [Model.wa, Model.wb]
  · -- counted
    intro x hx _
    obtain ⟨j, p, hjd, -, -, -, -, -, hfl, -⟩ := pos_data X hg hgc harc hA hx
    rw [hfl]
    exact TourA.counted_tourA _
