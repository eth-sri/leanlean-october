module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExtractPiece

/-!
# WP-M (X, part 13): side `A` along an arc is contiguous

Along an arc of the region `R`, the chain edges of the host chain are consecutive walk edges of
side `A` of the tour (`tourA_arc`).  The tour of side `A` is split only at the tour start, which
is the top vertex when the slit leaves on side `A` (`sideBeta = true`).  That cannot be an inner
vertex of an arc (`top_not_inner`).  Otherwise the slit direction would be in the left sector of
the interior walk there, so points just above the top would lie in `R`, which lies below the top
(`region_below_top`).
-/

namespace Chazelle.Core.Extract

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw)
open Chazelle.Geometry (lerp)
open DownHost
open ArcT (wrapK)

variable {n a K i_l d j : ℕ} {l r : ℝ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
  {h3 : 3 ≤ nk Q.interiorModel S R}

/-- The previous index modulo `n`. -/
theorem prev_mod (hn : 0 < n) : ((a + 1) % n + n - 1) % n = a % n := by
  rw [← Nat.mod_add_mod a n 1]
  have hb := Nat.mod_lt a hn
  rcases Nat.lt_or_ge (a % n + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h, show a % n + 1 + n - 1 = a % n + n by omega, Nat.add_mod_right,
      Nat.mod_mod]
  · rw [show a % n + 1 = n by omega, Nat.mod_self, zero_add, auto Nat.mod_eq_of_lt]
    omega

/-- The integer part of a wrapped integer key. -/
theorem wrapK_nat (_hn : 0 < n) (hK : K < 2 * n) :
    wrapK n K = ((K % n : ℕ)) := by
  unfold wrapK
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by exact_mod_cast h)]
  · push Not at h
    have : n ≤ K := by exact_mod_cast h
    rwd [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt]
    push_cast [this]; ring

section
variable (X : Ctx Q S R)
include X

/-- **The corner at an inner host key**: the chain corner there is positively scaled from the
corner of the interior walk at the walk vertex. -/
theorem corner_inner
    (hA : ArcData Q.interiorModel S R l r i_l d) (hj0 : 0 < j) (hjd : j < d) :
    ∃ P, P < Q.interiorModel.W.n ∧
      P = wrapK Q.interiorModel.W.n (ukey Q.interiorModel S R i_l j) ∧
      (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j) =
        Q.interiorModel.W.vtx P ∧
      ∀ y, sideLeftOf ((hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + (j - 1)))
          ((hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j))
          ((hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + j + 1)) y ↔
        sideLeft Q.interiorModel.W P 0 y := by
  have hM := X.walkAx
  have hF := X.hFam.2.1
  have hfin := X.hFam.1
  have hdN := hA.hdN
  have hb0 := hostKeys_bounds (hk_mem hM hF hfin hA.hil)
  have hn : 0 < Q.interiorModel.W.n := by
    exact_mod_cast (lt_of_le_of_lt hb0.1 hb0.2)
  obtain ⟨K, hK⟩ := ukey_inner_int X hA hj0 hjd
  obtain ⟨p, hpn, hp1, hp2, hv0, hv1, -⟩ := auto piece (g := g) (h3 := h3)
  obtain ⟨p', hpn', hp1', hp2', hv0', hv1', -⟩ :=
    piece (g := g) (h3 := h3) X hA (show j - 1 < d by omega)
  have hlt := auto ukey_mono hM hF hfin hA.hil (Nat.lt_succ_self j)
  have hlt' := auto ukey_mono hM hF hfin hA.hil (show j - 1 < j by omega)
  obtain ⟨hpK, hp'K⟩ := auto piece_inner K
  have hkm1 : kIdx (nk Q.interiorModel S R) g i_l + (j - 1) + 1 =
      kIdx (nk Q.interiorModel S R) g i_l + j := by omega
  rw [hkm1, Nat.sub_add_cancel hj0] at hv1'
  set k := kIdx (nk Q.interiorModel S R) g i_l + j with hkdef
  set v := (hostChain Q S R g h3).vertex k with hvdef
  set W := Q.interiorModel.W with hW
  have hv : v = W.vtx (p % W.n) := by
    grind
  have hτ₁ : 0 < ukey Q.interiorModel S R i_l (j + 1) - p := by grind
  have hnext : (hostChain Q S R g h3).vertex (k + 1) - v =
      (ukey Q.interiorModel S R i_l (j + 1) - p) • (W.vtx ((p % W.n + 1) % W.n) - v) := by
    rw [hv1, hv0, hK, hpK, sub_self, ExtG.lerp_sub_lerp, sub_zero,
      Chazelle.Geometry.lerp_zero]
  have hτ₀ : 0 < 1 - (ukey Q.interiorModel S R i_l (j - 1) - p') := by
    grind
  have hprev : (hostChain Q S R g h3).vertex (kIdx (nk Q.interiorModel S R) g i_l + (j - 1)) - v =
      (1 - (ukey Q.interiorModel S R i_l (j - 1) - p')) • (W.vtx (p' % W.n) - v) := by
    rw [hv0', show v = lerp (W.vtx (p' % W.n)) (W.vtx ((p' % W.n + 1) % W.n)) 1 by
        grind, ExtG.lerp_sub_lerp, Chazelle.Geometry.lerp_one]
    apply Prod.ext <;> simp <;> ring
  refine ⟨p % W.n, Nat.mod_lt _ hn, ?_, hv, fun y => ?_⟩
  · grind [wrapK_nat]
  · rw [Chazelle.Chain.sideLeft_zero, show (p % W.n + W.n - 1) % W.n = p' % W.n by
        grind [prev_mod], ← hv]
    exact ExtG.sideLeftOf_scale hτ₀ hτ₁ hprev hnext

/-- **The top vertex is not an inner vertex of an arc when the slit leaves on side `A`.** -/
theorem top_not_inner
    (harc : Q.interiorModel.IsArc S R l r) (hA : ArcData Q.interiorModel S R l r i_l d)
 (hj0 : 0 < j) (hjd : j < d)
    (hT : kIdx (nk Q.interiorModel S R) g i_l + j = (hostChain Q S R g h3).topIdx)
    (hb : (hostChain Q S R g h3).sideBeta = true) : False := by
  have hdN := hA.hdN
  obtain ⟨hWs, hWb, hWf, hWo⟩ := FactsInterior.interiorWalk_spec X.hQ
  obtain ⟨P, hPn, hPkey, hvP, hsec⟩ := auto corner_inner (g := g) (h3 := h3)
  set C := hostChain Q S R g h3 with hC
  set W := Q.interiorModel.W with hW
  set k := kIdx (nk Q.interiorModel S R) g i_l + j with hkdef
  set v := C.vertex k with hvdef
  -- the slit direction is in the left sector
  have htop : C.top = v := by
    grind [Chain.top]
  have hslit : sideLeftOf (C.vertex (kIdx (nk Q.interiorModel S R) g i_l + (j - 1))) v (C.vertex (k + 1)) C.slitTop := by
    grind [sideLeftOf]
  have hup : ∀ ε : ℝ, 0 < ε → sideLeft W P 0 (v + ε • (C.slitTop - v)) := by
    intro ε hε
    rw [← hsec]
    unfold sideLeftOf at hslit ⊢
    rw [add_sub_cancel_left]
    have := BoxT.sideCcw_smul one_pos hε one_pos (C.vertex (k + 1) - v) (C.slitTop - v)
      (C.vertex (kIdx (nk Q.interiorModel S R) g i_l + (j - 1)) - v)
    rw [one_smul, one_smul] at this
    grind
  -- the vertex position is inside the arc
  have hin := (hA.inner j hj0 hjd).2
  rw [← show P + 0 = hk Q.interiorModel S R ((i_l + j) % nk Q.interiorModel S R) by
      rw [add_zero, hPkey, auto wrapK_ukey X.walkAx X.hFam.2.1 X.hFam.1 hA.hil]] at hin
  obtain ⟨r₀, hr₀, hnear⟩ := Loc.near_sub_region X.hQ X.hFam.2.1 X.hFam.1 hPn le_rfl zero_lt_one (harc.2.2.2.2.2.1 _ hin) X.hR (by
      filter_upwards [cyc_open hin, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s h1 hs1
      rw [zero_add, sub_zero, mul_one]
      rw [add_zero] at h1
      exact harc.2.2.2.2.2.2 P s hPn hs1.1 hs1.2 h1)
  obtain ⟨rC, hrC, hclean⟩ := FactsInterior.clean hWs hWo hPn le_rfl zero_lt_one
  have hvP' : W.sidePt P 0 = v := by rw [Chazelle.Chain.sidePt_zero, ← hvP]
  -- a point just above the top in `R`
  have hrad : v.2 < C.radius := by rw [← htop]; exact C.top_snd_lt_radius
  set ε := min r₀ rC / (2 * (C.radius - v.2)) with hε
  have hε0 : 0 < ε := div_pos (lt_min hr₀ hrC) (by linarith)
  set y := v + ε • (C.slitTop - v) with hy
  have hy2 : y.2 = v.2 + ε * (C.radius - v.2) := by
    show (v + ε • (C.slitTop - v)).2 = _
    rfl
  have hpos : 0 < ε * (C.radius - v.2) := mul_pos hε0 (by linarith)
  have hdist : dist y v = min r₀ rC / 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show y.1 = v.1 by
        show (v + ε • (C.slitTop - v)).1 = _
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        grind [Chain.slitTop], hy2, sub_self, abs_zero,
      show v.2 + ε * (C.radius - v.2) - v.2 = ε * (C.radius - v.2) by ring,
      abs_of_pos hpos, max_eq_right hpos.le, hε]
    grind
  have hybC : y ∈ ball (W.sidePt P 0) rC := by
    rw [hvP', mem_ball, hdist]; grind
  have := region_below_top (g := g) (h3 := h3) X.hQ X.hFam X.hne X.hR y (hnear y (by rw [hvP', mem_ball, hdist]; grind) (by
        grind [Polygon.interiorModel]))
  grind

/-- **No split of side `A` inside an arc.** -/
theorem no_split (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g)
    (harc : Q.interiorModel.IsArc S R l r) (hA : ArcData Q.interiorModel S R l r i_l d)
 (hj0 : 0 < j) (hjd : j < d) :
    kIdx (nk Q.interiorModel S R) g i_l + j ≠
      TourA.sA (hostChain Q S R g h3) (hostChain Q S R g h3).sideBeta := by
  set C := hostChain Q S R g h3
  have_hwrap
  have hm : C.m = nk Q.interiorModel S R - 1 := rfl
  have hTm := C.topIdx_le
  unfold TourA.sA
  rcases C.sideS_mod C.sideBeta with ⟨hs⟩ | ⟨hs, hT0, -⟩
  all_goals grind [top_not_inner]

/-- **Side `A` along an arc is contiguous.** -/
theorem tourA_arc (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g)
    (harc : Q.interiorModel.IsArc S R l r) (hA : ArcData Q.interiorModel S R l r i_l d)
 (hj : j < d) :
    TourA.tourA (hostChain Q S R g h3) (hostChain Q S R g h3).sideBeta
        (kIdx (nk Q.interiorModel S R) g i_l + j) =
      TourA.tourA (hostChain Q S R g h3) (hostChain Q S R g h3).sideBeta
        (kIdx (nk Q.interiorModel S R) g i_l) + j := by
  set C := hostChain Q S R g h3
  have_hwrap
  have hm : C.m = nk Q.interiorModel S R - 1 := rfl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show kIdx (nk Q.interiorModel S R) g i_l + (j + 1) =
      kIdx (nk Q.interiorModel S R) g i_l + j + 1 by ring,
      auto TourA.tourA_succ
        _
        (show kIdx (nk Q.interiorModel S R) g i_l + j + 1 ≠ _ from
          no_split X hg hgc harc hA (by omega) hj),
      auto ih]
    ring
