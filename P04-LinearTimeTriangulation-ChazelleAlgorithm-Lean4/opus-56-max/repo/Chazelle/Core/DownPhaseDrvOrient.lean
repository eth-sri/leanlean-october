module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvKept
public import Chazelle.Core.DownPhaseRegionBox
public import Chazelle.Core.DownPhaseExtractMain
public import Chazelle.Core.DownPhaseExtractGeom

/-!
# Down-phase driver, X-R1 (part 2): the host polygon is counterclockwise

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, the host polygon
`H = hostPoly Q S R` (host points in increasing walk key order) has its interior on the left:
`orient H = 1` (`hostPoly_orient`), so the walk of the interior of `H` is `H` itself
(`interiorWalk_hostPoly`).

Proof: a horizontal ray from a point of `R` off the vertex heights leaves `R` on a host edge `i`
(`ray_hit`) that is an arc gap (a chord gap is at a vertex height), hence a piece of a walk edge
`p` of the interior walk of `Q`, traversed in the walk direction (`arcEdge_pair`); the offsets to
the left of walk edge `p` are interior to `Q` (`eventually_offset_orient`, `orient = 1`), near
the exit point they lie in `R ⊆ H.filled`, and they are offsets to the left of host edge `i`
(`ExtG.offset_lerp_pair`); `orient_eq_of_eventually` concludes.
-/

namespace Chazelle.Core.DownDrv

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (lerp)
open DownHost

/-- **An arc edge lies on one walk edge, in the walk direction.** -/
theorem arcEdge_pair (W : Polygon) {a b : ℝ} (ha0 : 0 ≤ a) (han : a < W.n) (hb0 : 0 ≤ b)
    (hbn : b < W.n) (hnv : ∀ k, k < W.n → ¬ sideInArc a b k) :
    ∃ p, p < W.n ∧ ∃ t'', a - p < t'' ∧ t'' ≤ 1 ∧ 0 ≤ a - p ∧
      hostPt W a = W.sidePt p (a - p) ∧ hostPt W b = W.sidePt p t'' := by
  set_p
  refine ⟨p, hpn, ?_⟩
  by_cases hlt : a < b
  · have_hbp
    refine ⟨b - p, by linarith, by linarith, by linarith, rfl, ?_⟩
    rcases hbp.lt_or_eq with hbp | hbp
    · have := hostPt_eq W (p := p) (t := b - p) (by linarith) (by linarith)
      grind
    · rw_b
  · refine ⟨1, by linarith, le_rfl, by linarith, rfl, ?_⟩
    rw [show b = 0 by
        by_contra h
        apply hnv 0 (by omega)
        grind [sideInArc], show 0 = ((0 : ℕ) : ℝ) + 0 by simp, hostPt_eq W le_rfl one_pos,
      Chazelle.Chain.sidePt_zero, sidePt_one, show p + 1 = W.n by
        by_contra h
        have hk : p + 1 < W.n := by omega
        grind [sideInArc], Nat.mod_self]

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- **The host polygon is counterclockwise.** -/
theorem hostPoly_orient :
    Mountain.orient (Q.hostPoly S R) = 1 := by
  set M := Q.interiorModel with hMdef
  have_hM
  have_hF
  have hH : (Q.hostPoly S R).Simple := auto hostPts_simple
  have X : Extract.Ctx Q S R := ⟨hQ, hFam, hne, hR⟩
  have h3 := X.three
  obtain_hWs
  obtain ⟨z, hzR, hzV⟩ := exists_mem_off_heights ((hM.sys S hF hfin).regionsIn_open subset_rfl hR) (Chazelle.Chain.regionsIn_nonempty hR)
    ((Finset.range Q.n).image fun i => (Q.vtx i).2)
  obtain ⟨s, -, i, i', hi, hi', rfl, lam, hlam, he, r, hr, hnear⟩ :=
    auto ray_hit hQ hFam hne hR hzR _ (Or.inl rfl)
  set P : Point := ((z.1 + 1 * s, z.2) : Point) with hPdef
  set A := hostPt M.W (hk M S R i) with hAdef
  set B := hostPt M.W (hk M S R ((i + 1) % nk M S R)) with hBdef
  -- the ends are at vertex heights, the exit point is not
  obtain ⟨ha⟩ := Extract.host_height X hi
  obtain ⟨hb⟩ := Extract.host_height X hi'
  have hlam' : lam ∈ Ioo 0 1 :=
    by grind
  -- the gap is an arc gap
  rcases gap_cases hM hF hfin hne hR (by grind) hi with ⟨a', b', harc, hsub⟩ | ⟨c, hc, p, p', t, t', hA,
      hB, hka, hkb, -⟩
  swap
  · exfalso
    obtain ⟨h, hh, x₁, x₂, rfl⟩ := hFam.2.2 c hc
    have hA' : A = M.W.sidePt p t := by rw [hAdef, hka, hostPt_eq M.W hA.2.1 hA.2.2.1]
    have hB' : B = M.W.sidePt p' t' := by rw [hBdef, hkb, hostPt_eq M.W hB.2.1 hB.2.2.1]
    grind [Polygon.SideAttach, hseg]
  have hb1 := hostKeys_bounds (hk_mem hM hF hfin hi)
  have hb2 := hostKeys_bounds (hk_mem hM hF hfin (by omega))
  obtain ⟨p, hp, t'', ht1, ht2, ht0, hAe, hBe⟩ := arcEdge_pair M.W hb1.1 hb1.2 hb2.1 hb2.2
    (by
      intro k hk hkin
      exact hk_gap hM hF hfin hi
        (Or.inr ⟨k, hk, rfl, a', b', harc, hsub k (Nat.cast_nonneg k) (by exact_mod_cast hk) hkin⟩)
        hkin)
  set τ₀ := hk M S R i - p with hτ₀
  -- the host edge as a piece of the walk edge
  have hHn : (Q.hostPoly S R).n = nk M S R := hostPoly_n
  have hvi' : (Q.hostPoly S R).vtx ((i + 1) % (Q.hostPoly S R).n) = B := by
    rw [hHn]; exact hostPoly_vtx (by omega)
  have hcpos : 0 < t'' - τ₀ := by linarith
  set t' := τ₀ + lam * (t'' - τ₀) with ht'
  have hoff : ∀ δ : ℝ, Chazelle.Jordan.offset ((Q.hostPoly S R).vtx i)
      ((Q.hostPoly S R).vtx ((i + 1) % (Q.hostPoly S R).n)) lam δ =
      Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
        (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' (δ * (t'' - τ₀)) := by
    intro δ
    rw [show (Q.hostPoly S R).vtx i = A from hostPoly_vtx hi, hvi', show A = M.W.sidePt p τ₀ from hAe, show B = M.W.sidePt p t'' from hBe]
    exact ExtG.offset_lerp_pair _ _ _ _ _ _
  -- the exit point
  have hP' : Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
      (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' 0 = P := by
    rw [← zero_mul (t'' - τ₀), ← hoff 0, Chazelle.Jordan.offset_zero, hostPoly_vtx hi, hvi', he]
  refine Mountain.orient_eq_of_eventually hH (show i < (Q.hostPoly S R).n by grind) hlam' (Or.inl rfl) ?_
  have hev := Mountain.eventually_offset_orient hWs hp (show t' ∈ Ioo 0 1 by
      constructor
      · have : 0 < lam * (t'' - τ₀) := mul_pos hlam'.1 hcpos; linarith
      · have : lam * (t'' - τ₀) < 1 * (t'' - τ₀) := mul_lt_mul_of_pos_right hlam'.2 hcpos
        linarith)
  rw [hWo] at hev
  filter_upwards [((Loc.tendsto_mul_const_nhdsGT hcpos).eventually hev), (show ∀ᶠ δ in 𝓝[>] 0, Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
      (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' (1 * (δ * (t'' - τ₀))) ∈
        ball P r by
      have hcont : Continuous fun δ : ℝ => Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
          (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' (1 * (δ * (t'' - τ₀))) :=
        (Chazelle.Jordan.continuous_offset _ _ _).comp (by fun_prop)
      have := hcont.tendsto 0
      rw [show Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
        (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' (1 * (0 * (t'' - τ₀))) = P by
          grind] at this
      exact (this.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).filter_mono
        nhdsWithin_le_nhds)] with δ hδ hball
  rw [one_mul, hoff]
  have hD : Chazelle.Jordan.offset (Q.interiorWalk.vtx p)
      (Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n)) t' (δ * (t'' - τ₀)) ∈ M.D := by
    have h1 := hδ.1
    rw [one_mul, hWf, hWb] at h1
    exact h1
  rw [one_mul] at hball
  exact (region_sub_intHost hQ hFam hne hR (auto hnear)).1

/-- **The walk of the interior of the host polygon is the host polygon.** -/
theorem interiorWalk_hostPoly :
    (Q.hostPoly S R).interiorWalk = Q.hostPoly S R := by
  grind [Mountain.orient, hostPoly_orient, Polygon.interiorWalk]
