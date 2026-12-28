module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseHostChain
public import Chazelle.Core.DownPhaseLocal

/-!
# WP-M (X, part 8): a region lies below its highest host point

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, every point of `R` is
at most as high as the highest walk point of a host key of `R` (`region_below`).

Proof: a point `z` of `R` above that level is moved slightly up to a height that is no vertex
height.  The walk axiom `reach` then gives a horizontal segment from it to a walk position `x`.
The segment avoids all chords (they are at vertex heights), so it lies in `R`.  So `x` is not a
cut and lies inside an arc of `R` (`Loc.near_sub_region`).  Its walk point lies on a piece of that
arc between two consecutive host keys (`arc_piece`), so it is at most as high as one of their
walk points, a contradiction.
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc freeIn regionsIn)
open Chazelle.Visibility (hseg)
open ArcT (wrapK)

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- **A region lies below its highest host point.** -/
theorem region_below (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ Q.interiorModel.regions S) {Y : ℝ}
    (hY : ∀ i, i < nk Q.interiorModel S R →
      (hostPt Q.interiorModel.W (hk Q.interiorModel S R i)).2 ≤ Y) :
    ∀ z ∈ R, z.2 ≤ Y := by
  set M := Q.interiorModel with hMdef
  have_hM
  have_hF
  intro z hzR
  by_contra hzY
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ((hM.sys S hF hfin).regionsIn_open subset_rfl hR) z hzR
  -- a height avoiding all vertex heights
  set V := (Finset.range Q.n).image (fun i => (Q.vtx i).2) ∪
    (Finset.range M.W.n).image fun i => (M.W.vtx i).2
  obtain ⟨η, ⟨hη0, hηρ⟩, hηV⟩ : ∃ η ∈ Ioo 0 ρ, η ∉ (V.image (· - z.2) : Set ℝ) :=
    ((Set.Ioo_infinite hρ).sdiff (Finset.finite_toSet _)).nonempty
  have hVy : ∀ y ∈ V, z.2 + η ≠ y := by
    grind
  set_z_3
  have hvQ : ∀ i, i < Q.n → z'.2 ≠ (Q.vtx i).2 := by grind
  -- the chords are at vertex heights
  have hch : ∀ c ∈ S, ∀ w ∈ c, w.2 ≠ z'.2 := by
    intro_c
  -- the segment to the walk
  obtain ⟨s, hs, hseg, p, hp, t, ht, hpt, -⟩ := auto hM.reach z' (Chazelle.Chain.regionsIn_subset hR hz'R).1
  have hsegR : ∀ s' ∈ Ico 0 s, ((z'.1 + s', z'.2) : Point) ∈ R := by
    have hT : IsPreconnected ((fun s' : ℝ => ((z'.1 + s', z'.2) : Point)) '' Ico 0 s) :=
      isPreconnected_Ico.image _ (by fun_prop)
    have hsub := Chazelle.Chain.subset_regionsIn_of_inter hR hT (by grind [freeIn])
      ⟨z', ⟨0, by grind, by grind⟩, hz'R⟩
    grind
  -- the walk position is not a cut
  have hncut : ¬ M.IsCut S (p + t) := by
    rintro ⟨c, hc, q, u, hA, e⟩
    obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hA.2.1 hA.2.2.1 ht.1.le ht.2 e.symm
    exact auto hch c hc _ hA.2.2.2.1
  obtain ⟨X, hX, a, b, harc, hin⟩ := auto hM.arc_around
  -- the region faced there is `R`
  obtain ⟨r0, hr0, hnear⟩ := Loc.near_sub_region hQ hF hfin hp ht.1.le ht.2 hncut hX (by
      have h1 := (Loc.tendsto_mul_const_nhdsGT (show 0 < 1 - t by linarith [ht.2])).eventually
        (cyc_open hin)
      filter_upwards [h1, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s h1 hs1
      have hs0 : 0 < s := hs1.1
      refine harc.2.2.2.2.2.2 p _ hp (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2, hs1.2]) ?_
      grind)
  have hXR : X = R := by
    set s' := s - min s r0 / 2 with hs'd
    have hX' := hnear _ (by
        rw [hpt, Metric.mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, sub_self, abs_zero]
        grind) (Chazelle.Chain.regionsIn_subset hR (hsegR s' ⟨by grind, by grind⟩)).1
    rcases_regionsIn_eq_or_disjoint
  subst hXR
  -- the walk point lies on a piece of the arc
  obtain ⟨i_l, d, hA⟩ := auto arc_keys
  set N := nk M S X
  set n := (M.W.n : ℝ)
  have hb : ∀ i, i < N → 0 ≤ hk M S X i ∧ hk M S X i < n := fun i hi =>
    hostKeys_bounds (auto hk_mem)
  have hab := (WalkAx.arc_cuts hne harc).2.2
  have hlb := hA.hl ▸ hb _ hA.hil
  have hrb := hA.hr ▸ hb _ (Nat.mod_lt _ (by have := hA.hdN; omega))
  have hxb : 0 ≤ p + t ∧ p + t < n := by
    refine ⟨by grind, ?_⟩
    have : ((p + 1 : ℕ)) ≤ (M.W.n : ℝ) := by exact_mod_cast hp
    grind
  have hu0 : ukey M S X i_l 0 = a := by rw [ukey_zero hA.hil, hA.hl]
  have hxu := (cyc_unwrap hlb hlb hrb hxb (by grind [unwrapK])).1 hin
  rw [unwrapK_self] at hxu
  set xx := unwrapK n a (p + t) with hxx
  have hxd : xx < ukey M S X i_l d := by rw [hA.hud]; grind
  have hd0 := hA.hd0
  -- the piece containing `xx`
  have_hex
  have hjd : j < d := by
    by_contra h; have := Nat.find_min' hex (show xx < ukey M S X i_l (d - 1 + 1) by
      rwa [Nat.sub_add_cancel hA.hd0])
    omega
  have_hj0
  obtain ⟨q, -, -, -, hq⟩ := auto arc_piece
  have e1 := hq xx hj0 hj1.le
  have e2 := hq _ le_rfl (ukey_mono hM hF hfin hA.hil (Nat.lt_succ_self j) (by
    have := hA.hdN; omega)).le
  have e3 := hq _ (ukey_mono hM hF hfin hA.hil (Nat.lt_succ_self j) (by
    have := hA.hdN; omega)).le le_rfl
  rw [wrapK_ukey hM hF hfin hA.hil (by have := hA.hdN; omega)] at e2
  rw [wrapK_ukey hM hF hfin hA.hil (by have := hA.hdN; omega)] at e3
  have hY1 := hY _ (Nat.mod_lt (i_l + j) (show 0 < N by have := hA.hdN; omega))
  have hY2 := hY _ (Nat.mod_lt (i_l + (j + 1)) (show 0 < N by have := hA.hdN; omega))
  rw [e2] at hY1
  rw [e3] at hY2
  rw [show hostPt M.W (wrapK n xx) = M.W.sidePt p t by
      rw [wrapK_unwrapK hxb, hostPt_eq M.W ht.1.le ht.2], hpt] at e1
  have hy : z'.2 = (Chazelle.Geometry.lerp (M.W.vtx (q % M.W.n))
      (M.W.vtx ((q % M.W.n + 1) % M.W.n)) (xx - q)).2 := by grind
  simp only [Chazelle.Geometry.lerp_snd] at hy hY1 hY2
  set u := (M.W.vtx (q % M.W.n)).2
  set v := (M.W.vtx ((q % M.W.n + 1) % M.W.n)).2
  rcases le_total u v with huv | huv
  · have : (xx - q) * (v - u) ≤ (ukey M S X i_l (j + 1) - q) * (v - u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have : (xx - q) * (v - u) ≤ (ukey M S X i_l j - q) * (v - u) :=
      mul_le_mul_of_nonpos_right (by linarith) (by linarith)
    linarith
