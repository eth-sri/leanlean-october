module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreComplete

/-!
# WP-E, Lemma 3.2 part 8b: the validity check accepts good chords from inside a walk edge

The companion of `valid_complete` for a candidate position inside a walk edge (parameter in
`(0, 1)`): if the admissible chord `e ∉ S` leaves the point in direction `σ` (into the left side
of the edge) and its open part lies in the region `R` of `S`, then the key of the position is
strictly inside an arc of `R`.  The key is not a cut: a chord of `S` attached there runs in the
direction `-σ` (it avoids the ray, `attached_opposite`), and the two horizontal directions cannot
both point into the open left side of the edge (`interior_sides`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open Chazelle.Visibility (rayPt)
open Sweep

variable {p : ℕ} {t σ s T : ℝ} {R e : Set Point}

variable {M : Model}

/-- Inside a walk edge, the two horizontal directions do not both point into the left side. -/
theorem interior_sides (hM : WalkAx M) (hp : p < M.W.n) (ht0 : 0 < t)
    (ht1 : t < 1)
    (h1 : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ s))
    (h2 : sideLeft M.W p t (rayPt (M.W.sidePt p t) (-σ) s)) : False := by
  rw [Chazelle.Chain.sideLeft_edge (hM.nd p hp) (by grind)] at h1 h2
  unfold Polygon.sidePt at h1 h2
  simp only [det, Visibility.rayPt, Geometry.lerp_fst, Geometry.lerp_snd] at h1 h2
  nlinarith

/-- **The validity check accepts a good chord from inside a walk edge.** -/
theorem valid_complete_int (hGM : M.GoodModel) {Q : Polygon} {S : Set (Set Point)}
    (hFam : M.ChordFamily Q S) (hne : S.Nonempty) (hR : R ∈ M.regions S)
 (he : e ∈ M.Adm) (heS : e ∉ S) (heR : e ∩ M.D ⊆ R)
    (hp : p < M.W.n) (ht0 : 0 < t) (ht1 : t < 1) (hσ : σ = 1 ∨ σ = -1)
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1)) (hT : 0 < T)
    (heq : e = chordOf (M.W.sidePt p t) σ T)
    (hdom : ∀ s, 0 < s → s < T → rayPt (M.W.sidePt p t) σ s ∈ M.D) :
    ∃ a b, M.IsArc S R a b ∧ sideInArc a b (p + t) := by
  have hM := walkAx_of_goodModel hGM
  set_w
  have hnot : ∀ c ∈ S, ∀ s, 0 < s → s < T → rayPt w σ s ∉ c :=
    fun c hc => ray_not_mem_of_chord hM hFam.2.1 hFam.1 he heS hσ hT heq hdom hc
  have hav : ∀ c ∈ S, ∀ᶠ s in 𝓝[>] 0, rayPt w σ s ∉ c := by
    intro c hc
    filter_upwards_self_mem_nhdsWithin
    grind
  by_cases hcut : M.IsCut S (p + t)
  · exfalso
    obtain ⟨c, hc, p', t', hA', hkey⟩ := hcut
    obtain ⟨hpp, htt⟩ := sideKey_inj ht0.le ht1 hA'.2.1 hA'.2.2.1 hkey
    rw [← hpp, ← htt] at hA'
    obtain ⟨d, hd, -, -, hcd⟩ := attached_opposite hM (hFam.2.1 hc) hA' hσ (hav c hc)
    obtain ⟨r, hr, hloc⟩ := hA'.2.2.2.2
    set s := min d r / 2 with hs
    have_hs0
    have hsr : s < r := by grind
    have h2 := auto hloc _ (hcd s hs0 (by linarith [min_le_left d r])) _ (by rw [auto dist_rayPt _ _ hs0.le]; omega)
    have h1 := (sideLeft_rayPt_iff _ p t σ one_pos hs0).1 hsec
    grind [interior_sides]
  · obtain ⟨X, hX, l, r, harc, hin⟩ := hM.arc_around hFam.2.1 hFam.1 hne hcut
    obtain ⟨s⟩ := ((auto ray_mem_region_of_arc hGM hFam hX hp ht0.le).and (by
        filter_upwards_self_mem_nhdsWithin
        refine heR ⟨?_, hdom s hs hsT.2⟩
        rw [heq]; exact auto (mem_chordOf hσ hT.le).2)).exists
    rcases_regionsIn_eq_or_disjoint
