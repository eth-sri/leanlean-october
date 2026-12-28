module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreValid

/-!
# WP-E, Lemma 3.2 part 8: the validity checks accept the good chords

The search accepts a candidate walk vertex `(p, 0)` and direction `σ` only if one of the checks
of `RestoreValid` passes.  For completeness, the checks must accept the vertex chords of the full
map that split the region well.

* `cut_dichotomy`: at a walk vertex with a chord `c` attached that avoids the ray, the ray is
  strictly counterclockwise from the next walk edge or strictly clockwise from the previous one
  (the dichotomy inside `Sweep.hit_mem_arcSet`).
* `ray_not_mem_of_chord`: the ray along an admissible chord `e ∉ S` meets no chord of `S` in the
  domain.
* `valid_complete`: if the admissible chord `e ∉ S` leaves the walk vertex `(p, 0)` in direction
  `σ` (in its left sector) and its open part lies in the region `R` of `S`, then either the key `p`
  is inside an arc of `R`, or an arc of `R` begins at `p` and `σ` is strictly counterclockwise
  from the next edge, or an arc of `R` ends at `p` and `σ` is strictly clockwise from the previous
  edge; and no chord of `S` contains ray points near the vertex.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn TouchesIn sideLeft_zero sideCcw_smul sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (point_ext lerp_fst lerp_snd)
open Chazelle.Jordan (offset SectorSide)
open Sweep

variable {c e R : Set Point} {p : ℕ} {τ σ T : ℝ} {S : Set (Set Point)}

variable {M : Model}

section
variable (hM : WalkAx M)
include hM

/-- **The dichotomy at a cut vertex.** -/
theorem cut_dichotomy (hc : c ∈ M.Adm) (hp : p < M.W.n)
    (hA : M.W.SideAttach c p 0) (hτ : τ = 1 ∨ τ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ 1))
    (hav : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c) :
    0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)) ∨
      0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) := by
  have hne := hM.nd p hp
  obtain ⟨d, hd, -, hcD, -⟩ := auto attached_opposite
  have_hwv
  have_hsecv
  have hdp : sideCcw (b - v) ((τ, 0) : Point) (a - v) := by
    have := (hsecv _).1 hsec
    rwa [hwv, rayPt_sub, one_smul] at this
  have hBdm : ¬ (sideCross (b - v) ((-τ, 0) : Point) = 0 ∧
      0 < sideDot (b - v) ((-τ, 0) : Point)) := by
    rintro ⟨h1, h2⟩
    simp only [sideCross, sideDot, Prod.fst_sub, Prod.snd_sub] at h1 h2
    set k := -(τ * (b.1 - v.1)) with hk
    have hk0 : 0 < k := by grind
    set s := min d k / 2 with hs
    have_hs0
    apply hM.trace p hp (s / k) (div_nonneg hs0.le hk0.le) (auto (div_le_one hk0).2)
    grind [Polygon.sidePt]
  rcases hdp with ⟨-, h2, -⟩ | ⟨-, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, h3⟩
  · grind
  · omega
  · grind
  · rcases lt_trichotomy (sideCross (b - v) ((τ, 0) : Point)) 0 with h4 | h4 | h4
    · exact Or.inr (auto cross_dir_aux)
    all_goals grind [sideCross, sideDot]

/-- The ray along an admissible chord `e ∉ S` from its end meets no chord of `S` in the domain
(two distinct chords of a chord system meet only off the domain). -/
theorem ray_not_mem_of_chord (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (he : e ∈ M.Adm) (heS : e ∉ S) {z : Point}
    (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T) (heq : e = chordOf z σ T)
    (hdom : ∀ t, 0 < t → t < T → rayPt z σ t ∈ M.D) (hc : c ∈ S) :
    ∀ t, 0 < t → t < T → rayPt z σ t ∉ c := by
  intro t ht htT hmem
  have he' : rayPt z σ t ∈ e := by
    rw [heq]; exact auto (mem_chordOf hσ hT.le).2
  exact auto (hM.sys (insert e S) (insert_subset he hS) (hfin.insert e)).inter_subset_compl (mem_insert_of_mem e hc) (mem_insert e S) _ _
    (hdom t ht htT)

end

/-- **The validity checks accept a good chord.** -/
theorem valid_complete (hGM : M.GoodModel) {Q : Polygon}
    (hFam : M.ChordFamily Q S) (hne : S.Nonempty) (hR : R ∈ M.regions S)
 (he : e ∈ M.Adm) (heS : e ∉ S) (heR : e ∩ M.D ⊆ R)
    (hp : p < M.W.n) (hσ : σ = 1 ∨ σ = -1)
    (hsec : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) σ 1)) (hT : 0 < T)
    (heq : e = chordOf (M.W.sidePt p 0) σ T)
    (hdom : ∀ t, 0 < t → t < T → rayPt (M.W.sidePt p 0) σ t ∈ M.D) :
    (∀ c ∈ S, ∀ t, 0 < t → t < T → rayPt (M.W.sidePt p 0) σ t ∉ c) ∧
    ((∃ a b, M.IsArc S R a b ∧ sideInArc a b (p + 0)) ∨
      (∃ b, M.IsArc S R (p + 0) b ∧
        0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((σ, 0))) ∨
      (∃ a, M.IsArc S R a (p + 0) ∧
        0 < sideCross ((σ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p))) := by
  have hM := walkAx_of_goodModel hGM
  have hS := hFam.2.1
  have hnot : ∀ c ∈ S, ∀ t, 0 < t → t < T → rayPt (M.W.sidePt p 0) σ t ∉ c :=
    fun c hc => ray_not_mem_of_chord hM hS hFam.1 he heS hσ hT heq hdom hc
  refine ⟨hnot, ?_⟩
  -- the ray points are in `R`
  have same : ∀ X ∈ M.regions S, (∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) σ s ∈ X) →
      X = R := by
    intro X hX hev
    obtain ⟨s⟩ := (hev.and (by
        filter_upwards_self_mem_nhdsWithin
        refine heR ⟨?_, hdom s hs hsT.2⟩
        rw [heq]; exact (mem_chordOf hσ hT.le).2 (by grind))).exists
    rcases_regionsIn_eq_or_disjoint
  have hav : ∀ c ∈ S, ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) σ s ∉ c := by
    intro c hc
    filter_upwards_self_mem_nhdsWithin
    grind
  by_cases hcut : M.IsCut S (p + 0)
  · obtain ⟨c, hc, hA⟩ := attach_of_cut hcut
    obtain ⟨U, V, l, r, hU, hV, -, harcU, harcV, -⟩ := hM.attach_face hS hFam.1 hc hA
    rcases cut_dichotomy hM (hS hc) hp hA hσ hsec (hav c hc) with h | h
    · have hin := ray_mem_region_after hGM hFam hU hp harcU hc hA hσ hsec
        (by grind) h
      grind
    · have hin := auto ray_mem_region_before'
      grind
  · obtain ⟨X, hX, l, r, harc, hin⟩ := hM.arc_around hS hFam.1 hne hcut
    have hev := ray_mem_region_of_arc hGM hFam hX hp le_rfl one_pos harc hin hσ hsec
    grind
