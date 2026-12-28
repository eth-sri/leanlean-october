module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTestOK
public import Chazelle.Core.RestoreMath
public import Chazelle.Core.RestoreTHoleMath

/-!
# WP-E, Lemma 3.2 part 14: the good candidate of the search

The search of Lemma 3.2 looks for a walk vertex `X` and a direction `σ` whose ray starts into the
left sector at `X` and whose chord up to the first exit splits the region well (`GoodCand`).
`exists_good`: under the hypotheses of `FindOK`'s completeness (`FullDegLe D`, more than `D`
exit chords), such a candidate exists: Lemma 3.3 (`exists_step`) gives a chord of the full map
splitting the region well, and a full chord is the ray segment from a walk vertex.

* `full_ray`: a full chord is the chord of the ray from a walk vertex, and every proper position
  of that vertex is a vertex position.
* `good_of_full`: the good candidate of a full chord splitting a region well.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open SweepPrim (candIdx)

variable {Q : Polygon} {i D : ℕ} {e R : Set Point} {S : Set (Set Point)}

variable {M : Model}

/-- **A good candidate** of the search for the region `R` of `S`: a walk vertex `X` and a
direction `σ` into its left sector whose ray first leaves the domain at `T`, with an admissible
chord splitting `R` well. -/
def GoodCand (M : Model) (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (X : WPos)
    (σ T : ℝ) : Prop :=
  X.hgt = 0 ∧ X.edge < M.W.n ∧ (σ = 1 ∨ σ = -1) ∧ 0 < T ∧
    sideLeft M.W X.edge 0 (rayPt (M.pos Q X) σ 1) ∧
    (∀ t, 0 < t → t < T → rayPt (M.pos Q X) σ t ∈ M.D) ∧ rayPt (M.pos Q X) σ T ∉ M.D ∧
    chordOf (M.pos Q X) σ T ∈ M.Adm ∧ SplitsWell M S R (chordOf (M.pos Q X) σ T)

theorem iv_iv (hi : i < Q.n) : IOrc.iv Q (IOrc.iv Q i) = i := by
  grind [IOrc.iv]

section
variable (hGM : M.GoodModel) (he : e ∈ M.Full)
include hGM he

/-- **A full chord is the chord of the ray from a walk vertex** `p`; every proper position of
the vertex is a vertex position. -/
theorem full_ray :
    ∃ p, p < M.W.n ∧ ∃ σ T : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < T ∧
      (∀ t, 0 < t → t < T → rayPt (M.W.vtx p) σ t ∈ M.D) ∧ rayPt (M.W.vtx p) σ T ∉ M.D ∧
      e = chordOf (M.W.vtx p) σ T ∧
      (∀ p' t', p' < M.W.n → 0 ≤ t' → t' < 1 → M.W.sidePt p' t' = M.W.vtx p → t' = 0) ∧
      ∀ C : Chain, M = C.model → 6 ≤ p ∧ p ≤ 2 * C.m + 6 := by
  rcases hGM with ⟨C, hP, rfl⟩ | ⟨Q, hQ, rfl⟩
  · obtain ⟨k, σ, hk, hσ, hfree, rfl⟩ := he
    have_hn_2
    have cv := (SweepPrim.cand_vertex C C.sideBeta hk).1
    have hv : C.model.W.vtx (candIdx C.m (C.sideS C.sideBeta) k + 6) = C.vertex k := by
      show (C.sideWalk C.sideBeta).vtx _ = _
      rw [C.sideWalk_vtx_tour _ cv.1, Chain.sideTour, cv.2]
    refine ⟨candIdx C.m (C.sideS C.sideBeta) k + 6, by omega, σ, C.chordParam k σ, hσ,
      auto C.chordParam_pos, fun t h0 h1 => ?_, ?_, ?_, fun p' t' hp' h0 h1 hpt => ?_,
      fun C' hC' => ?_⟩
    · rw [hv]; exact C.openChordSet_subset_dom hk hσ hfree ⟨t, by grind, rfl⟩
    · rw [hv]; exact C.chordEnd_not_mem_dom hk hσ hfree
    · rw [hv, C.chordSet_eq_hseg, chordOf, Chain.chordEnd, rayPt_fst]
    · rw [hv] at hpt
      exact (auto chain_vertex_positions).1
    · have e2 : C'.model.W.n = 2 * C'.m + 7 := C'.sideWalk_n _
      grind
  · obtain ⟨i, σ, hi, hσ, hdir, rfl⟩ := he
    have hn : Q.interiorModel.W.n = Q.n := IOrc.mi_n
    have hp := IOrc.iv_lt hi
    have hv : Q.interiorModel.W.vtx (IOrc.iv Q i) = Q.vtx i := by
      show Q.interiorWalk.vtx _ = _
      rw [IOrc.iw_vtx hp, iv_iv hi]
    refine ⟨IOrc.iv Q i, by omega, σ, Visibility.chordParam Q i σ, hσ,
      auto Visibility.chordParam_pos, fun t h0 h1 => ?_, ?_, ?_,
      fun p' t' hp' h0 h1 hpt => ?_, fun C hC => ?_⟩
    · rw [hv]; exact Visibility.openChordSet_subset_interior hQ hi hdir ⟨t, by grind, rfl⟩
    · rw [hv]
      exact fun h => h.2 (auto Visibility.chordEnd_mem_boundary)
    · rw [hv, Visibility.chordSet_eq_hseg, chordOf, Visibility.chordEnd, rayPt_fst]
    · have hWs : Q.interiorModel.W.Simple := (FactsInterior.interiorWalk_spec hQ).1
      have := auto FactsInterior.pos_unique hWs hp' _ h0 h1 le_rfl zero_lt_one
        (hpt.trans (Chazelle.Chain.sidePt_zero _ _).symm)
      grind
    · have := congrArg (fun M : Model => M.counted 0) hC
      simp [Polygon.interiorModel, Chain.model] at this

/-- **The good candidate of a full chord**, with its attachments and its vertex. -/
theorem good_of_full'
    (hsw : SplitsWell M S R e) :
    ∃ X σ T, GoodCand M Q S R X σ T ∧ M.W.SideAttach (chordOf (M.pos Q X) σ T) X.edge 0 ∧
      (∃ po tq, M.W.SideAttach (chordOf (M.pos Q X) σ T) po tq ∧
        M.W.sidePt X.edge 0 ≠ M.W.sidePt po tq) ∧
      ∃ p, (∀ C : Chain, M = C.model → 6 ≤ p ∧ p ≤ 2 * C.m + 6) ∧ M.pos Q X = M.W.vtx p := by
  obtain ⟨p, hp, σ, T, hσ, hT, hdom, hout, rfl, hvtx, hrange⟩ := full_ray hGM he
  set v := M.W.vtx p with hvdef
  have hadm := full_subset_adm hGM he
  obtain ⟨a, b, hab, hseg', hy, -, ⟨⟨pa⟩, -⟩, ⟨⟨pb⟩, -⟩⟩ := (walkAx_of_goodModel hGM).ends _ hadm
  -- the vertex is an end of the segment
  have hw1 : (rayPt v σ T).1 ≠ v.1 := by
    grind
  have hvab : v = a ∨ v = b := by
    obtain ⟨ey⟩ := Merge.hseg_inj min_le_max (show chordOf v σ T = hseg a.2 (min a.1 b.1) (max a.1 b.1) by
        rw [hseg', Visibility.segment_horizontal_eq_hseg hy])
    grind
  -- the attachment at the vertex
  obtain ⟨pv, tv, hAv, hpv, po⟩ : ∃ pv tv, M.W.SideAttach (chordOf v σ T) pv tv ∧
      M.W.sidePt pv tv = v ∧ ∃ po tq, M.W.SideAttach (chordOf v σ T) po tq ∧
        M.W.sidePt po tq ≠ v := by
    grind
  have htv := hvtx pv tv hAv.1 hAv.2.1 hAv.2.2.1 hpv
  subst htv
  have hposX : M.pos Q ⟨pv, 0⟩ = v := by
    show Geometry.lerp (M.wa pv) (M.wb pv) (M.param Q ⟨pv, 0⟩) = v
    exact hpv
  refine ⟨⟨pv, 0⟩, σ, T, ⟨rfl, hAv.1, hσ, hT, ?_, by grind⟩,
    by grind, by grind,
    p, hrange, hposX⟩
  -- the ray starts into the left sector
  obtain ⟨-, -, -, -, r, hr, hsec⟩ := hAv
  set_s_3
  have hmem : rayPt v σ s ∈ chordOf v σ T := auto (mem_chordOf hσ hT.le).2
  have hsl := auto hsec _ hmem _ (by rw [hpv, Sweep.dist_rayPt _ hσ hs.le]; linarith)
  show sideLeft M.W pv 0 (rayPt (M.pos Q ⟨pv, 0⟩) σ 1)
  rw [hposX, ← hpv] at *
  exact (Sweep.sideLeft_rayPt_iff M.W pv 0 σ one_pos hs).2 hsl

end

/-- **A good candidate exists**, with its attachments and its vertex. -/
theorem exists_good' (hGM : M.GoodModel) (hfull : M.FullDegLe Q D)
 (hS : M.ChordFamily Q S)
    (hR : R ∈ Chazelle.Chain.regionsIn M.D S) (hdeg : D < (Chazelle.Merge.exitsIn M.D S R).ncard) :
    ∃ X σ T, GoodCand M Q S R X σ T ∧ M.W.SideAttach (chordOf (M.pos Q X) σ T) X.edge 0 ∧
      (∃ po tq, M.W.SideAttach (chordOf (M.pos Q X) σ T) po tq ∧
        M.W.sidePt X.edge 0 ≠ M.W.sidePt po tq) ∧
      ∃ p, (∀ C : Chain, M = C.model → 6 ≤ p ∧ p ≤ 2 * C.m + 6) ∧ M.pos Q X = M.W.vtx p := by
  obtain ⟨e, he, hsw⟩ := auto exists_step
  exact auto good_of_full'

/-- **The first exit of a ray is unique.** -/
theorem exit_unique {D : Set Point} {z : Point} {σ T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hdom : ∀ t, 0 < t → t < T → rayPt z σ t ∈ D) (hout : rayPt z σ T ∉ D)
    (hdom' : ∀ t, 0 < t → t < T' → rayPt z σ t ∈ D) (hout' : rayPt z σ T' ∉ D) : T = T' := by
  grind
