module

public import Chazelle.Auto
public import Chazelle.Core.GranRemove
public import Chazelle.Core.FactsInterior

/-!
# WP-E, part 1: the mathematics of conformality restoration (Lemmas 3.3, 3.4) for disk models

`RestoreSpec` (`Chazelle.Core.SpecMerge`) asks, from a γ-semigranular submap `S` of a good model
`M` whose full augmented maps have degree `≤ D` (`M.FullDegLe Q D`), for a finer submap `T ⊇ S`
of degree `≤ D` that is still γ-semigranular.  This file proves the mathematics of that step in
the language of the disk models (`Model`), on top of the Euclidean library
`Chazelle.Merge.Conformal` (`lemma_3_3`, `lemma_3_4`, the excess `potential`) and the arc/weight
facts of WP-F (`Chazelle.Core.GranRemove`).

## Results

* `semigranular_insert`, `semigranular_mono`: **adding chords never increases weights**: a
  γ-semigranular admissible family stays γ-semigranular when admissible chords are added (the
  two halves of a split region weigh at most the region, `Gran.weight_le_merged₁`, and the other
  regions keep their arcs, `Gran.weight_other`).
* `full_subset_adm`, `full_finite`, `fullSystem`: the full map of a good model is a finite
  admissible family, so `M.Full ∪ S` is a chord system of the domain for every finite admissible
  `S`.
* `exists_step` (**Lemma 3.3**): if a region `R` of the chord family `S` has more than `D` exit
  chords, some chord `e ∈ M.Full \ S` lies inside `R` and **splits it well**
  (`SplitsWell`: each of the two new regions keeps at least two exit chords of `R`).
* `potential_step`: **every** admissible chord that splits a region of degree `> D` well (not
  only the vertex chords of Lemma 3.3: Lemma 3.2 finds a point of one arc seeing another, which
  need not be a vertex) lowers the excess `Merge.potential M.D D S = Σ_R (deg R - D)` by at least
  one (`D ≥ 3`).
* `potential_le_two_mul`: the excess of `S` is at most `2 |S|`; `degLe_iff_potential_eq_zero`.
* `run_bound`: a run of `k` good steps from `S` has `k ≤ potential S ≤ 2 |S|`, stays admissible
  and γ-semigranular.
* `restore_exists` (**Lemma 3.4**): some `T` with `S ⊆ T ⊆ M.Full ∪ S`, `M.DegLe T D`,
  `M.Semigranular T γ` and `|T \ S| ≤ 2 |S|`; `restore_exists_family`: `T` is a chord family
  when the full map lies at vertex heights of `Q` (`FullHeights`, proved for the interior model
  of `Q`: `fullHeights_interior`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (ChordSystem regionsIn TouchesIn)
open Chazelle.Merge (exitsIn potential ConfStep IsSplit)

variable {S T : Set (Set Point)} {e R : Set Point} {γ D : ℕ} {Q : Polygon}

variable {M : Model}

/-! ## Degrees as exit-chord counts -/

/-! ## Adding chords keeps semigranularity -/

section
variable (hM : WalkAx M)
include hM

/-- **Adding one admissible chord keeps γ-semigranularity**: the region split by the chord is
replaced by two regions whose arcs lie inside its arcs, and the other regions keep their arcs. -/
theorem semigranular_insert (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (he : e ∈ M.Adm) (heS : e ∉ S)
    (h : M.Semigranular S γ) : M.Semigranular (insert e S) γ := by
  have hT := insert_subset he hS
  have hTfin := hfin.insert e
  have hsys := auto hM.sys
  have heT := mem_insert e S
  have hsd := insert_sdiff_self_of_notMem heS
  obtain ⟨P, hP, heP⟩ := Merge.exists_region_of_chord hsys (subset_insert e S) heT heS
  obtain ⟨R₁, R₂, hs⟩ := auto Merge.exists_split hsys (subset_insert e S)
  have hs' : IsSplit M.D (insert e S \ {e}) e P R₁ R₂ := by grind
  intro U hU
  rcases Gran.split_cases heT hs' hU with rfl | rfl | ⟨hU', hUP⟩
  · exact (auto Gran.weight_le_merged₁).trans (by rw [hsd]; exact h P hP)
  · exact (auto Gran.weight_le_merged₂).trans (by rw [hsd]; exact h P hP)
  · rw [← Gran.weight_other hM hT hTfin heT hs' hU (hs'.ne_of_mem_old hU' hUP) (hs'.symm.ne_of_mem_old hU' hUP)]
    rw [hsd] at hU' ⊢
    exact h U hU'

/-- **Adding any finite set of admissible chords keeps γ-semigranularity.** -/
theorem semigranular_mono (hST : S ⊆ T)
    (hT : T ⊆ M.Adm) (hTfin : T.Finite) (h : M.Semigranular S γ) :
    M.Semigranular T γ := by
  suffices key : ∀ k, ∀ S : Set (Set Point), S ⊆ T → (T \ S).ncard ≤ k →
      M.Semigranular S γ → M.Semigranular T γ from key _ S hST le_rfl h
  intro k
  induction k with
  | zero =>
    intro S hST hk hS
    have := Subset.antisymm (sdiff_eq_empty.1 ((ncard_eq_zero (hTfin.subset sdiff_subset)).1 (Nat.le_zero.1 hk))) hST
    grind
  | succ k ih =>
    intro S hST hk hS
    by_cases he : (T \ S).Nonempty
    · obtain ⟨e, heT, heS⟩ := he
      refine ih (insert e S) (insert_subset heT hST) ?_ ?_
      · have h1 := ncard_le_ncard (show T \ insert e S ⊆ (T \ S) \ {e} by
            grind) ((hTfin.subset sdiff_subset).sdiff)
        have h2 := ncard_sdiff_singleton_add_one (show e ∈ T \ S from ⟨heT, heS⟩)
          (hTfin.subset sdiff_subset)
        omega
      · exact semigranular_insert hM (hST.trans hT) (hTfin.subset hST) (hT heT) heS hS
    · rw [not_nonempty_iff_eq_empty] at he
      have := Subset.antisymm (sdiff_eq_empty.1 he) hST
      grind

end

/-! ## The full map of a good model -/

/-- A vertex chord of a simple polygon is an admissible chord of its interior model. -/
theorem chords_subset_interiorAdm (hQ : Q.Simple) :
    Visibility.chords Q ⊆ Q.interiorModel.Adm := by
  intro c hc
  obtain ⟨i, σ, -, -, -, rfl, hch⟩ := Visibility.chords_spec hQ hc
  refine ⟨_, _, _, ⟨hch.lt, fun h => h.2 hch.left_mem, fun h => h.2 hch.right_mem,
    hch.open_int⟩, Visibility.chordSet_eq_hseg Q i σ⟩

section
variable (hG : M.GoodModel)
include hG

/-- **The full map of a good model is admissible.** -/
theorem full_subset_adm : M.Full ⊆ M.Adm := by
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q, hQ, rfl⟩
  · exact Merge.chords_subset_augChords C
  · exact chords_subset_interiorAdm hQ

/-- **The full map of a good model is finite.** -/
theorem full_finite : M.Full.Finite := by
  rcases hG with ⟨C, -, rfl⟩ | ⟨Q, -, rfl⟩
  · exact C.chords_finite
  · exact Visibility.chords_finite Q

/-- For a finite admissible `S`, the augmented full map `M.Full ∪ S` is a chord system. -/
theorem fullSystem (hS : S ⊆ M.Adm) (hfin : S.Finite) :
    ChordSystem M.D (M.Full ∪ S) :=
  (walkAx_of_goodModel hG).sys _ (union_subset (full_subset_adm hG) hS)
    ((full_finite hG).union hfin)

/-! ## Good splitting steps -/

/-- **The chord `e` splits the region `R` of `S` well**: `e` is a new chord whose open part lies
in `R`, and each of the two regions of `insert e S` inside `R` is touched by at least two exit
chords of `R` (in the paper's words, `e` joins two nonconsecutive arcs of `R`). -/
def SplitsWell (M : Model) (S : Set (Set Point)) (R e : Set Point) : Prop :=
  e ∉ S ∧ e ∩ M.D ⊆ R ∧ ∀ P ∈ regionsIn M.D (insert e S), P ⊆ R → 2 ≤ (exitsIn M.D S P).ncard

/-- **Lemma 3.3 for good models.**  If a region `R` of the chord family `S` has more than `D`
exit chords while the augmented full maps have degree `≤ D`, then a chord of the full map splits
`R` well. -/
theorem exists_step (hfull : M.FullDegLe Q D)
 (hS : M.ChordFamily Q S) (hR : R ∈ regionsIn M.D S)
    (hdeg : D < (exitsIn M.D S R).ncard) : ∃ e ∈ M.Full, SplitsWell M S R e := by
  obtain ⟨e⟩ := Merge.lemma_3_3 (fullSystem hG hS.2.1 hS.1)
    subset_union_right hR (fun U hU _ => hfull S hS U hU) hdeg
  grind [SplitsWell]

end

/-- **The two halves of a good split** have at least `3` and fewer than `deg R` exit chords. -/
theorem splitsWell_degrees (hM : WalkAx M) (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hR : R ∈ regionsIn M.D S)
    (he : e ∈ M.Adm) (hw : SplitsWell M S R e) :
    ∀ P ∈ regionsIn M.D (insert e S), P ⊆ R →
      3 ≤ (exitsIn M.D (insert e S) P).ncard ∧
        (exitsIn M.D (insert e S) P).ncard < (exitsIn M.D S R).ncard := by
  obtain ⟨heS, heR, hsplit⟩ := hw
  have hF := hM.sys _ (insert_subset he hS) (hfin.insert e)
  have hSF := subset_insert e S
  have heF := mem_insert e S
  intro P hP hPR
  obtain ⟨R₁, R₂, h⟩ := auto Merge.exists_split
  have e0 := h.ncard_exits hF hSF heF heS (subset_refl S)
  have e1 := auto h.exits_insert₁
  have e2 := auto h.exits_insert₂
  have b1 := hsplit R₁ h.mem₁ h.sub₁
  have b2 := hsplit R₂ h.mem₂ h.sub₂
  rcases h.eq_of_subset hP hPR with rfl | rfl <;> omega

/-! ## Runs of good steps (Lemma 3.4) -/
