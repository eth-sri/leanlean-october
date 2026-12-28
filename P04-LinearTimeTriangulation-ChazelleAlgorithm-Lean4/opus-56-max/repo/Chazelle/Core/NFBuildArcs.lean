module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildRegions

/-!
# WP-C (BuildNF): the arcs of a submap are the gaps of the sorted events

With the sorted attachment events `S` of a valid chord list (`BuildRegions.Ctx`), `kap S m` is the
key of the `m`-th event.  A **gap** is a pair of consecutive distinct keys `kap S m < kap S (m + 1)`,
or the wrapping pair `(kap S (|S| - 1), kap S 0)`.

## Results

* `Ctx.isCut_iff`: the cut keys of the family are exactly the event keys;
* `Ctx.arc_of_gap`, `Ctx.arc_of_wrap`: every gap is an arc of the region of its label
  (`label w (m + 1)`, resp. the root);
* `Ctx.gap_of_arc`: every arc of every region is a gap;
* `Ctx.arc_of_empty`, `Ctx.gap_of_arc_empty`: without chords, the only arc is the pinned `(0, 0)`
  of the root region.
-/

namespace Chazelle.Core

namespace BuildSort

@[expose] public section

open List

variable {m i j : ℕ} {e : Ev} {n y : ℝ}

/-- The key of the `m`-th event. -/
noncomputable def kap (S : List Ev) (m : ℕ) : ℝ := (S.getD m (0, 0, 0)).2.1

theorem kap_eq {S : List Ev} (hm : m < S.length) : kap S m = (S[m]).2.1 := by
  grind [kap]

/-- Every event is at some index. -/
theorem index_of_mem {S : List Ev} (he : e ∈ S) : ∃ k < S.length, kap S k = e.2.1 := by
  obtain ⟨k, hk, rfl⟩ := mem_iff_getElem.1 he
  exact ⟨k, hk, kap_eq hk⟩

/-- The key at an index is an event key. -/
theorem kap_mem {S : List Ev} (hm : m < S.length) : ∃ e ∈ S, e.2.1 = kap S m :=
  ⟨S[m], getElem_mem hm, (kap_eq hm).symm⟩

/-- **Keys are sorted along the list.** -/
theorem kap_mono {S : List Ev} (hs : S.Pairwise (EvLe n)) (hij : i ≤ j)
    (hj : j < S.length) : kap S i ≤ kap S j := by
  rcases hij.lt_or_eq with h | rfl
  · rw [kap_eq (h.trans hj), kap_eq hj]
    exact key_le_of_evLe (pairwise_iff_getElem.1 hs i j (h.trans hj) hj h)
  grind

/-- The events up to index `m` have keys at most `kap S m`, those after at least `kap S (m+1)`. -/
theorem key_le_or_ge {S : List Ev} (hs : S.Pairwise (EvLe n))
    (hm : m + 1 < S.length) (he : e ∈ S) : e.2.1 ≤ kap S m ∨ kap S (m + 1) ≤ e.2.1 := by
  grind [kap_mono, index_of_mem]

/-- **The number of events below a key inside a gap.** -/
theorem cntBelow_gap {S : List Ev} (hs : S.Pairwise (EvLe n))
    (hm : m + 1 < S.length) (h1 : kap S m < y) (h2 : y < kap S (m + 1)) :
    cntBelow S y = m + 1 := by
  unfold cntBelow
  rw [← take_append_drop (m + 1) S, countP_append]
  have ht : (S.take (m + 1)).countP (fun e => decide (e.2.1 < y)) = m + 1 := by
    rwd [countP_eq_length.2, length_take, min_eq_left]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_take_iff_getElem.1 ha
    have := auto kap_mono hs (show j ≤ m by omega)
    grind [kap]
  have hd : (S.drop (m + 1)).countP (fun e => decide (e.2.1 < y)) = 0 := by
    rw [countP_eq_zero]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_drop_iff_getElem.1 ha
    have := auto kap_mono hs (show m + 1 ≤ m + 1 + j by omega)
    grind [kap]
  omega

/-- No event below the first key. -/
theorem cntBelow_first {S : List Ev} (hs : S.Pairwise (EvLe n))
 (hy : y < kap S 0) : cntBelow S y = 0 := by
  unfold cntBelow
  rw [countP_eq_zero]
  intro a ha
  obtain ⟨k, hk, hka⟩ := index_of_mem ha
  have := kap_mono hs (Nat.zero_le k) hk
  grind

/-- Every event below a key above the last key. -/
theorem cntBelow_last {S : List Ev} (hs : S.Pairwise (EvLe n)) (hS : 0 < S.length)
 (hy : kap S (S.length - 1) < y) : cntBelow S y = S.length := by
  unfold cntBelow
  rw [countP_eq_length]
  intro a ha
  obtain ⟨k, hk⟩ := index_of_mem ha
  have := auto kap_mono hs (show k ≤ S.length - 1 by omega)
  grind

end

end BuildSort

namespace BuildRegions

@[expose] public section

open Set List
open Chazelle.Chain (sideInArc sideKey_inj TouchesIn)
open BuildSort (Ev EvLe cycDist cntBelow kap)
open BuildOrder (events evPair chordSet mem_events event_data getD_mem chordSet_inj chordSet_mem)

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {S : List Ev}

namespace Ctx

variable (h : Ctx M Q L S)
include h

/-- **The cut keys are the event keys.** -/
theorem isCut_iff {k : ℝ} : M.IsCut (M.famOf Q L) k ↔ ∃ e ∈ S, e.2.1 = k := by
  constructor
  · rintro ⟨c, hc, p, t, hA, rfl⟩
    obtain ⟨j, hj, rfl⟩ := h.fam_cases hc
    have hL := h.attL hj
    have hR := h.attR hj
    obtain ⟨e, -, -, -, -, -, hoth⟩ := h.walk.attach_other_end (h.adm (chordSet_mem hj)) hL
    have hRe := hoth _ _ hR (Ne.symm (h.pts_ne hj))
    by_cases hpt : M.W.sidePt p t = M.W.sidePt (crec L j).lp (M.param Q (crec L j).lpos)
    · obtain ⟨rfl, rfl⟩ := h.walk.attach_unique (h.adm (chordSet_mem hj)) hA hL hpt
      exact ⟨_, h.eL_mem hj, rfl⟩
    · obtain ⟨rfl, rfl⟩ := auto h.walk.attach_unique (h.adm (chordSet_mem hj)) hA hR
      exact ⟨_, h.eR_mem hj, rfl⟩
  · rintro ⟨e, he, rfl⟩
    by_contra hc
    exact h.key_ne_of_not_cut hc e he rfl

/-- The keys of the events are in `[0, n)`. -/
theorem key_bounds_mem {e : Ev} (he : e ∈ S) : 0 ≤ e.2.1 ∧ e.2.1 < M.W.n := by
  obtain ⟨hi, hc⟩ := h.mem_cases he
  rcases hc with hc | hc <;> rw [hc]
  · exact h.kl_bounds hi
  · exact h.kr_bounds hi

theorem kap_bounds {m : ℕ} (hm : m < S.length) : 0 ≤ kap S m ∧ kap S m < M.W.n := by
  grind [key_bounds_mem, kap]

theorem kap_cut {m : ℕ} (hm : m < S.length) : M.IsCut (M.famOf Q L) (kap S m) :=
  h.isCut_iff.2 (BuildSort.kap_mem hm)

theorem length_S : S.length = 2 * L.length := by
  rw [h.perm.length_eq]
  unfold events
  rw [length_flatMap]
  have : ∀ i ∈ List.range L.length, (evPair M Q L i).length = 2 := fun i _ => rfl
  rw [List.map_congr_left this, map_const', length_range, sum_replicate, smul_eq_mul, mul_comm]

/-- **A gap is an arc** of the region of its label. -/
theorem arc_of_gap {m : ℕ} (hm : m + 1 < S.length) (hlt : kap S m < kap S (m + 1)) :
    M.IsArc (M.famOf Q L) (reg M Q L S (BuildStack.label (S.map Prod.fst) (m + 1)))
      (kap S m) (kap S (m + 1)) := by
  have ha := auto h.kap_bounds (m := m)
  have hb := h.kap_bounds hm
  have hin : ∀ x, sideInArc (kap S m) (kap S (m + 1)) x ↔ kap S m < x ∧ x < kap S (m + 1) := by
    grind [sideInArc]
  have hnocut : ∀ x, sideInArc (kap S m) (kap S (m + 1)) x → ¬ M.IsCut (M.famOf Q L) x := by
    intro x hx hcut
    rw [hin] at hx
    obtain ⟨e, he, rfl⟩ := h.isCut_iff.1 hcut
    rcases BuildSort.key_le_or_ge h.sorted hm he with h1 | h1 <;> grind
  refine ⟨ha.1, ha.2, hb.1, hb.2, Or.inl ⟨auto h.kap_cut, h.kap_cut hm, hlt.ne⟩, hnocut,
    fun p t hp ht0 ht1 hx => ?_⟩
  have hf := (auto h.faces_reg hp _ (hnocut _ hx)).2
  rw [hin] at hx
  unfold gapLabel at hf
  rwa [BuildSort.cntBelow_gap h.sorted hm hx.1 hx.2] at hf

/-- The label of the full word and of the empty prefix is the root. -/
theorem label_ends : BuildStack.label (S.map Prod.fst) 0 = none ∧
    BuildStack.label (S.map Prod.fst) S.length = none := by
  obtain_hnc
  refine ⟨rfl, ?_⟩
  unfold BuildStack.label
  rw [← length_map, take_length, BuildStack.run_eq_nil htw hnc]
  rfl

/-- **The wrapping gap is an arc of the root region.** -/
theorem arc_of_wrap (hK : 0 < L.length) :
    M.IsArc (M.famOf Q L) (reg M Q L S none) (kap S (S.length - 1)) (kap S 0) := by
  have hlen := h.length_S
  have hS : 0 < S.length := by omega
  have ha := auto h.kap_bounds (m := S.length - 1)
  have hb := h.kap_bounds hS
  -- the first key is below the last one
  have hlt : kap S 0 < kap S (S.length - 1) := by
    obtain ⟨k1, hk1, e1k⟩ := BuildSort.index_of_mem (h.e1_mem hK)
    obtain ⟨k2, hk2, e2k⟩ := BuildSort.index_of_mem (h.e2_mem hK)
    have := BuildSort.kap_mono h.sorted (Nat.zero_le k1) hk1
    have := auto BuildSort.kap_mono h.sorted (show k2 ≤ S.length - 1 by omega)
    simp only [e1, e2] at e1k e2k
    linarith [h.lo_lt_hi hK]
  have hin : ∀ x, sideInArc (kap S (S.length - 1)) (kap S 0) x ↔
      kap S (S.length - 1) < x ∨ x < kap S 0 := by
    grind [sideInArc]
  have hnocut : ∀ x, sideInArc (kap S (S.length - 1)) (kap S 0) x →
      ¬ M.IsCut (M.famOf Q L) x := by
    intro x hx hcut
    rw [hin] at hx
    obtain ⟨e, he, rfl⟩ := h.isCut_iff.1 hcut
    obtain ⟨k, hk, hke⟩ := BuildSort.index_of_mem he
    have h1 := BuildSort.kap_mono h.sorted (Nat.zero_le k) hk
    have h2 := auto BuildSort.kap_mono h.sorted (show k ≤ S.length - 1 by omega)
    grind
  refine ⟨ha.1, ha.2, hb.1, hb.2, Or.inl ⟨auto h.kap_cut, h.kap_cut hS, hlt.ne'⟩, hnocut,
    fun p t hp ht0 ht1 hx => ?_⟩
  have hf := (auto h.faces_reg hp _ (hnocut _ hx)).2
  rw [hin] at hx
  unfold gapLabel at hf
  rcases hx with hx | hx
  · rwa [BuildSort.cntBelow_last h.sorted hS hx, h.label_ends.2] at hf
  · rwa [BuildSort.cntBelow_first h.sorted hx, h.label_ends.1] at hf

/-- **Every arc is a gap** (with chords). -/
theorem gap_of_arc (hK : 0 < L.length) {U : Set Point} {a b : ℝ}
    (harc : M.IsArc (M.famOf Q L) U a b) :
    (∃ m, m + 1 < S.length ∧ kap S m < kap S (m + 1) ∧ a = kap S m ∧ b = kap S (m + 1)) ∨
      (a = kap S (S.length - 1) ∧ b = kap S 0) := by
  classical
  have hne : (M.famOf Q L) ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨_, chordSet_mem hK⟩
  obtain ⟨-, -, -, -, hcuts, hfree, -⟩ := harc
  obtain ⟨hca, hcb, hab⟩ := auto hcuts.resolve_right
  obtain ⟨ea, hea, hak⟩ := h.isCut_iff.1 hca
  obtain ⟨eb, heb, hbk⟩ := h.isCut_iff.1 hcb
  obtain ⟨k₁, hk₁, hk₁e⟩ := BuildSort.index_of_mem hea
  obtain ⟨k₂, hk₂, hk₂e⟩ := BuildSort.index_of_mem heb
  rw [hak] at hk₁e
  rw [hbk] at hk₂e
  have hlen : 0 < S.length := by omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · left
    have hin : ∀ x, sideInArc a b x ↔ a < x ∧ x < b := by
      grind [sideInArc]
    have hex : ∃ j, a < kap S j ∧ j < S.length := by grind
    set j₀ := Nat.find hex with hj₀
    obtain ⟨hj₀a⟩ := Nat.find_spec hex
    have hmin : ∀ j < j₀, ¬ (a < kap S j ∧ j < S.length) := fun j hj => Nat.find_min hex hj
    have hj₀pos : j₀ ≠ 0 := by
      intro h0
      have := BuildSort.kap_mono h.sorted (Nat.zero_le k₁) hk₁
      grind
    have hm1 : kap S (j₀ - 1) ≤ a := by
      grind
    have hm2 : a ≤ kap S (j₀ - 1) := by
      have := auto BuildSort.kap_mono h.sorted (show k₁ ≤ j₀ - 1 by
          by_contra hc
          have := BuildSort.kap_mono h.sorted (show j₀ ≤ k₁ by omega) hk₁
          grind)
      grind
    have hj₀k₂ : j₀ ≤ k₂ := by grind
    have hb1 : kap S j₀ ≤ b := by
      have := BuildSort.kap_mono h.sorted hj₀k₂ hk₂; grind
    have hb2 : b ≤ kap S j₀ := by
      grind [kap_cut]
    refine ⟨j₀ - 1, by omega, ?_, by linarith, ?_⟩
    all_goals grind
  · right
    have hin : ∀ x, sideInArc a b x ↔ a < x ∨ x < b := by
      grind [sideInArc]
    have h1 : kap S (S.length - 1) ≤ a := by
      by_contra hc; push Not at hc
      grind [kap_cut]
    have h2 : a ≤ kap S (S.length - 1) := by
      have := auto BuildSort.kap_mono h.sorted (show k₁ ≤ S.length - 1 by omega)
      grind
    have h3 : b ≤ kap S 0 := by
      by_contra hc; push Not at hc
      grind [kap_cut]
    have h4 : kap S 0 ≤ b := by
      have := BuildSort.kap_mono h.sorted (Nat.zero_le k₂) hk₂
      grind
    grind

/-- Without chords the family is empty. -/
theorem fam_empty (hK : L.length = 0) : M.famOf Q L = ∅ := by
  grind [Core.Model.famOf]

/-- **Without chords, the pinned arc `(0, 0)` is an arc of the root region.** -/
theorem arc_of_empty (hK : L.length = 0) :
    M.IsArc (M.famOf Q L) (reg M Q L S none) 0 0 := by
  have hF := h.fam_empty hK
  have hnocut : ∀ x, ¬ M.IsCut (M.famOf Q L) x := by
    grind [Model.IsCut]
  -- the walk has an edge
  obtain ⟨-, hcard⟩ := (h.walk.sys _ h.adm h.finite).regionsIn_finite_ncard h.walk.preconn h.walk.nonempty subset_rfl
  obtain ⟨U, hU⟩ : (M.regions (M.famOf Q L)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by grind [Model.regions])
  obtain ⟨p, t, hp, -⟩ := h.walk.exists_faces_nc h.adm h.finite hU
  refine ⟨le_rfl, by exact_mod_cast (Nat.zero_lt_of_lt hp), le_rfl, by exact_mod_cast (Nat.zero_lt_of_lt hp), by grind, by grind,
    fun p t hp ht0 ht1 _ => ?_⟩
  have hf := (h.faces_reg hp ⟨ht0, ht1⟩ (hnocut _)).2
  have hlab : gapLabel S (p + t) = none := by unfold gapLabel; rw [show S = [] by
                                                                   rw [List.eq_nil_iff_forall_not_mem]
                                                                   intro e he
                                                                   have := (h.mem_cases he).1; omega]; rfl
  grind

/-- **Without chords every arc is the pinned `(0, 0)`.** -/
theorem gap_of_arc_empty (hK : L.length = 0) {U : Set Point} {a b : ℝ}
    (harc : M.IsArc (M.famOf Q L) U a b) : a = 0 ∧ b = 0 := by
  grind [Model.IsArc, fam_empty, Model.IsCut]
