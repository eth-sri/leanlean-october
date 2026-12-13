/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CappedDonorSource
public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.PartialSections

/-! # Gate-free LOW family, fibres, and current-grade normalization -/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnly

open Transform Value ExtOrd AmalgamationPlan CappedDonor CappedDonor.Ref CappedDonor.Ref.LowRef
open SharpWitnessComposition

noncomputable section

/-! ## Donor retargeting and whole-root restoration -/

private def faceIndex {n : ℕ} (A : Finset (Fin n)) (j : ℕ) : Finset (Fin n) × ℕ := (A, min A.card j)

private theorem faceIndex_le {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    GradedLe (faceIndex A j) (effC n j) :=
  ⟨Finset.subset_univ _, le_min (min_le_right _ _) ((min_le_left _ _).trans (by simpa using Finset.card_le_univ A))⟩

private theorem faceIndex_mono {n : ℕ} (A : Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    GradedLe (faceIndex A i) (faceIndex A j) := ⟨le_rfl, min_le_min_left _ h⟩

private theorem faceIndex_mem {n : ℕ} {P : SemScheme n} {A : Finset (Fin n)} (hA : A ∈ P.scheme.plan)
    {j : ℕ} (hj : 0 < min A.card j) : faceIndex A j ∈ Plan.gradedPlan P.scheme.plan :=
  Plan.mem_gradedPlan.mpr ⟨hA, hj, min_le_left _ _⟩

private theorem faceIndex_absent {n : ℕ} {P : SemScheme n} {A : Finset (Fin n)} {j : ℕ}
    (h : ¬ 0 < min A.card j) (d : P.scheme.below (faceIndex A j)) : False :=
  h ((P.scheme.grade_pos d.1).trans_le d.2.2)

private theorem exists_retarget_restore {n K j : ℕ} {P : SemScheme n}
    {p : Cell P.scheme → ExtOrd} (hp : RespectsSemantics P.rows p)
    (hK : 0 < K) (hn : 0 < n) (hj : K ≤ j) (ht : ∀ d, p d = ⊤ → P.scheme.grade d ≤ K)
    {u : P.scheme.below (effC n j) → ExtOrd} {b η : ExtOrd}
    (hu : RespectsSemanticsBelow P.rows (effC n j) u)
    (hbv : SelfVis K b) (hbpos : ⊥ < b)
    (hnonlt : ∀ d, p d.1 ≠ ⊤ → u d < b) (htopge : ∀ d, p d.1 = ⊤ → b ≤ u d)
    (hηv : SelfVis K η) (hbη : b ≤ η)
    {A : Finset (Fin n)} (hA : A ∈ P.scheme.plan)
    {v : P.scheme.below (faceIndex A j) → ExtOrd}
    (hv : RespectsSemanticsBelow P.rows (faceIndex A j) v)
    (hnon : ∀ a, p a.1 ≠ ⊤ → v a = u (CellScheme.below.mono (faceIndex_le A j) a))
    (htop : ∀ a, p a.1 = ⊤ → η ≤ v a) :
    ∃ u' : P.scheme.below (effC n j) → ExtOrd,
      RespectsSemanticsBelow P.rows (effC n j) u' ∧
      (∀ d, p d.1 ≠ ⊤ → u' d = u d) ∧ (∀ d, p d.1 = ⊤ → η ≤ u' d) ∧
      ∀ a, u' (CellScheme.below.mono (faceIndex_le A j) a) = v a := by
  classical
  let rt : P.scheme.below (effC n j) → ExtOrd := fun d => if p d.1 = ⊤ then η else u d
  have hrt_top {d} (h : p d.1 = ⊤) : rt d = η := if_pos h
  have hrt_non {d} (h : p d.1 ≠ ⊤) : rt d = u d := if_neg h
  have hrt : RespectsSemanticsBelow P.rows (effC n j) rt := {
    orderly := fun d => by
      by_cases h : p d.1 = ⊤
      · rw [hrt_top h]; exact (hηv.mono (ht d.1 h)).symm
      · rw [hrt_non h]; exact hu.orderly d
    locality := fun o => by
      by_cases ho : p o.1 = ⊤
      · letI := Fintype.ofFinite (P.scheme.below (P.scheme.cell o.1))
        let sm : ExtOrd := (Finset.univ.filter fun d : P.scheme.below (P.scheme.cell o.1) =>
          p d.1 ≠ ⊤).sup fun d => extVisibilityReplace (P.rows.E o.1 d) (P.scheme.grade o.1) (P.scheme.grade o.1)
        obtain ⟨τ, hτ, -, hread⟩ := exists_bounded_exact_capped_witness
          (grade := fun d : P.scheme.below (P.scheme.cell o.1) => P.scheme.grade d.1)
          (c := ⟨o.1, GradedLe.refl _⟩) (p := fun d => u (CellScheme.below.incl o d))
          (fun d => d.2.2) (hu.orderly o).symm (hu.locality o)
        have hko : P.scheme.grade o.1 ≤ K := ht o.1 ho
        have hτa : τ sm ≤ b := by
          rw [Finset.apply_sup_eq_sup_comp τ (fun _ _ => hτ.mono.map_max) hτ.bot]
          refine Finset.sup_le fun d hd => ?_
          simp only [Function.comp_apply]; rw [hτ.comm_gTop _ le_rfl, hread]
          exact evr_le_of_le_selfVis hbv hko le_rfl
            ((min_le_left _ _).trans (hnonlt _ (Finset.mem_filter.mp hd).2).le)
        have hw := retargetShifter_witness hτ (TopSupport.selfVis_sup_evr _ _ _) hτa hbη
          (hηv.mono hko) (hbpos.trans_le hbη)
        refine hw.transformsTo fun d => ?_
        have hg : gTop (P.scheme.grade o.1) (P.scheme.grade d.1) = ⊤ := gTop_of_le d.2.2
        rw [hg, min_top_right, hrt_top ho]
        by_cases hd : p d.1 = ⊤
        · rw [hrt_top (d := CellScheme.below.incl o d) hd, min_self]
          have hne : τ (P.rows.E o.1 d) ≠ ⊥ := by
            rw [hread]; exact ne_bot_of_gt (lt_min (hbpos.trans_le (htopge _ hd)) (hbpos.trans_le (htopge o ho)))
          have hsm : sm < P.rows.E o.1 d := by
            obtain ⟨τp, hτp, -, hreadp⟩ := exists_bounded_exact_capped_witness
              (grade := fun d : P.scheme.below (P.scheme.cell o.1) => P.scheme.grade d.1)
              (c := ⟨o.1, GradedLe.refl _⟩) (p := fun d => p d.1) (fun d => d.2.2)
              ((hp.toBelow _).orderly o).symm ((hp.toBelow _).locality o)
            have ht' : τp (P.rows.E o.1 d) = ⊤ := by
              rw [hreadp]; change min (p d.1) (p o.1) = _; rw [ho, hd, min_top_right]
            have hpos : ⊥ < P.rows.E o.1 d := bot_lt_iff_ne_bot.mpr fun hb =>
              bot_ne_top (by rw [hb, hτp.bot] at ht'; exact ht')
            refine (Finset.sup_lt_iff hpos).mpr fun e he => by_contra fun hle => ?_
            have h := hτp.mono (not_lt.mp hle)
            have he' : τp (P.rows.E o.1 e) = p e.1 := by
              rw [hreadp]; change min (p e.1) (p o.1) = _; rw [ho, min_top_right]
            rw [ht', hτp.comm_gTop _ le_rfl, he', top_le_iff] at h
            exact TopSupport.evr_ne_top (Finset.mem_filter.mp he).2 _ _ h
          rw [retargetShifter_of_lt hne hsm]
        · have hle : P.rows.E o.1 d ≤ sm := (TopSupport.le_evr_self _ _).trans
            (Finset.le_sup (f := fun d => extVisibilityReplace (P.rows.E o.1 d) (P.scheme.grade o.1)
              (P.scheme.grade o.1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
          rw [hrt_non (d := CellScheme.below.incl o d) hd, retargetShifter_of_le hle, hread]
          change min (u (CellScheme.below.incl o d)) η = min (u (CellScheme.below.incl o d)) (u o)
          rw [min_eq_left ((hnonlt _ hd).le.trans hbη), min_eq_left ((hnonlt _ hd).le.trans (htopge o ho))]
      · have heq : (fun d : P.scheme.below (P.scheme.cell o.1) =>
            min (rt (CellScheme.below.incl o d)) (rt o)) =
            fun d => min (u (CellScheme.below.incl o d)) (u o) := funext fun d => by
          rw [hrt_non ho]
          by_cases hd : p d.1 = ⊤
          · rw [hrt_top (d := CellScheme.below.incl o d) hd,
              min_eq_right ((hnonlt o ho).le.trans hbη),
              min_eq_right ((hnonlt o ho).le.trans (htopge _ hd))]
          · rw [hrt_non (d := CellScheme.below.incl o d) hd]
        rw [heq]; exact hu.locality o
    availability := fun Sig Xi₀ hs hg => by
      by_cases hS : p Sig.1 = ⊤
      · obtain ⟨Xi, hcell, hle⟩ := (hp.toBelow _).availability Sig Xi₀ hs hg
        have hX : p Xi.1 = ⊤ := top_le_iff.mp (hS ▸ hle)
        exact ⟨Xi, hcell, by rw [hrt_top hS, hrt_top hX]⟩
      · obtain ⟨Xi, hcell, hle⟩ := hu.availability Sig Xi₀ hs hg
        refine ⟨Xi, hcell, ?_⟩
        rw [hrt_non hS]
        by_cases hX : p Xi.1 = ⊤
        · rw [hrt_top hX]; exact (hnonlt Sig hS).le.trans hbη
        · rw [hrt_non hX]; exact hle }
  have hKj : GradedLe (effC n K) (effC n j) := ⟨le_rfl, min_le_min_right _ hj⟩
  have hrest : ∃ w : P.scheme.below (effC n K) → ExtOrd,
      RespectsSemanticsBelow P.rows (effC n K) w ∧
      (∀ d, min (w d) η = min (rt (CellScheme.below.mono hKj d)) η) ∧
      ∀ a : P.scheme.below (faceIndex A K),
        w (CellScheme.below.mono (faceIndex_le A K) a) = v (CellScheme.below.mono (faceIndex_mono A hj) a) := by
    by_cases hk : 0 < min A.card K
    · exact P.bountiful.extend (faceIndex_mem hA hk) (effC_mem hK hn) (faceIndex_le A K)
        (hv.mono (faceIndex_mono A hj)) (hrt.mono hKj) (hηv.mono (min_le_left _ _)) fun a => by
          by_cases hat : p a.1 = ⊤
          · rw [hrt_top hat, min_self]; exact (min_eq_right (htop _ hat)).symm
          · rw [hrt_non hat]
            exact congrArg (fun x => min x η) (hnon (CellScheme.below.mono (faceIndex_mono A hj) a) hat).symm
    · exact ⟨_, hrt.mono hKj, fun _ => rfl, fun a => (faceIndex_absent hk a).elim⟩
  obtain ⟨w, hw, hcap, hface⟩ := hrest
  have hlowNon (d : P.scheme.below (effC n K)) (hd : p d.1 ≠ ⊤) : w d = u (CellScheme.below.mono hKj d) := by
    have h := hcap d; rw [hrt_non hd] at h
    exact eq_of_capAgree_of_lt h.symm ((hnonlt _ hd).trans_le hbη)
  have hlowTop (d : P.scheme.below (effC n K)) (hd : p d.1 = ⊤) : η ≤ w d := by
    have h := hcap d; rw [hrt_top hd, min_self] at h; exact h.symm ▸ min_le_left _ _
  refine ⟨glueSection w u, hu.glue hKj rfl hw ?_, ?_, ?_, ?_⟩
  · intro Sig hS d hd
    have hSn : p Sig.1 ≠ ⊤ := fun ht' => hS ⟨Finset.subset_univ _, le_min (ht Sig.1 ht') (gradeC_le Sig.1)⟩
    by_cases hdt : p d.1 = ⊤
    · rw [min_eq_right ((hnonlt Sig hSn).le.trans (hbη.trans (hlowTop ⟨d.1, hd⟩ hdt))),
        min_eq_right ((hnonlt Sig hSn).le.trans (htopge _ hdt))]
    · rw [hlowNon ⟨d.1, hd⟩ hdt]; rfl
  · intro d hd
    by_cases h : GradedLe (P.scheme.cell d.1) (effC n K)
    · rw [glueSection_of_le w u h, hlowNon ⟨d.1, h⟩ hd]; rfl
    · rw [glueSection_of_not_le w u h]
  · intro d hd
    have h : GradedLe (P.scheme.cell d.1) (effC n K) := ⟨Finset.subset_univ _, le_min (ht d.1 hd) (gradeC_le d.1)⟩
    rw [glueSection_of_le w u h]; exact hlowTop ⟨d.1, h⟩ hd
  · intro a
    by_cases hK' : P.scheme.grade a.1 ≤ K
    · have hg : GradedLe (P.scheme.cell a.1) (effC n K) := ⟨Finset.subset_univ _, le_min hK' (gradeC_le a.1)⟩
      rw [glueSection_of_le w u hg]
      exact hface ⟨a.1, a.2.1, le_min (a.2.2.trans (min_le_left _ _)) hK'⟩
    · have hg : ¬ GradedLe (P.scheme.cell a.1) (effC n K) := fun hg => hK' (hg.2.trans (min_le_left _ _))
      rw [glueSection_of_not_le w u hg]
      exact (hnon a fun ht' => hK' (ht a.1 ht')).symm

/-! ## Private source gaps and frontier release -/

structure SourceGap {n : ℕ} (C : SemScheme n) (K : ℕ) where
  c : Cell C.scheme
  c_grade : C.scheme.grade c = K
  r : C.scheme.below (C.scheme.cell c)
  gap_c : extVisibilityReplace (C.rows.E c r) K K < C.rows.E c ⟨c, GradedLe.refl _⟩

namespace SourceGap
variable {n K : ℕ} {C : SemScheme n} (L : SourceGap C K)

abbrev Dom := C.scheme.below (C.scheme.cell L.c)
def cL : L.Dom := ⟨L.c, GradedLe.refl _⟩
include L in theorem K_pos : 0 < K := (C.scheme.grade_pos L.c).trans_eq L.c_grade
include L in theorem K_le : K ≤ n := L.c_grade.symm.trans_le (gradeC_le L.c)
def h : ExtOrd := extVisibilityReplace (C.rows.E L.c L.r) K K
def e (v : L.Dom → ExtOrd) : ExtOrd := min (v L.cL) (extVisibilityReplace (v L.r) K K)

theorem c_selfVis {v : L.Dom → ExtOrd} (hv : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) v) :
    SelfVis K (v L.cL) := by
  have h := (hv.orderly L.cL).symm; change SelfVis (C.scheme.grade L.c) (v L.cL) at h; rwa [L.c_grade] at h

theorem e_selfVis {v : L.Dom → ExtOrd} (hv : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) v) :
    SelfVis K (L.e v) := selfVis_min (L.c_selfVis hv) (TopSupport.selfVis_evr_self K _)

theorem exists_witness {v : L.Dom → ExtOrd} (hv : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) v) :
    ∃ τ : ExtOrd → ExtOrd, Witness (gTop K) τ ∧ (∀ x, τ x ≤ v L.cL) ∧
      ∀ d : L.Dom, τ (C.rows.E L.c d) = min (v d) (v L.cL) := by
  have h := exists_bounded_exact_capped_witness (grade := fun d : L.Dom => C.scheme.grade d.1)
    (c := L.cL) (p := v) (fun d => d.2.2) (hv.orderly L.cL).symm (hv.locality L.cL)
  have hg : C.scheme.grade L.cL.1 = K := L.c_grade; rwa [hg] at h

theorem e_le_of_gap {v : L.Dom → ExtOrd} (hv : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) v)
    (d : L.Dom) (hd : L.h < C.rows.E L.c d) : L.e v ≤ v d := by
  obtain ⟨τ, hτ, -, hread⟩ := L.exists_witness hv
  have heq : L.e v = τ L.h := by
    unfold e h; rw [hτ.comm_gTop _ le_rfl, hread, evr_min_of_selfVis (L.c_selfVis hv) le_rfl le_rfl, min_comm]
  rw [heq]; exact (hτ.mono hd.le).trans ((hread d).le.trans (min_le_left _ _))

theorem domLe {j : ℕ} (hj : K ≤ j) : GradedLe (C.scheme.cell L.c) (effC n j) :=
  ⟨Finset.subset_univ _, L.c_grade.trans_le (le_min hj L.K_le)⟩

def lowD {j : ℕ} (hj : K ≤ j) (v : C.scheme.below (effC n j) → ExtOrd) (d : L.Dom) : ExtOrd :=
  v (CellScheme.below.mono (L.domLe hj) d)

theorem lowD_respects {j : ℕ} (hj : K ≤ j) {v : C.scheme.below (effC n j) → ExtOrd}
    (hv : RespectsSemanticsBelow C.rows (effC n j) v) :
    RespectsSemanticsBelow C.rows (C.scheme.cell L.c) (L.lowD hj v) := hv.mono (L.domLe hj)

def eC {j : ℕ} (hj : K ≤ j) (v : C.scheme.below (effC n j) → ExtOrd) : ExtOrd := L.e (L.lowD hj v)

private theorem exists_release {j : ℕ} (hj : K ≤ j) {v : C.scheme.below (effC n j) → ExtOrd}
    (hv : RespectsSemanticsBelow C.rows (effC n j) v) {γ : ExtOrd}
    (hγ : SelfVis (effC n j).2 γ) (hγpos : γ ≠ ⊥) (he : γ < L.eC hj v)
    {A : Finset (Fin n)} (hA : A ∈ C.scheme.plan) (hAc : A ⊆ C.scheme.scope L.c)
    (T : Cell C.scheme → Prop)
    (htop : ∀ a : C.scheme.below (faceIndex A j), T a.1 → C.scheme.grade a.1 ≤ K)
    (hgap : ∀ (a : C.scheme.below (faceIndex A K))
      (ha : GradedLe (C.scheme.cell a.1) (C.scheme.cell L.c)), T a.1 → L.h < C.rows.E L.c ⟨a.1, ha⟩)
    (hshield : ∀ a : C.scheme.below (faceIndex A j), ¬ T a.1 →
      v (CellScheme.below.mono (faceIndex_le A j) a) < γ) :
    ∃ v' : C.scheme.below (effC n j) → ExtOrd,
      RespectsSemanticsBelow C.rows (effC n j) v' ∧
      (∀ a : C.scheme.below (faceIndex A j),
        v' (CellScheme.below.mono (faceIndex_le A j) a) = v (CellScheme.below.mono (faceIndex_le A j) a)) ∧
      (∀ d, min (v' d) γ = min (v d) γ) ∧ L.eC hj v' = γ := by
  have hγK : SelfVis K γ := hγ.mono (le_min hj L.K_le)
  set w₀ := L.lowD hj v
  have hw₀ := L.lowD_respects hj hv
  have hγL : γ < w₀ L.cL := he.trans_le (min_le_left _ _)
  have hγr : γ ≤ w₀ L.r := by_contra fun hlt =>
    lt_irrefl _ ((he.trans_le (min_le_right _ _)).trans_le (evr_le_of_le_selfVis hγK le_rfl le_rfl (not_le.mp hlt).le))
  obtain ⟨τ, hτ, -, hread⟩ := L.exists_witness hw₀
  have hν : Witness (gTop K) (releaseShifter τ L.h γ) :=
    releaseShifter_witness hτ (TopSupport.selfVis_evr_self K _) hγK hγpos
  set w : L.Dom → ExtOrd := fun d => releaseShifter τ L.h γ (C.rows.E L.c d)
  have hcapL : SelfVis (C.scheme.cell L.c).2 (w₀ L.cL) := by
    change SelfVis (C.scheme.grade L.c) (w₀ L.cL); rw [L.c_grade]; exact L.c_selfVis hw₀
  have ht : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) (fun d => τ (C.rows.E L.c d)) := by
    rw [show (fun d : L.Dom => τ (C.rows.E L.c d)) = fun d => min (w₀ d) (w₀ L.cL) from funext hread]
    exact hw₀.cap hcapL
  have hw : RespectsSemanticsBelow C.rows (C.scheme.cell L.c) w :=
    (map_respects_iff_rowBlockBottom (C.consistent L.c) (fun d => d.2.2.trans_eq L.c_grade)
      (boundedMap_of_witness hν)).mpr
      (rowBlockBottom_of_same_pattern (rowBlockBottom_of_respects ht) fun _ => releaseShifter_eq_bot_iff hγpos _)
  have hwc : w L.cL = w₀ L.cL := by
    change releaseShifter τ L.h γ (C.rows.E L.c L.cL) = _
    rw [releaseShifter_of_lt (show L.h < C.rows.E L.c L.cL from L.gap_c), hread, min_self]
  have hwr : w L.r = γ := by
    change releaseShifter τ L.h γ (C.rows.E L.c L.r) = _
    rw [releaseShifter_of_le (show C.rows.E L.c L.r ≤ L.h from TopSupport.le_evr_self _ K), hread]
    exact min_eq_right (le_min hγr hγL.le)
  have hwcap (d) : min (w d) γ = min (w₀ d) γ := by
    change min (releaseShifter τ L.h γ (C.rows.E L.c d)) γ = _
    unfold releaseShifter; split_ifs
    · rw [hread, min_assoc, min_self, min_assoc, min_eq_right hγL.le]
    · rw [hread, min_assoc, min_eq_right hγL.le]
  have hfaceLe : GradedLe (faceIndex A K) (C.scheme.cell L.c) :=
    ⟨hAc, (min_le_right _ _).trans_eq L.c_grade.symm⟩
  have hrest : ∃ w' : L.Dom → ExtOrd, RespectsSemanticsBelow C.rows (C.scheme.cell L.c) w' ∧
      (∀ d, min (w' d) (w₀ L.cL) = min (w d) (w₀ L.cL)) ∧
      ∀ a : C.scheme.below (faceIndex A K), w' (CellScheme.below.mono hfaceLe a) = w₀ (CellScheme.below.mono hfaceLe a) := by
    by_cases hk : 0 < min A.card K
    · refine C.bountiful.extend (faceIndex_mem hA hk) (C.scheme.cell_mem L.c) hfaceLe (hw₀.mono hfaceLe) hw hcapL fun a => ?_
      have hwf : w (CellScheme.below.mono hfaceLe a) = min (w₀ (CellScheme.below.mono hfaceLe a)) (w₀ L.cL) := by
        change releaseShifter τ L.h γ (C.rows.E L.c (CellScheme.below.mono hfaceLe a)) = _
        by_cases hat : T a.1
        · rw [releaseShifter_of_lt (show L.h < C.rows.E L.c (CellScheme.below.mono hfaceLe a) from
            hgap a (a.2.trans hfaceLe) hat), hread]
        · have hlt : w₀ (CellScheme.below.mono hfaceLe a) < γ := hshield (CellScheme.below.mono (faceIndex_mono A hj) a) hat
          unfold releaseShifter; split_ifs
          · rw [hread, min_eq_left ((min_le_left _ _).trans hlt.le)]
          · rw [hread]
      rw [hwf, min_assoc, min_self]
    · exact ⟨w, hw, fun _ => rfl, fun a => (faceIndex_absent hk a).elim⟩
  obtain ⟨w', hw', hcap', hface'⟩ := hrest
  have hw'r : w' L.r = γ := by
    have h := hcap' L.r; rw [hwr, min_eq_left hγL.le] at h
    exact eq_of_capAgree_of_lt (x := γ) (by rw [min_eq_left hγL.le]; exact h.symm) hγL
  have hw'c : w₀ L.cL ≤ w' L.cL := by have h := hcap' L.cL; rw [hwc, min_self] at h; exact h.symm ▸ min_le_left _ _
  have hw'cap (d) : min (w' d) γ = min (w₀ d) γ :=
    calc min (w' d) γ = min (min (w' d) (w₀ L.cL)) γ := by rw [min_assoc, min_eq_right hγL.le]
      _ = min (min (w d) (w₀ L.cL)) γ := by rw [hcap' d]
      _ = min (w d) γ := by rw [min_assoc, min_eq_right hγL.le]
      _ = min (w₀ d) γ := hwcap d
  obtain ⟨v', hv', hcap, hlow⟩ := C.bountiful.extend (C.scheme.cell_mem L.c)
    (effC_mem (L.K_pos.trans_le hj) (L.K_pos.trans_le L.K_le)) (L.domLe hj) hw' hv hγ (fun d => (hw'cap d).symm)
  have hlowD : L.lowD hj v' = w' := funext hlow
  refine ⟨v', hv', fun a => ?_, hcap, ?_⟩
  · by_cases hK : C.scheme.grade a.1 ≤ K
    · let aK : C.scheme.below (faceIndex A K) := ⟨a.1, a.2.1, le_min (a.2.2.trans (min_le_left _ _)) hK⟩
      change L.lowD hj v' (CellScheme.below.mono hfaceLe aK) = L.lowD hj v (CellScheme.below.mono hfaceLe aK)
      rw [hlowD]; exact hface' aK
    · exact eq_of_capAgree_of_lt (hcap _).symm (hshield a fun ht => hK (htop a ht))
  · unfold eC; rw [hlowD]; unfold e
    rw [hw'r, evr_eq_self_of_selfVis hγK, min_eq_right (hγL.le.trans hw'c)]

end SourceGap

/-! ## Complete fields, barrier, and common root -/

open Classical in
private def completeAt {n j : ℕ} {P : SemScheme n} (a : Cell P.scheme → ExtOrd)
    (u : P.scheme.below (effC n j) → ExtOrd) (d : Cell P.scheme) : ExtOrd :=
  if hd : GradedLe (P.scheme.cell d) (effC n j) then u ⟨d, hd⟩ else a d

private theorem completeAt_present {n j : ℕ} {P : SemScheme n} (a : Cell P.scheme → ExtOrd)
    (u : P.scheme.below (effC n j) → ExtOrd) (d : P.scheme.below (effC n j)) :
    completeAt a u d.1 = u d := by unfold completeAt; rw [dite_eq_left d.2]; rfl

private theorem completeAt_future {n j : ℕ} {P : SemScheme n} (a : Cell P.scheme → ExtOrd)
    (u : P.scheme.below (effC n j) → ExtOrd) (d : Cell P.scheme) (hd : j < P.scheme.grade d) :
    completeAt a u d = a d := by
  unfold completeAt; rw [dite_eq_right fun h => (not_le.mpr hd) (h.2.trans (min_le_left _ _))]

private theorem completeAt_cap {n j : ℕ} {P : SemScheme n} (a : Cell P.scheme → ExtOrd)
    {u : P.scheme.below (effC n j) → ExtOrd} {γ : ExtOrd}
    (hcap : ∀ d, min (u d) γ = min (a d.1) γ) (d : Cell P.scheme) :
    min (completeAt a u d) γ = min (a d) γ := by
  unfold completeAt
  split_ifs with hd
  · exact hcap ⟨d, hd⟩
  · rfl

open Classical in
def nonTopMax {F : Type*} [Fintype F] (T : F → Prop) (a : F → ExtOrd) : ExtOrd :=
  (Finset.univ.filter fun d => ¬ T d).sup a

theorem le_nonTopMax {F : Type*} [Fintype F] {T : F → Prop} (a : F → ExtOrd) {d : F} (hd : ¬ T d) :
    a d ≤ nonTopMax T a := by classical exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)

private theorem clipped_activation {F : Type*} [Fintype F] {T : F → Prop} {a a' : F → ExtOrd} {b γ : ExtOrd}
    (hcap : ∀ d, min (a' d) γ = min (a d) γ) (hactive : nonTopMax T a' < min b γ) :
    nonTopMax T a < b := by
  classical
  have hM : nonTopMax T a' = nonTopMax T a := Finset.sup_congr rfl fun d hd =>
    (eq_of_capAgree_of_lt (hcap d)
      (((le_nonTopMax a' (Finset.mem_filter.mp hd).2).trans_lt hactive).trans_le (min_le_right _ _))).symm
  exact hM ▸ hactive.trans_le (min_le_left _ _)

structure CommonRoot {n : ℕ} (P C : SemScheme n) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  A_mem : A ∈ P.scheme.plan
  B_mem : B ∈ C.scheme.plan
  card : A.card = B.card
  face : P.scheme.below (A, A.card) ≃ C.scheme.below (B, B.card)
  grade : ∀ a, P.scheme.grade a.1 = C.scheme.grade (face a).1
  scope : ∀ a b, P.scheme.scope a.1 ⊆ P.scheme.scope b.1 ↔ C.scheme.scope (face a).1 ⊆ C.scheme.scope (face b).1
  row : ∀ (a : P.scheme.below (A, A.card)) (d : P.scheme.below (P.scheme.cell a.1))
    (hd : GradedLe (C.scheme.cell (face ⟨d.1, d.2.trans a.2⟩).1) (C.scheme.cell (face a).1)),
    P.rows.E a.1 d = C.rows.E (face a).1 ⟨(face ⟨d.1, d.2.trans a.2⟩).1, hd⟩

namespace CommonRoot
variable {n : ℕ} {P C : SemScheme n} (R : CommonRoot P C)

def Shared (u : Cell P.scheme → ExtOrd) (v : Cell C.scheme → ExtOrd) : Prop :=
  ∀ a, u a.1 = v (R.face a).1

private def fullP {j : ℕ} (a : P.scheme.below (faceIndex R.A j)) : P.scheme.below (R.A, R.A.card) :=
  ⟨a.1, a.2.1, a.2.2.trans (min_le_left _ _)⟩

private def faceAt (j : ℕ) : P.scheme.below (faceIndex R.A j) ≃ C.scheme.below (faceIndex R.B j) where
  toFun a := ⟨(R.face (R.fullP a)).1, (R.face (R.fullP a)).2.1,
    le_min (R.face (R.fullP a)).2.2 ((R.grade (R.fullP a)).symm.trans_le (a.2.2.trans (min_le_right _ _)))⟩
  invFun a :=
    let fc : C.scheme.below (R.B, R.B.card) := ⟨a.1, a.2.1, a.2.2.trans (min_le_left _ _)⟩
    ⟨(R.face.symm fc).1, (R.face.symm fc).2.1, le_min (R.face.symm fc).2.2 (by
      have hg := R.grade (R.face.symm fc); rw [Equiv.apply_symm_apply] at hg
      exact hg.trans_le (a.2.2.trans (min_le_right _ _)))⟩
  left_inv a := Subtype.ext <| by
    change (R.face.symm (R.face (R.fullP a))).1 = a.1
    exact congrArg Subtype.val (R.face.symm_apply_apply (R.fullP a))
  right_inv a := Subtype.ext <| by
    let fc : C.scheme.below (R.B, R.B.card) := ⟨a.1, a.2.1, a.2.2.trans (min_le_left _ _)⟩
    change (R.face (R.face.symm fc)).1 = a.1
    exact congrArg Subtype.val (R.face.apply_symm_apply fc)

private theorem respects_iff {j : ℕ} (v : C.scheme.below (faceIndex R.B j) → ExtOrd) :
    RespectsSemanticsBelow C.rows (faceIndex R.B j) v ↔
      RespectsSemanticsBelow P.rows (faceIndex R.A j) (fun a => v (R.faceAt j a)) := by
  have h := respects_iff_of_equiv (sem' := P.rows) (sem := C.rows) (R.faceAt j)
    (fun a => R.grade (R.fullP a)) (fun a b => R.scope (R.fullP a) (R.fullP b))
    (fun a d hd => R.row (R.fullP a) d hd) (fun a => v (R.faceAt j a))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h.symm

private theorem shared_complete {j : ℕ} {u : Cell P.scheme → ExtOrd} {v : Cell C.scheme → ExtOrd}
    (h : R.Shared u v) (u' : P.scheme.below (effC n j) → ExtOrd) (v' : C.scheme.below (effC n j) → ExtOrd)
    (hface : ∀ a : P.scheme.below (faceIndex R.A j),
      u' (CellScheme.below.mono (faceIndex_le R.A j) a) =
        v' (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a))) :
    R.Shared (completeAt u u') (completeAt v v') := fun a => by
  by_cases hj : P.scheme.grade a.1 ≤ j
  · let a' : P.scheme.below (faceIndex R.A j) := ⟨a.1, a.2.1, le_min a.2.2 hj⟩
    exact (completeAt_present u u' (CellScheme.below.mono (faceIndex_le R.A j) a')).trans
      ((hface a').trans (completeAt_present v v' (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a'))).symm)
  · rw [completeAt_future u u' a.1 (not_le.mp hj),
      completeAt_future v v' (R.face a).1 (by rw [← R.grade]; exact not_le.mp hj)]
    exact h a

end CommonRoot

/-! ## Family, State, Fibres, and Normalization -/

variable {n K : ℕ} {P C : SemScheme n}

structure Family (P C : SemScheme n) (K : ℕ) where
  root : CommonRoot P C
  gap : SourceGap C K
  p : Cell P.scheme → ExtOrd
  p_lawful : RespectsSemantics P.rows p
  top_grade : ∀ d, p d = ⊤ → P.scheme.grade d ≤ K
  root_sub : root.B ⊆ C.scheme.scope gap.c
  root_gap : ∀ (a : P.scheme.below (root.A, root.A.card)) (ht : p a.1 = ⊤),
    gap.h < C.rows.E gap.c ⟨(root.face a).1,
      ⟨(root.face a).2.1.trans root_sub,
        (root.grade a).symm.trans_le ((top_grade a.1 ht).trans_eq gap.c_grade.symm)⟩⟩

structure State (P C : SemScheme n) where
  u : Cell P.scheme → ExtOrd
  v : Cell C.scheme → ExtOrd
  b : ExtOrd

abbrev Field (P C : SemScheme n) := Cell P.scheme ⊕ (Cell C.scheme ⊕ Unit)

namespace State

def lowerP (S : State P C) (j : ℕ) (d : P.scheme.below (effC n j)) : ExtOrd := S.u d.1
def lowerC (S : State P C) (j : ℕ) (d : C.scheme.below (effC n j)) : ExtOrd := S.v d.1

private def replace (S : State P C) {j : ℕ} (u : P.scheme.below (effC n j) → ExtOrd)
    (v : C.scheme.below (effC n j) → ExtOrd) (b : ExtOrd) : State P C :=
  ⟨completeAt S.u u, completeAt S.v v, b⟩

private theorem replace_lowerP (S : State P C) {j : ℕ} (u : P.scheme.below (effC n j) → ExtOrd)
    (v : C.scheme.below (effC n j) → ExtOrd) (b : ExtOrd) : (S.replace u v b).lowerP j = u :=
  funext (completeAt_present S.u u)

private theorem replace_lowerC (S : State P C) {j : ℕ} (u : P.scheme.below (effC n j) → ExtOrd)
    (v : C.scheme.below (effC n j) → ExtOrd) (b : ExtOrd) : (S.replace u v b).lowerC j = v :=
  funext (completeAt_present S.v v)

def CapEq (γ : ExtOrd) (S S' : State P C) : Prop :=
  (∀ d, min (S'.u d) γ = min (S.u d) γ) ∧ (∀ d, min (S'.v d) γ = min (S.v d) γ) ∧ min S'.b γ = min S.b γ

def profile (S : State P C) : Field P C → ExtOrd
  | .inl d => S.u d
  | .inr (.inl d) => S.v d
  | .inr (.inr _) => S.b

def ofProfile (a : Field P C → ExtOrd) : State P C :=
  ⟨fun d => a (.inl d), fun d => a (.inr (.inl d)), a (.inr (.inr ()))⟩

@[simp] theorem profile_ofProfile (a : Field P C → ExtOrd) : (ofProfile a).profile = a :=
  funext fun f => by rcases f with _ | _ | ⟨⟩ <;> rfl

theorem profile_injective : Function.Injective (profile (P := P) (C := C)) :=
  fun _ _ h => congrArg ofProfile h

def map (σ : ExtOrd → ExtOrd) (S : State P C) : State P C :=
  ⟨fun d => σ (S.u d), fun d => σ (S.v d), σ S.b⟩

theorem profile_map (σ : ExtOrd → ExtOrd) (S : State P C) (d : Field P C) :
    (S.map σ).profile d = σ (S.profile d) := by rcases d with _ | _ | _ <;> rfl

theorem capEq_iff_profile {S S' : State P C} {γ : ExtOrd} :
    S.CapEq γ S' ↔ ∀ d, min (S'.profile d) γ = min (S.profile d) γ :=
  ⟨fun ⟨hu, hv, hb⟩ d => by rcases d with d | d | d; exact hu d; exact hv d; exact hb,
   fun h => ⟨fun d => h (.inl d), fun d => h (.inr (.inl d)), h (.inr (.inr ()))⟩⟩

def normalize (j : ℕ) (S : State P C) : State P C :=
  S.map (PairedSlotIncoming.encoder j (PairedSlotEncoding.values S.profile))

theorem profile_normalize (j : ℕ) (S : State P C) (d : Field P C) :
    (S.normalize j).profile d = PairedSlotEncoding.normalize j S.profile d :=
  (profile_map _ S d).trans (PairedSlotIncoming.encoder_profile j S.profile d)

end State

namespace Family
variable (F : Family P C K)

def maximum (S : State P C) : ExtOrd := nonTopMax (fun d => F.p d = ⊤) S.u

structure Source (j : ℕ) (S : State P C) : Prop where
  lawfulP : RespectsSemanticsBelow P.rows (effC n j) (S.lowerP j)
  lawfulC : RespectsSemanticsBelow C.rows (effC n j) (S.lowerC j)
  shared : F.root.Shared S.u S.v
  futureP : ∀ d, j < P.scheme.grade d → SelfVis 1 (S.u d)
  futureC : ∀ d, j < C.scheme.grade d → SelfVis 1 (S.v d)

structure Admissible (j : ℕ) (S : State P C) : Prop extends F.Source j S where
  cutoff : SelfVis (min j K) S.b
  low : ∀ hj : K ≤ j, F.maximum S < S.b → ∀ d, F.p d = ⊤ → max S.b (F.gap.eC hj (S.lowerC j)) ≤ S.u d

private theorem Source.replace {j : ℕ} {S : State P C} (hS : F.Source j S)
    {u : P.scheme.below (effC n j) → ExtOrd} {v : C.scheme.below (effC n j) → ExtOrd}
    (hu : RespectsSemanticsBelow P.rows (effC n j) u) (hv : RespectsSemanticsBelow C.rows (effC n j) v)
    (b : ExtOrd)
    (hface : ∀ a : P.scheme.below (faceIndex F.root.A j),
      u (CellScheme.below.mono (faceIndex_le F.root.A j) a) =
        v (CellScheme.below.mono (faceIndex_le F.root.B j) (F.root.faceAt j a))) :
    F.Source j (S.replace u v b) where
  lawfulP := by rw [State.replace_lowerP]; exact hu
  lawfulC := by rw [State.replace_lowerC]; exact hv
  shared := F.root.shared_complete hS.shared u v hface
  futureP d hd := by rw [show (S.replace u v b).u d = S.u d from completeAt_future S.u u d hd]; exact hS.futureP d hd
  futureC d hd := by rw [show (S.replace u v b).v d = S.v d from completeAt_future S.v v d hd]; exact hS.futureC d hd

private theorem Source.install_private {j : ℕ} {S : State P C} (hS : F.Source j S)
    {v : C.scheme.below (effC n j) → ExtOrd} (hv : RespectsSemanticsBelow C.rows (effC n j) v)
    {γ : ExtOrd} (hγ : SelfVis (effC n j).2 γ) (hag : ∀ d, min (v d) γ = min (S.lowerC j d) γ) :
    ∃ u, F.Source j (S.replace u v (min S.b γ)) ∧ (∀ d, min (u d) γ = min (S.lowerP j d) γ) := by
  have h : ∃ u, RespectsSemanticsBelow P.rows (effC n j) u ∧ (∀ d, min (u d) γ = min (S.lowerP j d) γ) ∧
      ∀ a : P.scheme.below (faceIndex F.root.A j),
        u (CellScheme.below.mono (faceIndex_le F.root.A j) a) =
          v (CellScheme.below.mono (faceIndex_le F.root.B j) (F.root.faceAt j a)) := by
    by_cases hk : 0 < min F.root.A.card j
    · exact P.bountiful.extend (faceIndex_mem F.root.A_mem hk)
        (effC_mem (hk.trans_le (min_le_right _ _)) ((hk.trans_le (min_le_left _ _)).trans_le (by simpa using Finset.card_le_univ F.root.A)))
        (faceIndex_le F.root.A j) ((F.root.respects_iff _).mp (hv.mono (faceIndex_le F.root.B j))) hS.lawfulP hγ
        fun a => by rw [hag]; exact congrArg (fun x => min x γ) (hS.shared (F.root.fullP a))
    · exact ⟨S.lowerP j, hS.lawfulP, fun _ => rfl, fun a => (faceIndex_absent hk a).elim⟩
  obtain ⟨u, hu, hcap, hface⟩ := h
  exact ⟨u, hS.replace F hu hv _ hface, hcap⟩

private theorem Source.install_donor {j : ℕ} {S : State P C} (hS : F.Source j S)
    {u : P.scheme.below (effC n j) → ExtOrd} (hu : RespectsSemanticsBelow P.rows (effC n j) u)
    {γ : ExtOrd} (hγ : SelfVis (effC n j).2 γ) (hag : ∀ d, min (u d) γ = min (S.lowerP j d) γ) :
    ∃ v, F.Source j (S.replace u v (min S.b γ)) ∧ (∀ d, min (v d) γ = min (S.lowerC j d) γ) := by
  have h : ∃ v, RespectsSemanticsBelow C.rows (effC n j) v ∧ (∀ d, min (v d) γ = min (S.lowerC j d) γ) ∧
      ∀ a : P.scheme.below (faceIndex F.root.A j),
        v (CellScheme.below.mono (faceIndex_le F.root.B j) (F.root.faceAt j a)) =
          u (CellScheme.below.mono (faceIndex_le F.root.A j) a) := by
    by_cases hk : 0 < min F.root.B.card j
    · have hlaw : RespectsSemanticsBelow C.rows (faceIndex F.root.B j)
          (fun a => u (CellScheme.below.mono (faceIndex_le F.root.A j) ((F.root.faceAt j).symm a))) :=
        (F.root.respects_iff _).mpr (by simpa only [Equiv.symm_apply_apply] using hu.mono (faceIndex_le F.root.A j))
      obtain ⟨v, hv, hcap, hface⟩ := C.bountiful.extend (faceIndex_mem F.root.B_mem hk)
        (effC_mem (hk.trans_le (min_le_right _ _)) ((hk.trans_le (min_le_left _ _)).trans_le (by simpa using Finset.card_le_univ F.root.B)))
        (faceIndex_le F.root.B j) hlaw hS.lawfulC hγ fun a => by
          have ha := hag (CellScheme.below.mono (faceIndex_le F.root.A j) ((F.root.faceAt j).symm a))
          have hs := hS.shared (F.root.fullP ((F.root.faceAt j).symm a))
          change S.u ((F.root.faceAt j).symm a).1 = S.v (F.root.faceAt j ((F.root.faceAt j).symm a)).1 at hs
          rw [Equiv.apply_symm_apply] at hs
          exact (congrArg (fun x => min x γ) hs.symm).trans ha.symm
      exact ⟨v, hv, hcap, fun a => by simpa using hface (F.root.faceAt j a)⟩
    · exact ⟨S.lowerC j, hS.lawfulC, fun _ => rfl, fun a => (faceIndex_absent hk (F.root.faceAt j a)).elim⟩
  obtain ⟨v, hv, hcap, hface⟩ := h
  exact ⟨v, hS.replace F hu hv _ (fun a => (hface a).symm), hcap⟩

private theorem frontier_cap {j : ℕ} (hj : K ≤ j) {v v' : C.scheme.below (effC n j) → ExtOrd}
    {γ : ExtOrd} (hγ : SelfVis K γ) (hag : ∀ d, min (v' d) γ = min (v d) γ) :
    min (F.gap.eC hj v') γ = min (F.gap.eC hj v) γ := by
  have he (w : F.gap.Dom → ExtOrd) : F.gap.e (fun d => min (w d) γ) = min (F.gap.e w) γ := by
    unfold SourceGap.e; rw [evr_min_of_selfVis hγ le_rfl le_rfl, min_min_min_comm, min_self]
  unfold SourceGap.eC; rw [← he, ← he]; congr 1
  exact funext fun d => hag (CellScheme.below.mono (F.gap.domLe hj) d)

private theorem replace_face0 {j : ℕ} {S : State P C} {u : P.scheme.below (effC n j) → ExtOrd}
    {v : C.scheme.below (effC n j) → ExtOrd} {b : ExtOrd} (hQ : F.Source j (S.replace u v b))
    (a : P.scheme.below (faceIndex F.root.A j)) :
    u (CellScheme.below.mono (faceIndex_le F.root.A j) a) =
      v (CellScheme.below.mono (faceIndex_le F.root.B j) (F.root.faceAt j a)) := by
  have h := hQ.shared (F.root.fullP a)
  change (S.replace u v b).lowerP j (CellScheme.below.mono (faceIndex_le F.root.A j) a) =
    (S.replace u v b).lowerC j (CellScheme.below.mono (faceIndex_le F.root.B j) (F.root.faceAt j a)) at h
  simpa only [State.replace_lowerP, State.replace_lowerC] using h

private theorem replace_adm_of_le {j : ℕ} (hj : K ≤ j) {S : State P C} (hS : F.Admissible j S)
    {u : P.scheme.below (effC n j) → ExtOrd} {v : C.scheme.below (effC n j) → ExtOrd} {γ : ExtOrd}
    (hγ : SelfVis (effC n j).2 γ) (hQ : F.Source j (S.replace u v (min S.b γ)))
    (hcap : S.CapEq γ (S.replace u v (min S.b γ))) (hvcap : ∀ d, min (v d) γ = min (S.lowerC j d) γ)
    (hη : F.maximum (S.replace u v (min S.b γ)) < min S.b γ → max (min S.b γ) (F.gap.eC hj v) ≤ γ) :
    F.Admissible j (S.replace u v (min S.b γ)) := by
  have hγK : SelfVis K γ := hγ.mono (le_min hj F.gap.K_le)
  have hbvis : SelfVis K (min S.b γ) := selfVis_min (by simpa only [min_eq_right hj] using hS.cutoff) hγK
  refine ⟨hQ, by change SelfVis (min j K) (min S.b γ); simpa only [min_eq_right hj] using hbvis, fun _ hm d hd => ?_⟩
  have hmold := clipped_activation hcap.1 hm
  have hfloor : min (max (min S.b γ) (F.gap.eC hj v)) γ = min (max S.b (F.gap.eC hj (S.lowerC j))) γ :=
    floor_min (by rw [min_assoc, min_self]) (F.frontier_cap hj hγK hvcap)
  change max (min S.b γ) (F.gap.eC _ ((S.replace u v _).lowerC j)) ≤ (S.replace u v _).u d
  rw [State.replace_lowerC]
  calc max (min S.b γ) (F.gap.eC hj v) = min (max (min S.b γ) (F.gap.eC hj v)) γ := (min_eq_left (hη hm)).symm
    _ = min (max S.b (F.gap.eC hj (S.lowerC j))) γ := hfloor
    _ ≤ min (S.u d) γ := min_le_min_right _ (hS.low hj hmold d hd)
    _ = min ((S.replace u v (min S.b γ)).u d) γ := (hcap.1 d).symm
    _ ≤ (S.replace u v (min S.b γ)).u d := min_le_left _ _

theorem private_lift {j : ℕ} {S : State P C} (hS : F.Admissible j S)
    {v : C.scheme.below (effC n j) → ExtOrd} (hv : RespectsSemanticsBelow C.rows (effC n j) v)
    {γ : ExtOrd} (hγ : SelfVis (effC n j).2 γ) (hag : ∀ d, min (v d) γ = min (S.lowerC j d) γ) :
    ∃ S', F.Admissible j S' ∧ S'.lowerC j = v ∧ S.CapEq γ S' := by
  obtain ⟨u, hQ, hucap⟩ := hS.toSource.install_private F hv hγ hag
  let Q := S.replace u v (min S.b γ)
  have hcap : S.CapEq γ Q := ⟨completeAt_cap S.u hucap, completeAt_cap S.v hag, by
    change min (min S.b γ) γ = min S.b γ; rw [min_assoc, min_self]⟩
  by_cases hj : K ≤ j
  · have hface0 := F.replace_face0 hQ
    have hγK : SelfVis K γ := hγ.mono (le_min hj F.gap.K_le)
    have hbvis : SelfVis K (min S.b γ) := selfVis_min (by simpa only [min_eq_right hj] using hS.cutoff) hγK
    by_cases hact : F.maximum Q < min S.b γ ∧ γ < max (min S.b γ) (F.gap.eC hj v)
    · obtain ⟨hm, hη⟩ := hact
      have hlow := hS.low hj (clipped_activation hcap.1 hm)
      have hfloor := floor_min (by rw [min_assoc, min_self] : min (min S.b γ) γ = min S.b γ) (F.frontier_cap hj hγK hag)
      have hγfloor : γ ≤ max S.b (F.gap.eC hj (S.lowerC j)) := by
        rw [min_eq_right hη.le] at hfloor; exact min_eq_right_iff.mp hfloor.symm
      have htopγ (d : P.scheme.below (effC n j)) (hd : F.p d.1 = ⊤) : γ ≤ u d :=
        le_of_capAgree_of_le (hucap d).symm (hγfloor.trans (hlow d.1 hd))
      obtain ⟨u', hu', hnon, htop, hface⟩ := exists_retarget_restore F.p_lawful F.gap.K_pos
        (F.gap.K_pos.trans_le F.gap.K_le) hj F.top_grade (by simpa only [State.replace_lowerP] using hQ.lawfulP)
        hbvis (bot_lt_iff_ne_bot.mpr fun h => not_lt_bot (h ▸ hm))
        (fun d hd => by simpa only [Q, State.replace, completeAt_present] using (le_nonTopMax Q.u hd).trans_lt hm)
        (fun d hd => (min_le_right _ _).trans (htopγ d hd))
        (TopSupport.selfVis_max_of hbvis (F.gap.e_selfVis (F.gap.lowD_respects hj hv))) (le_max_left _ _)
        F.root.A_mem ((F.root.respects_iff _).mp (hv.mono (faceIndex_le F.root.B j)))
        (fun a _ => (hface0 a).symm)
        (fun a ha => max_le ((min_le_right _ _).trans ((htopγ _ ha).trans_eq (hface0 a)))
          (F.gap.e_le_of_gap (F.gap.lowD_respects hj hv) _ (F.root_gap (F.root.fullP a) ha)))
      have hcap' (d) : min (u' d) γ = min (S.lowerP j d) γ := by
        by_cases hd : F.p d.1 = ⊤
        · change min (u' d) γ = min (S.u d.1) γ
          rw [min_eq_right (hη.le.trans (htop d hd)), min_eq_right (hγfloor.trans (hlow d.1 hd))]
        · rw [hnon d hd, hucap d]
      refine ⟨S.replace u' v (min S.b γ),
        ⟨hS.toSource.replace F hu' hv _ hface,
          by change SelfVis (min j K) (min S.b γ); simpa only [min_eq_right hj] using hbvis,
          fun _ _ d hd => by
            change max (min S.b γ) (F.gap.eC _ ((S.replace u' v _).lowerC j)) ≤ completeAt S.u u' d
            rw [State.replace_lowerC, completeAt_present S.u u'
              ⟨d, Finset.subset_univ _, le_min ((F.top_grade d hd).trans hj) (gradeC_le d)⟩]
            exact htop _ hd⟩,
        S.replace_lowerC _ _ _, ⟨completeAt_cap S.u hcap', completeAt_cap S.v hag, by
          change min (min S.b γ) γ = min S.b γ; rw [min_assoc, min_self]⟩⟩
    · exact ⟨Q, F.replace_adm_of_le hj hS hγ hQ hcap hag (fun hm => not_lt.mp fun h => hact ⟨hm, h⟩),
        S.replace_lowerC _ _ _, hcap⟩
  · exact ⟨Q, ⟨hQ, selfVis_min hS.cutoff (hγ.mono (le_min (min_le_left _ _) ((min_le_right _ _).trans F.gap.K_le))),
      fun h => (hj h).elim⟩, S.replace_lowerC _ _ _, hcap⟩

theorem donor_lift {j : ℕ} {S : State P C} (hS : F.Admissible j S)
    {u : P.scheme.below (effC n j) → ExtOrd} (hu : RespectsSemanticsBelow P.rows (effC n j) u)
    {γ : ExtOrd} (hγ : SelfVis (effC n j).2 γ) (hag : ∀ d, min (u d) γ = min (S.lowerP j d) γ) :
    ∃ S', F.Admissible j S' ∧ S'.lowerP j = u ∧ S.CapEq γ S' := by
  obtain ⟨v, hQ, hvcap⟩ := hS.toSource.install_donor F hu hγ hag
  let Q := S.replace u v (min S.b γ)
  have hcap : S.CapEq γ Q := ⟨completeAt_cap S.u hag, completeAt_cap S.v hvcap, by
    change min (min S.b γ) γ = min S.b γ; rw [min_assoc, min_self]⟩
  by_cases hj : K ≤ j
  · have hface0 := F.replace_face0 hQ
    have hγK : SelfVis K γ := hγ.mono (le_min hj F.gap.K_le)
    have hbvis : SelfVis K (min S.b γ) := selfVis_min (by simpa only [min_eq_right hj] using hS.cutoff) hγK
    by_cases hact : F.maximum Q < min S.b γ ∧ γ < F.gap.eC hj v
    · obtain ⟨hm, he⟩ := hact
      have hmold := clipped_activation hcap.1 hm
      have hfloor := floor_min (by rw [min_assoc, min_self] : min (min S.b γ) γ = min S.b γ) (F.frontier_cap hj hγK hvcap)
      have hγfloor : γ ≤ max S.b (F.gap.eC hj (S.lowerC j)) := by
        rw [min_eq_right (he.le.trans (le_max_right _ _))] at hfloor; exact min_eq_right_iff.mp hfloor.symm
      have hbot : γ ≠ ⊥ := ne_bot_of_gt ((bot_le.trans_lt hm).trans_le (min_le_right _ _))
      let T (d : Cell C.scheme) : Prop :=
        ∃ a : P.scheme.below (F.root.A, F.root.A.card), (F.root.face a).1 = d ∧ F.p a.1 = ⊤
      obtain ⟨v', hv', hface', hv'cap, he'⟩ := F.gap.exists_release hj
        (by simpa only [State.replace_lowerC] using hQ.lawfulC) hγ hbot he F.root.B_mem F.root_sub T
        (fun _ ⟨b, hb, ht⟩ => hb ▸ (F.root.grade b).symm ▸ F.top_grade b.1 ht)
        (fun a ha ⟨b, hb, ht⟩ => by
          have heq : (⟨a.1, ha⟩ : F.gap.Dom) = ⟨(F.root.face b).1, ⟨(F.root.face b).2.1.trans F.root_sub,
              (F.root.grade b).symm.trans_le ((F.top_grade b.1 ht).trans_eq F.gap.c_grade.symm)⟩⟩ := Subtype.ext hb.symm
          rw [heq]; exact F.root_gap b ht)
        (fun a ha => by
          have hn : F.p ((F.root.faceAt j).symm a).1 ≠ ⊤ := fun ht => ha
            ⟨F.root.fullP ((F.root.faceAt j).symm a), congrArg Subtype.val ((F.root.faceAt j).apply_symm_apply a), ht⟩
          have h := ((le_nonTopMax Q.u hn).trans_lt hm).trans_le (min_le_right _ _)
          have h' : u (CellScheme.below.mono (faceIndex_le F.root.A j) ((F.root.faceAt j).symm a)) < γ := by
            change Q.lowerP j (CellScheme.below.mono (faceIndex_le F.root.A j) ((F.root.faceAt j).symm a)) < γ at h
            simpa only [Q, State.replace_lowerP] using h
          rw [hface0 ((F.root.faceAt j).symm a)] at h'
          simpa only [Equiv.apply_symm_apply] using h')
      refine ⟨S.replace u v' (min S.b γ),
        ⟨hS.toSource.replace F hu hv' _ (fun a => (hface0 a).trans (hface' (F.root.faceAt j a)).symm),
          by change SelfVis (min j K) (min S.b γ); simpa only [min_eq_right hj] using hbvis,
          fun _ _ d hd => by
            change max (min S.b γ) (F.gap.eC _ ((S.replace u v' _).lowerC j)) ≤ completeAt S.u u d
            rw [State.replace_lowerC, he', max_eq_right (min_le_right _ _),
              completeAt_present S.u u ⟨d, Finset.subset_univ _, le_min ((F.top_grade d hd).trans hj) (gradeC_le d)⟩]
            exact le_of_capAgree_of_le (hag _).symm (hγfloor.trans (hS.low hj hmold d hd))⟩,
        S.replace_lowerP _ _ _, ⟨completeAt_cap S.u hag,
          completeAt_cap S.v (fun d => (hv'cap d).trans (hvcap d)), by
            change min (min S.b γ) γ = min S.b γ; rw [min_assoc, min_self]⟩⟩
    · exact ⟨Q, F.replace_adm_of_le hj hS hγ hQ hcap hvcap
        (fun hm => max_le (min_le_right _ _) (not_lt.mp fun h => hact ⟨hm, h⟩)), S.replace_lowerP _ _ _, hcap⟩
  · exact ⟨Q, ⟨hQ, selfVis_min hS.cutoff (hγ.mono (le_min (min_le_left _ _) ((min_le_right _ _).trans F.gap.K_le))),
      fun h => (hj h).elim⟩, S.replace_lowerP _ _ _, hcap⟩

def zero : State P C := ⟨fun _ => ⊥, fun _ => ⊥, ⊥⟩

theorem zero_admissible (j : ℕ) : F.Admissible j (zero : State P C) :=
  ⟨⟨RespectsSemanticsBelow.bot _ _, RespectsSemanticsBelow.bot _ _, fun _ => rfl,
    fun _ _ => selfVis_bot _, fun _ _ => selfVis_bot _⟩, selfVis_bot _, fun _ h => (not_lt_bot h).elim⟩

theorem private_bottom_supply {j : ℕ} {v : C.scheme.below (effC n j) → ExtOrd}
    (hv : RespectsSemanticsBelow C.rows (effC n j) v) :
    ∃ S : State P C, F.Admissible j S ∧ S.lowerC j = v := by
  obtain ⟨u, hQ, -⟩ := (F.zero_admissible j).toSource.install_private F hv (selfVis_bot _) (fun _ => by simp only [min_bot_right])
  exact ⟨(zero : State P C).replace u v ⊥, ⟨hQ, selfVis_bot _, fun _ hm => (not_lt_bot hm).elim⟩, State.replace_lowerC _ _ _ _⟩

theorem donor_bottom_supply {j : ℕ} {u : P.scheme.below (effC n j) → ExtOrd}
    (hu : RespectsSemanticsBelow P.rows (effC n j) u) :
    ∃ S : State P C, F.Admissible j S ∧ S.lowerP j = u := by
  obtain ⟨v, hQ, -⟩ := (F.zero_admissible j).toSource.install_donor F hu (selfVis_bot _) (fun _ => by simp only [min_bot_right])
  exact ⟨(zero : State P C).replace u v ⊥, ⟨hQ, selfVis_bot _, fun _ hm => (not_lt_bot hm).elim⟩, State.replace_lowerP _ _ _ _⟩

theorem Admissible.map {j : ℕ} {S : State P C} (hS : F.Admissible j S)
    {σ : ExtOrd → ExtOrd} (hσ : Witness (gTop j) σ) (hj : 1 ≤ j) (hbot : ∀ x, σ x = ⊥ → x = ⊥) :
    F.Admissible j (S.map σ) where
  lawfulP := map_respects_of_bottom_reflecting hS.lawfulP (fun d => d.2.2.trans (min_le_left _ _)) (boundedMap_of_witness hσ) hbot
  lawfulC := map_respects_of_bottom_reflecting hS.lawfulC (fun d => d.2.2.trans (min_le_left _ _)) (boundedMap_of_witness hσ) hbot
  shared a := congrArg σ (hS.shared a)
  futureP d hd := selfVis_map hσ hj (hS.futureP d hd)
  futureC d hd := selfVis_map hσ hj (hS.futureC d hd)
  cutoff := selfVis_map hσ (min_le_left _ _) hS.cutoff
  low hK hm d hd := by
    classical
    have hmap : F.maximum (S.map σ) = σ (F.maximum S) := by
      unfold maximum nonTopMax; rw [Finset.apply_sup_eq_sup_comp σ (fun _ _ => hσ.mono.map_max) hσ.bot]; rfl
    rw [hmap] at hm
    have hm' : F.maximum S < S.b := lt_of_not_ge fun h => not_le.mpr hm (hσ.mono h)
    change max (σ S.b) (min (σ (S.v F.gap.c)) (extVisibilityReplace (σ (S.v F.gap.r.1)) K K)) ≤ σ (S.u d)
    rw [← map_comm hσ hK _ le_rfl, ← hσ.mono.map_min, ← hσ.mono.map_max]
    exact hσ.mono (hS.low hK hm' d hd)

theorem normalize_admissible {j : ℕ} (hj : 1 ≤ j) {S : State P C} (hS : F.Admissible j S) :
    F.Admissible j (S.normalize j) :=
  hS.map F (PairedSlotIncoming.encoder_witness j _) hj (PairedSlotIncoming.encoder_reflects_bottom j _)

theorem normalize_inventory (j : ℕ) {S : State P C} (hp : ∀ d, S.profile d ≠ ⊤) :
    (S.normalize j).profile ∈ CanonicalPairedProfiles.inventory (Field P C) j :=
  (funext (State.profile_normalize j S)).symm ▸ CanonicalPairedProfiles.normalize_mem_inventory _ _ hp

end Family
end
end VaughtConjecture.Knight.LowOnly
