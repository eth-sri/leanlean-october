module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks4
public import Chazelle.Core.SweepEvStartM
public import Chazelle.Core.SweepEvCount

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, mathematics)

* `chordFamily_pair`: one polygon carries the heights of the chords of `S₂` and of `F₂⁺` (the
  polygon of the family facts is only a height table).
* `stops_sorted`, `stops_two`, `stops_ge`: the stop records of stage 2 are sorted by offset, at
  most two share an offset (`tie_third`), all offsets are at least `Lst`.
* `evInv_start`: **the invariant at the start key** from the labels of the anchored stops at the
  start key (`evInv_anchor`, or `evInv_pocket`), or, when no stop at the start key is anchored, the
  region faced before the end of the right stretch (`startTask`).
-/

namespace Chazelle.Core.SweepEv

open Set Sweep
open Chazelle.Visibility (hseg)

@[expose] public section

/-! ## A height table for two families -/

variable {F S₂ Λ Λ' : Set (Set Point)} {c Z : Set Point} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {i i' : ℕ}

/-- A polygon whose vertices carry the heights of the chords of a finite family. -/
noncomputable def hPolyS (F : Set (Set Point)) (hfin : F.Finite) : Polygon :=
  ⟨hfin.toFinset.toList.map fun c => (0, (Merge.lend c).2)⟩

theorem hPolyS_vtx (hfin : F.Finite) {C : Chain}
    (hc : c ∈ F) (hcC : c ∈ C.augChords) :
    ∃ h, h < (hPolyS F hfin).n ∧ ∃ a b, c = hseg ((hPolyS F hfin).vtx h).2 a b := by
  obtain ⟨h, hh, he⟩ := List.mem_iff_getElem.1 (show (0, (Merge.lend c).2) ∈ (hPolyS F hfin).vertices by
      exact List.mem_map.2 ⟨c, by simp [hc], rfl⟩)
  obtain ⟨y, a, b, -, -, hcd, hl, -⟩ := Merge.augChords_spec hcC
  refine ⟨h, hh, a, b, ?_⟩
  grind [Polygon.vtx]

/-- **One polygon for the families `S₂` and `F₂⁺`.** -/
theorem chordFamily_pair (J : Merge.Junction)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) :
    ∃ Q, J.right.model.ChordFamily Q S₂ ∧
      J.whole.model.ChordFamily Q (J.F₂plus S₂) := by
  have hfin := hS₂f.union (F₂plus_finite J hS₂f)
  refine ⟨hPolyS _ hfin, ⟨hS₂f, hS₂, fun c hc => hPolyS_vtx hfin (Or.inl hc) (hS₂ hc)⟩,
    ⟨F₂plus_finite J hS₂f, F₂plus_subset J hS₂, fun c hc =>
      hPolyS_vtx hfin (Or.inr hc) (F₂plus_subset J hS₂ hc)⟩⟩

/-! ## The stop records -/

section Stops

variable {P : Polygon} {J : Merge.Junction} {N₂ : NF}

/-- The offset of a stop record. -/
noncomputable def _root_.Chazelle.Polygon.soff (P : Polygon) (J : Merge.Junction) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
  J.oW (r.1 + J.whole.model.param P.sheared ⟨r.1, r.2.1⟩)

theorem stopsOf_getElem (hi : i < rs.length) :
    (stopsOf J P.sheared N₂ rs)[i]'(by simp [stopsOf, hi]) =
      ((rs[i]).1, J.whole.model.param P.sheared ⟨(rs[i]).1, (rs[i]).2.1⟩,
        J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2) := by
  simp [stopsOf]

section
variable (hst : StopsOK J (N₂.F J.right.model P.sheared) (stopsOf J P.sheared N₂ rs))
include hst

/-- The facts of the stop `i`: its chord, attached at its position, on the `C₁` part. -/
theorem stop_facts
    (hi : i < rs.length) :
    J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2 ∈
        J.F₂plus (N₂.F J.right.model P.sheared) ∧
      StopChord2 J (N₂.F J.right.model P.sheared)
        (J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2) ∧
      J.whole.model.W.SideAttach
        (J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2) (rs[i]).1
        (J.whole.model.param P.sheared ⟨(rs[i]).1, (rs[i]).2.1⟩) ∧
      (Lst J) ≤ P.soff J rs[i] := by
  have hi' : i < (stopsOf J P.sheared N₂ rs).length := by simp [stopsOf, hi]
  have h := hst.1 _ (List.getElem_mem hi')
  rw [stopsOf_getElem hi] at h
  exact h

/-- **The stops are sorted by offset.** -/
theorem stops_sorted
    (hii : i ≤ i') (hi' : i' < rs.length) :
    P.soff J (rs[i]'(by omega)) ≤ P.soff J rs[i'] := by
  rcases hii.lt_or_eq with h | rfl
  · have_hl
    have := auto List.pairwise_iff_getElem.1 hst.2.2.1 i i'
    rw [stopsOf_getElem, stopsOf_getElem] at this
    exact this
  grind

end

/-- **At most two stops share an offset.** -/
theorem stops_two (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N₂)
    (hst : StopsOK J (N₂.F J.right.model P.sheared) (stopsOf J P.sheared N₂ rs))
    (hi : i + 2 < rs.length) :
    P.soff J (rs[i]'(by omega)) < P.soff J rs[i + 2] := by
  set_S₂
  have hS₂ : S₂ ⊆ J.right.augChords := hN.1.2.1
  have hC := corr_right0 J hP hS₂ hN.1.1
  have h01 := auto stops_sorted hst (i := i) (i' := i + 1)
  have h12 := auto stops_sorted hst (i := i + 1) (i' := i + 2)
  by_contra hlt
  obtain ⟨f0, -, a0, -⟩ := auto stop_facts hst (i := i)
  obtain ⟨f1, -, a1, -⟩ := auto stop_facts hst (i := i + 1)
  obtain ⟨f2, -, a2, -⟩ := auto stop_facts
  obtain ⟨p01, t01⟩ := pos_eq_of_oW hP hS₂ hN.1.1 a0.1 a1.1 a0.2.1 a0.2.2.1 a1.2.1 a1.2.2.1 (show P.soff J (rs[i]'(by omega)) = P.soff J (rs[i + 1]'(by omega)) by linarith)
  obtain ⟨p02, t02⟩ := pos_eq_of_oW hP hS₂ hN.1.1 a0.1 a2.1 a0.2.1 a0.2.2.1 a2.2.1 a2.2.2.1 (show P.soff J (rs[i]'(by omega)) = P.soff J rs[i + 2] by linarith)
  -- the chords are pairwise distinct (no duplicate stops)
  have_hl
  have dist : ∀ a b ha (hb : b < rs.length), a ≠ b →
      (rs[a]).1 = (rs[b]).1 →
      J.whole.model.param P.sheared ⟨(rs[a]).1, (rs[a]).2.1⟩ =
        J.whole.model.param P.sheared ⟨(rs[b]).1, (rs[b]).2.1⟩ →
      J.stopSet P.sheared N₂ (rs[a]).2.2.1 (rs[a]).2.2.2.1 (rs[a]).2.2.2.2 ≠
        J.stopSet P.sheared N₂ (rs[b]).2.2.1 (rs[b]).2.2.2.1 (rs[b]).2.2.2.2 := by
    intro a b ha hb hab h1 h2 h3
    apply hab
    exact (List.Nodup.getElem_inj_iff hst.2.2.2 (hi := by rw [hl]; exact ha) (hj := by rw [hl]; omega)).1 (by grind [stopsOf_getElem])
  have d01 := dist i (i + 1) (by omega) (by omega) (by omega) p01 t01
  have d02 := dist i (i + 2) (by omega) (by omega) (by omega) p02 t02
  have d12 := dist (i + 1) (i + 2) (by omega) (by omega) (by omega) (p01.symm.trans p02)
    (t01.symm.trans t02)
  rw [← t01, ← p01] at a1
  rw [← t02, ← p02] at a2
  rcases tie_third hC.hM hC.hF f0 f1 f2 d01 a0 a1 a2 with h | h
  all_goals grind

end Stops

/-! ## Labels -/

theorem evSideLab_mono {J : Merge.Junction}
 (h : Λ ⊆ Λ') (hl : EvSideLab J S₂ Λ Z) : EvSideLab J S₂ Λ' Z :=
  fun G hG ρ hρ hS => by
    obtain ⟨L⟩ := hl G hG ρ hρ hS
    grind [EvVal]

/-- The walk edge of the vertex at the end of the right stretch in the walk of `C₂`. -/
noncomputable def vEnd (J : Merge.Junction) : ℕ :=
  (6 + J.right.tpos 0 + (dq J.rL1 J.rδ (J.rL1 + J.rL2 - 1) + 1)) %
    J.right.model.W.n

/-- The start key. -/
noncomputable def pK0 (J : Merge.Junction) : ℕ := (gW J + Lst J) % J.whole.model.W.n

/-! ## The invariant at the start -/

/-- **The invariant at the start key.**  The label set contains the labels of every anchored stop
at the start key; if there is none, it is `{V}` for the region `V` faced before the end of the
right stretch. -/
theorem evInv_start {P : Polygon} {J : Merge.Junction} {N₂ : NF} (hP : J.P.Simple)
    (hN : J.right.model.IsNF P.sheared N₂)
    (hlen : ax.length = rs.length)
    (hst : StopsOK J (N₂.F J.right.model P.sheared) (stopsOf J P.sheared N₂ rs))
    (haux : ∀ i (hi : i < rs.length), AuxOK P J N₂
      (J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2) (ax[i]'(by omega)))
    (hΛ : ∀ i (hi : i < rs.length), P.soff J rs[i] = Lst J → (ax[i]'(by omega)).1 = 1 →
      labSet J P.sheared N₂ (ax[i]'(by omega)).2.1 (ax[i]'(by omega)).2.2.1
        (ax[i]'(by omega)).2.2.2.1 0 0 ⊆ Λ)
    (hB : (∀ i (hi : i < rs.length), P.soff J rs[i] = Lst J → (ax[i]'(by omega)).1 ≠ 1) →
      ∃ V ∈ J.right.model.regions (N₂.F J.right.model P.sheared),
        BeforeFaces J.right.model (vEnd J) 0 V ∧ Λ = {V}) :
    EvInv J (N₂.F J.right.model P.sheared) (Lst J) Λ := by
  set_S₂
  have hS₂ : S₂ ⊆ J.right.augChords := hN.1.2.1
  have hC := corr_right0 J hP hS₂ hN.1.1
  obtain ⟨Q', hQ₂, hQF⟩ := chordFamily_pair J hS₂ hN.1.1
  obtain ⟨⟨hpKn, -⟩, hoK, hstop⟩ := startMathTask P J N₂ hP hN
  set pK := (gW J + Lst J) % J.whole.model.W.n with hpKd
  have hL0 := Lst_pos J
  -- every chord at the start key is a stop at the start key
  have atKey : ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK 0 →
      ∃ i, ∃ hi : i < rs.length, P.soff J rs[i] = Lst J ∧
        J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2 = e := by
    intro e he hA
    obtain ⟨k⟩ := List.mem_iff_getElem.1 (auto hst.2.1 e he (hstop e he hA) pK 0)
    grind [Polygon.soff, stopsOf]
  -- a stop at the start key is attached at the start key
  by_cases hanc : ∃ i, ∃ hi : i < rs.length, P.soff J rs[i] = Lst J ∧ (ax[i]'(by omega)).1 = 1
  · obtain ⟨i₀, hi₀, ho₀, ha₀⟩ := hanc
    have hZb := ((haux i₀ hi₀).2.1).1 ha₀
    rw [← show J.oW (pK + 0) = Lst J by omega]
    by_cases hpock : ∃ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK 0 ∧
        ∃ q s, J.whole.model.W.SideAttach e q s ∧ J.oW (q + s) = 0
    · obtain ⟨e, he, heK, q, s, hQ, hQ0⟩ := hpock
      exact evInv_pocket he heK hQ (by
          intro h
          obtain ⟨rfl, rfl⟩ := hC.hM.attach_unique (hC.hF he) heK hQ h
          grind) (by grind) hQ0 Λ
    push Not at hpock
    unfold EvBrk at hZb
    push Not at hZb
    obtain ⟨pz, tz, hZz, hzL⟩ := hZb
    exact evInv_anchor hP hQ₂ hQF (noTieV hP hS₂) hpKn le_rfl one_pos (by grind) ((stop_facts hst hi₀).1) ((show ∀ i (hi : i < rs.length), P.soff J rs[i] = Lst J →
      J.whole.model.W.SideAttach
        (J.stopSet P.sheared N₂ (rs[i]).2.2.1 (rs[i]).2.2.2.1 (rs[i]).2.2.2.2) pK 0 by
          intro i hi ho
          obtain ⟨-, -, hA, -⟩ := stop_facts hst hi
          obtain ⟨h1⟩ := pos_eq_of_oW hP hS₂ hN.1.1 hA.1 hpKn hA.2.1 hA.2.2.1 le_rfl one_pos (show P.soff J rs[i] = J.oW (pK + 0) by grind)
          grind) i₀ hi₀ ho₀) hZz
      hzL (by omega) fun e he heK hnb _ => by
        obtain ⟨j, hj, hoj, rfl⟩ := atKey e he heK
        have haj : (ax[j]'(by omega)).1 = 1 := ((haux j hj).2.1).2 hnb
        exact evSideLab_mono (by grind)
          ((haux j hj).2.2.2.2.2.1 haj (hpock _ he heK))
  · push Not at hanc
    obtain ⟨V, hV, hW, rfl⟩ := hB hanc
    refine startTask J Q' S₂ hP hQ₂ hQF (fun e he hA => ?_) V hV hW
    obtain ⟨j, hj, hoj, rfl⟩ := atKey e he hA
    by_contra hb
    exact hanc j hj hoj (((haux j hj).2.1).2 hb)
