module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleDeg

/-!
# Lemma 3.6 (WP-H), part 21: the ray up to the stopping point

Two facts of the main phase of the query:

* `chord_free`: before the chord next to the origin (the first chord at the ray's height ahead
  of the effective origin `ζ`), the ray meets no chord of the normal form.
* `cand_of_stop`: every arc whose closed point set contains the stopping point is a candidate:
  the arc located for one of the four walk positions of the stopping point, or its successor or
  predecessor on the spine.
-/

namespace Chazelle.Core.OracleR

open OracleQ
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)

@[expose] public section

variable {i t v e : ℕ} {z X : Point}

variable {P : Polygon} {C : Chain} {V : QV} {m : ℕ → ℕ} {N : NF}

section
variable (h : ChordRecOK P C V m N)
include h

/-- **The chord table lists every chord.** -/
theorem ChordRecOK.surj (hi : i < V.K) :
    ∃ q, q < V.K ∧ chAt m V q = i := by
  classical
  have hsub : (Finset.range V.K).image (chAt m V) ⊆ Finset.range V.K := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (h.lt q (Finset.mem_range.1 hq))
  have hcard : ((Finset.range V.K).image (chAt m V)).card = V.K := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact h.inj a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have heq := auto Finset.eq_of_subset_of_card_le
  grind

/-- **No chord before the stopping point.** -/
theorem chord_free (hs : SemOK P C V z)
    (hnp : NotPast C V z) (hpart : PartC P C V m t) {x : ℝ}
    (h1 : 0 < sgnOf V.σb * (x - ζOf C V z))
    (h2 : FoundC V m t → sgnOf V.σb * (x - xv P C V (nearC V m t) V.hz) < 0) :
    ((x, (P.sheared.vtx V.hz).2)) ∉ ⋃₀ N.F C.model P.sheared := by
  rintro ⟨c, ⟨r, hr, rfl⟩, hmem⟩
  obtain_i_3
  have hiK : i < V.K := by rw [h.K]; omega
  rw [show N.chords[i] = N.chord i by grind [NF.chord]] at hmem
  obtain ⟨q, hq, rfl⟩ := h.surj hiK
  obtain ⟨hhn, -, hC, hS, EL, ER⟩ := h.facts (h.lt q hq)
  rw [hS] at hmem
  obtain ⟨hy, hxa, hxb⟩ := hmem
  have hhz :=
    ((heights_ne h.hT hhn hs.hv.hz_lt).1 hy.symm)
  rw [hhz] at hxa hxb EL ER hC
  obtain ⟨ht, hpre, hpost⟩ := hpart
  by_cases hσ : V.σb = 1
  · rw [sgnOf_one hσ, one_mul] at h1
    rw [sgnOf_one hσ, one_mul] at h2
    by_cases hqt : q < t
    · -- behind the origin: the right end is not ahead
      have := hpre q hqt
      rw [chPr_iff] at this
      rcases this.2 with h' | ⟨-, h', -⟩
      · omega
      · have hb := not_lt.1 fun hh => h' hσ ((endGtZ_iff hσ hs.zo hnp ER.good).2 hh)
        linarith
    · -- ahead: the chord at `t` is found, and its left end is not after ours
      push Not at hqt
      have htK : t < V.K := by omega
      have hle := h.sorted t q hqt hq
      have hnot := hpost htK
      rw [← Bool.not_eq_true, chPr_iff] at hnot
      have hHt : chH m V (chAt m V t) = V.hz := by
        rcases hle with hlt | ⟨hh, -⟩
        · by_contra hne
          exact hnot ⟨h.lt t htK, by omega⟩
        omega
      have hnear := h2 (by grind [FoundC, jCOf])
      unfold nearC jCOf at hnear; rw [ite_eq_left hσ, ite_eq_left hσ] at hnear
      obtain ⟨-, -, -, -, ELt, -⟩ := h.facts (h.lt t htK)
      have hx := chLe_xv ELt.good (by rw [hhz]; exact EL.good) hle (by omega)
      grind
  · rw [sgnOf_ne hσ] at h1 h2
    by_cases hqt : t ≤ q
    · -- behind the origin: the left end is not ahead (the predicate fails from `t` on)
      have hnot : chPr P C V m (chAt m V q) = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have := chPr_mono h t q hqt hq hc
        grind
      have ha' := not_lt.1 fun hh => (show ¬ EndLtZ P C V (chL m V (chAt m V q)) V.hz by grind) ((endLtZ_iff hσ hs.zo hnp EL.good).2 hh)
      linarith
    · push Not at hqt
      have hle := h.sorted q (t - 1) (by omega) (by omega)
      have hpt := hpre (t - 1) (by omega)
      rw [chPr_iff] at hpt
      have hHt : chH m V (chAt m V (t - 1)) = V.hz := by
        grind [ChLe]
      have hnear := h2 (by grind [FoundC, jCOf])
      unfold nearC jCOf at hnear; obtain ⟨-, -, hCt, -, ELt, ERt⟩ := h.facts (h.lt (t - 1) (by omega))
      rw [hHt] at ELt ERt hCt
      have hx := chLe_xv (by rw [hhz]; exact EL.good) (by rw [hHt]; exact ELt.good) hle (by omega)
      rw [hHt, hhz] at hx
      -- the right end of our chord is not after the right end of the found chord
      have hr : xv P C V (chR m V (chAt m V q)) V.hz ≤ xv P C V (chR m V (chAt m V (t - 1))) V.hz := by
        by_cases hq' : chAt m V q = chAt m V (t - 1)
        · grind
        · have := chord_disjoint h (h.lt q hq) (by omega) hq' (by omega)
            (by grind)
          rw [hhz, hHt] at this
          linarith [hCt.lt]
      grind

end

/-- **The candidates of the stopping point.** -/
theorem cand_of_stop (hN : C.model.IsNF P.sheared N) (hP : C.P.Simple)
    {q : ℕ × ℕ × ℕ × ℕ} (hst : StopOK P C V q X) {pk : ℕ → ℕ}
    (hloc : ∀ k, k < 4 → pk k < N.arcs.length ∧
      LocFacts P C.model N V.hz (posK q k) (pk k))
 (hv : v < N.arcs.length)
    (hX : X ∈ C.model.arcSet (sk C.model P.sheared N v) (ek C.model P.sheared N v)) :
    ∃ k, k < 4 ∧ (v = pk k ∨ v = succP N.arcs.length (pk k) ∨ v = predP N.arcs.length (pk k)) := by
  by_cases hne : (N.F C.model P.sheared).Nonempty
  · obtain ⟨p, t, hp, ht0, ht1, hin, rfl⟩ := hX
    rw [walk_n] at hp
    obtain ⟨k, hk, hkey⟩ := hst.2 p t hp ht0 ht1 rfl
    rw [hkey] at hin
    obtain ⟨hpk, l1, l2⟩ := hloc k hk
    exact ⟨k, hk, auto candidate hN (auto Or.inl)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 := arcs_le_one_of_empty hN (auto Or.inl) hne
    have := (auto hloc 0).1
    exact ⟨0, by omega, auto Or.inl⟩

/-- The facts of the stopping point of the main phase. -/
structure SelFacts (P : Polygon) (C : Chain) (V : QV) (m : ℕ → ℕ) (t : ℕ) (bD : Option ℕ)
    (z : Point) (X : Point) : Prop where
  stop : StopOK P C V (mainPos P C V m t bD) X
  y : X.2 = (P.sheared.vtx V.hz).2
  on : X ∈ C.set ∨ |X.1| = C.radius
  le : |X.1| ≤ C.radius
  ahead : NotPast C V z → 0 < sgnOf V.σb * (X.1 - ζOf C V z)
  dhit : ∀ cD, bD = some cD → sgnOf V.σb * X.1 ≤ sgnOf V.σb * xe P.sheared (eIdx P.n V.s cD) V.hz
  near : FoundC V m t → sgnOf V.σb * X.1 ≤ sgnOf V.σb * xv P C V (nearC V m t) V.hz

theorem xe_mem_edge (hT : TopOK P C V) (he : e < P.n) (hsp : Spans P.sheared e V.hz)
    (hn2 : 2 ≤ P.n) :
    ((xe P.sheared e V.hz, (P.sheared.vtx V.hz).2)) ∈ P.sheared.edge e := by
  have := auto (rayPt_mem_edge_iff P.sheared (edge_nonhoriz hT.hD he hn2)
    (z := ((xe P.sheared e V.hz, (P.sheared.vtx V.hz).2) : Point)) rfl (Or.inl rfl) 0).2
  grind

/-- **The stopping point of the main phase.** -/
theorem sel_facts (h : ChordRecOK P C V m N) (hs : SemOK P C V z) (hP : C.P.Simple)
 (hpart : PartC P C V m t) (hnd : ¬ (FoundC V m t ∧ DegC P C V m t))
    {bD : Option ℕ} {SD : Set Point}
    (hD : Sweep.FirstHitOpt SD z (sgnOf V.σb) (bestVal P.sheared V.s V.hz (sgnOf V.σb) z bD))
    (hbD : ∀ cb, bD = some cb → cb < V.m) :
    ∃ X, SelFacts P C V m t bD z X := by
  have hv := h.hT.hv
  have hT := h.hT
  have hR := C.radius_pos
  have_hQn
  have hn2 : 2 ≤ P.n := by
    have := C.add_one_le; have := C.one_le; rw [hv.CQ, hQn] at *; omega
  -- the hit on `D*`
  have hDf : ∀ cD, bD = some cD → Spans P.sheared (eIdx P.n V.s cD) V.hz ∧
      0 < sgnOf V.σb * (xe P.sheared (eIdx P.n V.s cD) V.hz - z.1) ∧
      ((xe P.sheared (eIdx P.n V.s cD) V.hz, (P.sheared.vtx V.hz).2) : Point) ∈ C.chainEdge cD ∧
      |xe P.sheared (eIdx P.n V.s cD) V.hz| < C.radius := by
    intro cD hcD
    subst hcD
    have hpos := (show FirstHit _ _ _ _ from hD).1
    have hsp := spans_of_vOf_pos hpos
    rw [vOf_of_spans hsp] at hpos
    rw [hQn] at hsp hpos
    have hmem : ((xe P.sheared (eIdx P.n V.s cD) V.hz, (P.sheared.vtx V.hz).2) : Point) ∈
        C.chainEdge cD := by
      rw [chainEdge_eq_edge hv]
      exact xe_mem_edge hT (auto Nat.mod_lt) hsp hn2
    have hc := hbD cD rfl
    rw [hv.m] at hc
    exact ⟨hsp, hpos, hmem, abs_fst_lt_radius_of_mem ⟨cD, hc, hmem⟩⟩
  have htK := hpart.1
  by_cases hA : FoundC V m t ∧ (bD = none ∨ CBof P C V bD (nearC V m t))
  · -- the near end of the chord next to the origin
    obtain ⟨hK, hH⟩ := hA.1
    obtain ⟨-, -, hC, -, EL, ER⟩ := h.facts (h.lt _ (show jCOf V t < V.K by
        grind [jCOf]))
    rw [hH] at hC EL ER
    have hnd' : ¬ DegC P C V m t := by grind
    unfold DegC at hnd'
    have hEN : EndFacts P C V (nearC V m t) V.hz ∧ xpClass (nearC V m t) = 1 := by
      unfold nearC
      by_cases hσ : V.σb = 1
      · rw [ite_eq_left hσ] at hnd' ⊢
        refine ⟨EL, ?_⟩
        unfold nearC at hnd'; rw [ite_eq_left hσ, not_not] at hnd'
        rcases hnd' with h2 | ⟨h1, -⟩
        · exfalso
          have := xv_c2 (P := P) (C := C) (V := V) (h := V.hz) h2
          have := xv_le P C V ER.good
          linarith [hC.lt]
        omega
      · rw [ite_eq_right hσ] at hnd' ⊢
        refine ⟨ER, ?_⟩
        unfold nearC at hnd'; rw [ite_eq_right hσ, not_not] at hnd'
        rcases hnd' with h0 | ⟨h1, -⟩
        · exfalso
          have := xv_c0 (P := P) (C := C) (V := V) (h := V.hz) h0
          have := xv_ge P C V EL.good
          linarith [hC.lt]
        omega
    obtain ⟨EN, hc1⟩ := hEN
    obtain ⟨c, hc, hsel2, hmem⟩ := auto near_stop
    have hX := EN.1
    refine ⟨C.model.pos P.sheared ⟨nearC V m t, V.hz + 1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · unfold mainPos; rw [show selOf C V bD (FoundC V m t) (nearC V m t) (CBof P C V bD (nearC V m t)) =
        chordSel C V (nearC V m t) by unfold selOf; grind, hsel2]; exact auto stop_chain
    · grind
    · grind [Chain.set]
    · exact (abs_fst_lt_radius_of_mem ⟨c, hc, hmem⟩).le
    · intro hnp
      rw [hX]; simp only
      by_cases hσ : V.σb = 1
      · rw [ite_eq_left hσ, not_not] at hnd'
        rw [sgnOf_one hσ, one_mul]
        linarith [(endGtZ_iff hσ hs.zo hnp EN.good).1 hnd']
      · rw [ite_eq_right hσ, not_not] at hnd'
        rw [sgnOf_ne hσ]
        linarith [(endLtZ_iff hσ hs.zo hnp EN.good).1 hnd']
    · intro cD hcD
      obtain ⟨-, -, -, hxD⟩ := hDf cD hcD
      have hcb : CBof P C V bD (nearC V m t) := by
        grind
      rw [hcD] at hcb
      have hcb' : if V.σb = 1 then EndLtD P C V (eIdx P.n V.s cD) (nearC V m t) V.hz
          else EndGtD P C V (eIdx P.n V.s cD) (nearC V m t) V.hz := hcb
      clear hcb
      have hcb := hcb'
      rw [hX]; simp only
      by_cases hσ : V.σb = 1
      · rw [ite_eq_left hσ] at hcb
        rw [sgnOf_one hσ, one_mul, one_mul]
        grind [EndLtD, xv]
      · rw [ite_eq_right hσ] at hcb
        rw [sgnOf_ne hσ]
        linarith [(endGtD_iff EN.good hxD).1 hcb]
    grind
  by_cases hB : ∃ cD, bD = some cD
  · -- the hit on `D*`
    obtain ⟨cD, rfl⟩ := hB
    obtain ⟨hsp, hpos, hmem, hxD⟩ := hDf cD rfl
    refine ⟨((xe P.sheared (eIdx P.n V.s cD) V.hz, (P.sheared.vtx V.hz).2) : Point),
      ⟨?_, rfl, Or.inl ⟨cD, by rw [← hv.m]; grind, hmem⟩, hxD.le, ?_, ?_, ?_⟩⟩
    · unfold mainPos; rw [show selOf C V (some cD) (FoundC V m t) (nearC V m t)
        (CBof P C V (some cD) (nearC V m t)) = (0, cD) by
                          unfold selOf; grind]; exact stop_chain hT hP (by rw [← hv.m]; grind) hmem rfl
    · intro hnp
      simp only
      have hx := abs_lt.1 hxD
      unfold ζOf
      by_cases hσ : V.σb = 1
      · rw [ite_eq_left hσ]; rw [sgnOf_one hσ, one_mul] at hpos ⊢
        grind
      · rw [ite_eq_right hσ]; rw [sgnOf_ne hσ] at hpos ⊢
        grind
    · intro cD' hcD'; cases hcD'; grind
    · intro hf
      simp only
      have hcb : ¬ CBof P C V (some cD) (nearC V m t) := by grind
      have hcb' : ¬ (if V.σb = 1 then EndLtD P C V (eIdx P.n V.s cD) (nearC V m t) V.hz
          else EndGtD P C V (eIdx P.n V.s cD) (nearC V m t) V.hz) := hcb
      clear hcb
      have hcb := hcb'
      unfold nearC at hcb ⊢
      by_cases hσ : V.σb = 1
      · rw [ite_eq_left hσ] at hcb ⊢; rw [ite_eq_left hσ] at hcb
        rw [sgnOf_one hσ, one_mul, one_mul]
        grind [EndLtD, xv]
      · rw [ite_eq_right hσ] at hcb ⊢; rw [ite_eq_right hσ] at hcb
        rw [sgnOf_ne hσ]
        grind [xv, EndGtD]
  · -- the side of the box
    push Not at hB
    have hbn : bD = none := by
      cases bD with
      | none => rfl
      | some cD => grind
    subst hbn
    refine ⟨((if (if V.σb = 1 then 3 else 1) = 3 then C.radius else -C.radius),
      (P.sheared.vtx V.hz).2), ⟨?_, rfl, Or.inr ?_, ?_, ?_, by grind,
      by grind⟩⟩
    · unfold mainPos; rw [show selOf C V none (FoundC V m t) (nearC V m t) (CBof P C V none (nearC V m t)) =
        (1, if V.σb = 1 then 3 else 1) by
                          unfold selOf; rw [ite_eq_right hA]; rfl]; exact auto stop_box hT _ rfl
    · grind
    · grind
    · intro hnp
      unfold ζOf
      by_cases hσ : V.σb = 1
      · simp only [ite_eq_left hσ, ite_true]; rw [sgnOf_one hσ, one_mul]
        have := max_lt (hnp.1 hσ) (show -C.radius < C.radius by linarith)
        linarith
      · simp only [ite_eq_right hσ, show ¬ 1 = 3 by omega, ite_false]; rw [sgnOf_ne hσ]
        have := lt_min (hnp.2 hσ) (show -C.radius < C.radius by linarith)
        linarith
