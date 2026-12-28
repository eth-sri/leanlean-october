module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0MathC

/-!
# The side-0 answer cases (sweep): `SweepIo.side0Math`

**`SweepIo.side0Math : SweepIo.Side0MathSpec`**.  For a side-0 query `z` (on `C₁`, not the
shared vertex, not above the top of `C₂`, free direction `σ`) with arrival position `(pz, tz)`:

* the position is beyond the start (`Lst_lt_of_dom`: `z` is in the domain of `C₂`);
* if the hit point of `C` is on `C₁` or off `C₂`, it is the first hit of `C₁` (C1);
* otherwise it is the first hit of `C₂`, and either the ray runs along a chord of `F₂⁺`
  (`along_end`): the chord is shot from the hit point, which is the top of `C₂` (a stop chord,
  (C3), `case_C3`) or an end of a chord of `S₂` (the endpoint table, (C4), `case_C4`); or the ray
  starts in a region `U` of `F₂⁺` (`leave_region`), the region `V` of `S₂` it starts in is a label
  of `U` (`query_right`), and the labels of `U` are in the log (`labels_of_log`) (C2).
-/

namespace Chazelle.Core

namespace S0Math

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open Sweep

@[expose] public section

variable {c e : Set Point} {Q : Polygon} {N₂ : NF} {z o : Point} {σ d tz : ℝ} {pz : ℕ}

variable (J : Merge.Junction)

/-- An end of a chord of `C₂` is off the domain of `C₂`, not above its top. -/
theorem end_off_right (hc : c ∈ J.right.augChords) :
    Merge.lend c ∉ J.right.dom ∧ Merge.rend c ∉ J.right.dom ∧
      (Merge.lend c).2 ≤ J.right.top.2 ∧ (Merge.rend c).2 ≤ J.right.top.2 := by
  obtain ⟨y, l, r, hH, hy, -, hl, hr⟩ := Merge.augChords_spec hc
  rw [hl, hr]
  exact ⟨hH.left_not, hH.right_not, hy, hy⟩

/-- **(C4): the endpoint table.** -/
theorem case_C4 (hP : J.P.Simple) {T : ℕ → Option (ℕ × ℝ)}
    (hT : TabOK J Q N₂ T) (hσ : σ = 1 ∨ σ = -1) (hzR : z ∈ J.right.dom)
 (hc : c ∈ N₂.F J.right.model Q)
    (ho : (d = 1 ∧ o = Merge.lend c) ∨ (d = -1 ∧ o = Merge.rend c)) (hfo : J.whole.FreeAt o d)
    (hoR : o ∈ J.right.set) (hov : o ≠ J.shared) (hot : o ≠ J.right.top) (hdσ : d = -σ)
    (hoz : rayPt o d (J.whole.hitParam o d) = z)
    (hA : Arrival J.whole.model.W z (-σ) pz tz)
    (hev : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ J.whole.shoot o d) :
    ∃ j, j < 2 * N₂.nChords ∧ T j = some (pz, tz) ∧ endDir j = -σ ∧
      J.endOrigin Q N₂ j ∈ J.right.set ∧ J.endOrigin Q N₂ j ≠ J.shared ∧
      J.endOrigin Q N₂ j ≠ J.right.top ∧ J.endOrigin Q N₂ j = o := by
  have hd : d = 1 ∨ d = -1 := by grind
  have ho2 := J.right.snd_le_top_of_mem_set hoR
  have key : ∀ j, j < 2 * N₂.nChords → J.endOrigin Q N₂ j = o → endDir j = d →
      ∃ j, j < 2 * N₂.nChords ∧ T j = some (pz, tz) ∧ endDir j = -σ ∧
        J.endOrigin Q N₂ j ∈ J.right.set ∧ J.endOrigin Q N₂ j ≠ J.shared ∧
        J.endOrigin Q N₂ j ≠ J.right.top ∧ J.endOrigin Q N₂ j = o := by
    intro j hj hoj hdj
    obtain ⟨-, hm⟩ := hT j hj (by grind) (by grind)
      (by grind)
    rw [hoj, hdj] at hm
    rcases hTj : T j with _ | ⟨p, t⟩
    · exfalso
      obtain ⟨-, hD₂, -⟩ := Merge.hit_of_freeAt J.right ho2 hd (by
          filter_upwards [hfo] with s hs
          exact dom_right J hs (by grind))
      grind
    · rw [hTj] at hm
      obtain ⟨hatt, hpt, -⟩ := hm
      rw [hoz] at hpt
      have harr := arrival_of_attach hσ hatt hpt hev
      obtain ⟨rfl, rfl⟩ := arrival_unique hP (ho2.trans J.right_top_le) hd ((genuine_iff J.whole (ho2.trans J.right_top_le) hd).2 (by grind)) (show Arrival J.whole.model.W (rayPt o d (J.whole.hitParam o d)) d p t by
          grind) (show Arrival J.whole.model.W (rayPt o d (J.whole.hitParam o d)) d pz tz by
          grind)
      grind
  obtain ⟨r, hr, rfl⟩ := hc
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.1 hr
  have hck : N₂.chord k = r := by grind [NF.chord]
  have hkn : k < N₂.nChords := hk
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key (2 * k) (by omega) ?_ ?_
    all_goals grind [endDir, Merge.Junction.endOrigin]
  · refine key (2 * k + 1) (by omega) ?_ ?_
    all_goals grind [endDir, Merge.Junction.endOrigin]

/-- **(C3): the top chords.** -/
theorem case_C3 (hP : J.P.Simple)
    (hN : J.right.model.IsNF Q N₂) {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hS : StopsOK J (N₂.F J.right.model Q) (stopsOf J Q N₂ rs))
    (hσ : σ = 1 ∨ σ = -1) (hzR : z ∈ J.right.dom)
    (he : e ∈ J.F₂plus (N₂.F J.right.model Q)) (hfo : J.whole.FreeAt J.right.top (-σ))
    (heo : e = J.whole.shoot J.right.top (-σ)) (hze : z ∈ e)
    (hends : ∀ p ∈ e, p ∉ J.whole.dom → p = z ∨ p = J.right.top) (hey : ∀ p ∈ e, p.2 = z.2)
    (htopL : J.right.top ∉ J.left.set) (hT0 : 0 < J.whole.hitParam z σ)
    (hw : rayPt z σ (J.whole.hitParam z σ) = J.right.top)
    (hA : Arrival J.whole.model.W z (-σ) pz tz) (hLst : (Lst J) ≤ J.oW (pz + tz))
    (hev : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e) :
    ∃ r ∈ rs, r.1 = pz ∧ J.whole.model.param Q ⟨r.1, r.2.1⟩ = tz ∧
      dirOf r.2.2.2.2 = -σ ∧
      SweepIo.stopOrig J Q N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 = J.right.top := by
  have_hnσ
  obtain ⟨r, hr, hre⟩ := List.mem_map.1 (hS.2.1 e he (auto Or.inr) pz tz (by
      obtain ⟨hp, ht0, ht1, hpt⟩ := hA
      refine sideAttach_of_along J.whole hP (F₂plus_subset J hN.1.2.1 he) hp ht0 ht1 hσ ?_ ?_
      all_goals grind) hLst)
  simp only [Prod.mk.injEq] at hre
  obtain ⟨h1, h2, h3⟩ := hre
  refine ⟨r, hr, h1, h2, ?_⟩
  set o' := SweepIo.stopOrig J Q N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 with ho'
  set d' := dirOf r.2.2.2.2 with hd'
  have hsh : J.whole.shoot o' d' = e := (stopSet_eq J Q N₂ _ _ _).symm.trans h3
  have ho'e : o' ∈ e := by rw [← hsh]; exact origin_mem J
  have htope : J.right.top ∈ e := by rw [heo]; exact origin_mem J
  have ho'top : o' = J.right.top := by
    rw [ho']
    unfold SweepIo.stopOrig
    by_cases hk0 : r.2.2.1 = 0
    · exfalso
      rcases hends _ (by grind [SweepIo.stopOrig]) (fun h =>
          J.whole.not_mem_set_of_mem_dom h (J.left_set_subset J.shared_mem_left)) with h | h
      · exact J.right.not_mem_set_of_mem_dom (h ▸ hzR) J.shared_mem_right
      · exact htopL (h ▸ J.shared_mem_left)
    by_cases hk1 : r.2.2.1 = 1
    swap
    · grind
    rw [ite_eq_right hk0, ite_eq_left hk1]
    · have hme : J.endOrigin Q N₂ (2 * r.2.2.2.1 + if dirOf r.2.2.2.2 = 1 then 0 else 1) ∈ e := by
        grind [SweepIo.stopOrig]
      set j := 2 * r.2.2.2.1 + if dirOf r.2.2.2.2 = 1 then 0 else 1 with hj
      by_cases hk : r.2.2.2.1 < N₂.nChords
      · -- a chord of `S₂`: its end is off the domain of `C₂`
        obtain ⟨hl⟩ := end_off_right J (hN.1.2.1 (by
            refine ⟨N₂.chord (j / 2), ?_, rfl⟩
            unfold NF.chord
            rw [show j / 2 = r.2.2.2.1 by grind, auto List.getD_eq_getElem]
            grind))
        have hoff : J.endOrigin Q N₂ j ∉ J.right.dom ∧
            (J.endOrigin Q N₂ j).2 ≤ J.right.top.2 := by
          unfold Merge.Junction.endOrigin; grind
        have hD : J.endOrigin Q N₂ j ∉ J.whole.dom := fun h =>
          hoff.1 (J.mem_right_dom_of_whole hoff.2 h)
        grind
      · -- out of range: the slit top's vertical line
        push Not at hk
        have h1' := auto endOrigin_big J Q N₂ (j := j)
        grind
  -- the direction
  have hd'c : d' = 1 ∨ d' = -1 := dirOf_cases _
  rw [ho'top] at hsh
  obtain ⟨lam, hlam0, hlam1, hzl⟩ := Geometry.mem_segment_iff_lerp.1 (show z ∈ J.whole.shoot J.right.top d' by grind)
  have hz1 := congrArg Prod.fst hzl
  rw [Geometry.lerp_fst, rayPt_fst] at hz1
  have hw1 := congrArg Prod.fst hw
  rw [rayPt_fst] at hw1
  have hτ' := Merge.hitParam_nonneg J.whole J.right.top d'
  refine ⟨?_, ho'top⟩
  rcases hd'c with h | h <;> rcases hσ with rfl | rfl <;> rw [h] at hz1 hτ' ⊢ <;>
    first | rfl | (exfalso; nlinarith [mul_nonneg hlam0 hτ']) | norm_num

end

end S0Math

namespace SweepIo

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Sweep S0Math

@[expose] public section

/-- **The cases of the first hit of a side-0 query.** -/
theorem side0Math : Side0MathSpec := by
  intro P J N₂ rs ls T _hG hP hN hlog hstops htab z σ hσ hzL hzv hz2 hfree pz tz hA
  have hS₂ : N₂.F J.right.model P.sheared ⊆ J.right.augChords := hN.1.2.1
  have hzR := auto left_pt_right_dom J
  obtain ⟨hpz, htz0, htz1, hpt, hsec⟩ := hA
  have hLst :=
    auto Lst_lt_of_dom
  refine ⟨hLst.le, fun i hi => ?_⟩
  by_cases hc : rayPt z σ (J.whole.hitParam z σ) ∈ J.right.set ∧
      rayPt z σ (J.whole.hitParam z σ) ∉ J.left.set
  swap
  · exact Or.inl (auto left_hit_of J (J.left.snd_le_top_of_mem_set hzL))
  have hR2 := right_hit_of J hz2 hσ hfree hc.1
  by_cases hB : ∃ e ∈ J.F₂plus (N₂.F J.right.model P.sheared),
      ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ e
  · -- the ray runs along a chord of `F₂⁺`
    obtain ⟨e, he, hev⟩ := hB
    obtain ⟨o, d, hd, hfo, heo, hkind⟩ := F₂plus_origin J he
    have hoR' : o ∉ J.right.dom := by
      rcases hkind with rfl | rfl | ⟨c, hc', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact fun h => J.right.not_mem_set_of_mem_dom h J.shared_mem_right
      · exact fun h => J.right.not_mem_set_of_mem_dom h J.right.top_mem_set
      · grind [end_off_right]
      · exact (end_off_right J (hS₂ hc')).2.1
    obtain ⟨hwo, hdσ, hoz, hT0, hends, hey⟩ :=
      auto along_end J (F₂plus_subset J hS₂ he) hσ hd (fun h =>
        J.whole.not_mem_set_of_mem_dom h (J.left_set_subset hzL)) fun h => hoR' (J.mem_right_dom_of_whole (F₂plus_snd_le J hS₂ he (by rw [heo]; exact origin_mem J)) h)
    have hze : z ∈ e := by rw [heo, ← hoz]; exact Geometry.right_mem_segment _ _
    rw [hwo] at hc
    by_cases hot : o = J.right.top
    · -- (C3): a top chord
      subst hot
      right; right; left
      obtain ⟨r⟩ := auto case_C3 J hP hN hstops hσ hzR he _ _ hze
        _ hey hc.2 hT0 hwo ⟨hpz, htz0, htz1, hpt, hsec⟩ hLst.le
      grind
    · rcases hkind with rfl | rfl | ⟨c, hc', hco⟩
      · exact absurd J.shared_mem_left hc.2
      · grind
      · -- (C4): an endpoint query
        right; right; right
        obtain ⟨j⟩ := case_C4 J hP htab hσ hzR hc' hco hfo hc.1
          (fun h => hc.2 (h ▸ J.shared_mem_left)) hot hdσ hoz ⟨hpz, htz0, htz1, hpt, hsec⟩ (by rwa [← heo])
        grind
  · -- the ray starts in a region of `F₂⁺`
    rw [neg_neg] at hsec
    obtain ⟨U, hU, hray, hface⟩ := auto leave_region J.whole hP (chordFamily_hPoly J.whole (F₂plus_finite J hN.1.1) (F₂plus_subset J hS₂)) hσ hpz htz0 htz1 hpt hsec
      (left_pt_abs J hzL)
    obtain ⟨V, hV, hVray, hlab⟩ := query_right J hP hS₂ hN.1.1 hU hz2 hσ hray hc.1 hc.2
    obtain ⟨hil, hlo, hhi⟩ := hi
    have hlen : (logOf J P.sheared N₂ ls).length = ls.length := List.length_map _
    have hres := auto labels_of_log J hP hS₂ hN.1.1 hlog _ hpz htz0
      htz1 hLst hlo (fun h => auto hhi) hU _ V
    grind [logLab]
