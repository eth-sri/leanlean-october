module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathGroup

/-!
# Down phase, math (H-R1): the exit chord after an arc end, and `DrvR.partner`

For a region `R` of `S = N.F` (`N` a normal form of the interior model, `RC` the exit-chord list of
its region record):

* `exit_record`: the end of an arc of `R` is an end of an exit chord record of the region;
* `partner_key`: `DrvR.partner` at the end of an arc returns a chord position whose key is the host
  key after the end (an exit key).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost

variable {c : Set Point} {x : WPos} {a : ℝ}

variable {Q : Polygon} {N : NF} {R : Set Point} {r : ℕ}

/-- Three attachment keys of one chord, two of them distinct, the third distinct from the first:
the third is the second. -/
theorem attach_third {M : Model} (hM : WalkAx M) (hc : c ∈ M.Adm) {x y z : ℝ}
    (hx : x ∈ DownDrv.attachKeys M c) (hy : y ∈ DownDrv.attachKeys M c)
    (hz : z ∈ DownDrv.attachKeys M c) (hxy : x ≠ y) (hzx : z ≠ x) : z = y := by
  obtain ⟨k₁⟩ := DownDrv.attachKeys_sub hM hc
  grind

variable (hQ : Q.Simple) (hdh : Q.DistinctHeights) (hN : Q.interiorModel.IsNF Q N)
  (hne : (N.F Q.interiorModel Q).Nonempty)
  (hR : R ∈ Q.interiorModel.regions (N.F Q.interiorModel Q))
  (hRC : ∀ i, i ∈ (N.region r).chords ↔
    i < N.nChords ∧ TouchesIn Q.interiorModel.D ((N.chord i).toSet Q.interiorModel Q) R)

/-- A chord of `N.F` is a chord record. -/
theorem chord_of_mem (hc : c ∈ N.F Q.interiorModel Q) :
    ∃ i, i < N.nChords ∧ c = (N.chord i).toSet Q.interiorModel Q := by
  obtain ⟨rc, hrc, rfl⟩ := hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrc
  exact ⟨i, hi, by grind [NF.chord]⟩

section
variable (hx : ChordPos N x)
include hx

include hQ hdh hN hne hR hRC in
/-- **The end of an arc is an end of an exit chord record of the region.** -/
theorem exit_record
    (harc : Q.interiorModel.IsArc (N.F Q.interiorModel Q) R a (Q.interiorModel.key Q x)) :
    ∃ i ∈ (N.region r).chords, x = (N.chord i).lpos ∨ x = (N.chord i).rpos := by
  obtain ⟨c, ⟨hc, ht⟩, p, t, hA, he⟩ := auto (walkAx_interiorModel hQ).exists_exit_at_end hN.1.2.1 hN.1.1
  obtain ⟨i, hi, rfl⟩ := chord_of_mem hc
  refine ⟨i, by grind, ?_⟩
  obtain ⟨-, hAl, ekl, -⟩ := chordPos_attach hN hi (Or.inl rfl)
  obtain ⟨-, hAr, ekr, -⟩ := chordPos_attach hN hi (Or.inr rfl)
  by_cases hxl : Q.interiorModel.key Q x = Q.interiorModel.key Q (N.chord i).lpos
  · exact Or.inl (chordPos_eq hN hdh hx ⟨i, hi, Or.inl rfl⟩ hxl)
  · exact Or.inr (chordPos_eq hN hdh hx ⟨i, hi, Or.inr rfl⟩ (attach_third (walkAx_interiorModel hQ) (hN.1.2.1 hc) ⟨_, _, hAl, ekl⟩ ⟨_, _, hAr, ekr⟩ ⟨p, t, hA, he⟩ (chordPos_ne hN (walkAx_interiorModel hQ) hi) hxl))

include hQ hdh hN hne hR hRC in
/-- **`DrvR.partner` at the end of an arc**: a chord position whose key is the host key after the
end, which is an exit key. -/
theorem partner_key {m : ℕ}
    (hm : m < nk Q.interiorModel (N.F Q.interiorModel Q) R)
    (hkm : hk Q.interiorModel (N.F Q.interiorModel Q) R m = Q.interiorModel.key Q x)
    (harc : Q.interiorModel.IsArc (N.F Q.interiorModel Q) R a (Q.interiorModel.key Q x)) :
    ChordPos N (N.partner r x) ∧
      Q.interiorModel.key Q (N.partner r x) =
        hk Q.interiorModel (N.F Q.interiorModel Q) R
          ((m + 1) % nk Q.interiorModel (N.F Q.interiorModel Q) R) ∧
      hk Q.interiorModel (N.F Q.interiorModel Q) R
          ((m + 1) % nk Q.interiorModel (N.F Q.interiorModel Q) R) ∈
        exitKeys Q.interiorModel (N.F Q.interiorModel Q) R := by
  have hM := walkAx_interiorModel hQ
  have h3 := three_le_nk hQ hN.1 hne hR
  obtain ⟨i₀, hi₀, hcases⟩ := partner_spec (auto exit_record)
  obtain ⟨hi₀n, ht₀⟩ := (hRC i₀).1 hi₀
  set c₀ := (N.chord i₀).toSet Q.interiorModel Q with hc₀
  obtain ⟨hc₀S, hAl, ekl, -⟩ := chordPos_attach hN hi₀n (Or.inl rfl)
  obtain ⟨-, hAr, ekr, -⟩ := chordPos_attach hN hi₀n (Or.inr rfl)
  -- the chord is attached at `x` and at the partner
  obtain ⟨hAx, hAp, ekx, ekp, hxp⟩ : ∃ (_ : Q.interiorModel.W.SideAttach c₀ x.edge
        (Q.interiorModel.param Q x))
      (_ : Q.interiorModel.W.SideAttach c₀ (N.partner r x).edge
        (Q.interiorModel.param Q (N.partner r x))),
      Q.interiorModel.key Q x = x.edge + Q.interiorModel.param Q x ∧
      Q.interiorModel.key Q (N.partner r x) =
        (N.partner r x).edge + Q.interiorModel.param Q (N.partner r x) ∧
      Q.interiorModel.key Q x ≠ Q.interiorModel.key Q (N.partner r x) := by
    rcases hcases with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [hp]; exact ⟨hAl, hAr, ekl, ekr, chordPos_ne hN hM hi₀n⟩
    · rw [hp]; exact ⟨hAr, hAl, ekr, ekl, (chordPos_ne hN hM hi₀n).symm⟩
  obtain ⟨-, hnext⟩ := end_chord hQ hN.1 hne hR hm ⟨c₀, hc₀S, ht₀, _, _, hAx, by grind⟩ (DownMath.arcGap_prev_of_end hQ hN.1 hne hR hm (by rw [hkm]; omega))
  obtain ⟨p', t', hA', he'⟩ := auto hnext c₀ hc₀S ht₀ _ _ hAx
  have hz : hk Q.interiorModel (N.F Q.interiorModel Q) R
      ((m + 1) % nk Q.interiorModel (N.F Q.interiorModel Q) R) =
      Q.interiorModel.key Q (N.partner r x) := by
    apply attach_third hM (hN.1.2.1 hc₀S) ⟨_, _, hAx, ekx⟩ ⟨_, _, hAp, ekp⟩ ⟨p', t', hA', he'⟩
      hxp
    rw [← hkm]
    exact (hk_succ_ne hM hN.1.2.1 hN.1.1 (by omega) hm).symm
  grind [exitKeys, ChordPos]
