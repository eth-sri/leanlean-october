module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathHR1a
public import Chazelle.Core.ShearInv

/-!
# Down phase, math: **H-R1 / H-R2** (`DrvR.HostR1Spec`)

`DownMath.hostR1Spec : DrvR.HostR1Spec`: for region `r` of `N = buildNF I Q L E`, the driver's
host description `H = DrvR.regHost li n N r` is well formed and regular, its polygon is simple with
interior the region and boundary on `∂Q ∪ ⋃ S`, it contains every vertex of `hostPoly Q S (reg r)`,
and every chain `⟨H.poly Q, 0, #points - 1⟩` satisfies the extraction facts `ExtractOK`.

Proof: the walk-order points of `H` represent the host keys of the region cyclically
(`DownMath.walk_rep`); so `H.poly Q` is the host polygon rotated (`LeftInside Q`) or reversed and
rotated (otherwise) (`poly_of_rep`), regular (`edgeOK_of_rep`, `regular_reverse`), with the
geometric facts of the host polygon (`polyFacts_rotate`, `polyFacts_rev`), and the extraction facts
of the host chain (`extractOK_rot`, `extractOK_rev` through the mirror).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set DownHost
open BuildNF (buildNF)
open DrvR (walkItems regHost)

/-- **H-R1 / H-R2.** -/
theorem hostR1Spec : DrvR.HostR1Spec := by
  intro P L E reg r hG hLne hL hperm hsort _hdeg hregs hr Q N S
  classical
  have hQ : Q.Simple := (shearInvariance P.epsOf P).1 hG.1
  have hdh : Q.DistinctHeights := (goodShear_epsOf hG.2).2.1
  set li := decide Q.LeftInside with hlidef
  have hli : li = true ↔ Q.LeftInside := decide_eq_true_iff
  obtain ⟨i0, g, hrep, hlen, hgK, hgc, hgi, hwf⟩ := walk_rep ⟨hQ, hdh, hL, hperm, hsort, by grind, hregs, hr⟩ hli
  set WP := (walkItems li Q.n N r).flatMap (wpts li Q.n) with hWP
  -- the context
  have hFam : Q.interiorModel.ChordFamily Q S := (auto isNF_build).1
  have hne : S.Nonempty :=
    ⟨_, (chordPos_attach (auto isNF_build) (show 0 < N.nChords by rw [auto nChords_build]; grind) (Or.inl rfl)).1⟩
  have hR : reg r ∈ Q.interiorModel.regions S := hregs.1.1 r hr
  set K := nk Q.interiorModel S (reg r) with hKdef
  have hedge := edgeOK_of_rep hQ hFam hne hR hdh hlen fun j hj => auto hrep j
  have hpts := regHost_pts li Q.n N r
  by_cases hLI : Q.LeftInside
  · -- counterclockwise
    have hH : regHost li Q.n N r = walkItems li Q.n N r := by grind [regHost]
    rw [ite_eq_left (hli.2 hLI)] at hpts
    have hpoly : (regHost li Q.n N r).poly Q = (Q.hostPoly S (reg r)).rotate i0 := by
      rw [← poly_of_rep hQ hFam hne hR hli hdh hlen fun j hj => auto hrep j]; unfold Host.poly; grind
    obtain ⟨hs, hint, hbd, hvx⟩ := polyFacts_rotate hQ hFam hne hR i0
    refine ⟨by grind, ?_, by grind, by grind,
      by grind, by rw [hpoly]; omega, ?_⟩
    · apply hostRegular_of_list
      grind
    · intro C hP hs0 hm
      exact extractOK_rot ⟨hQ, hFam, hne, hR⟩ hgK hgc hgi (hP.trans hpoly) hs0 hm
  · -- clockwise
    have hl : li = false := by
      grind
    have hH : regHost li Q.n N r = (walkItems li Q.n N r).reverse := by
      grind [regHost]
    rw [hl] at hpts
    simp only [Bool.false_eq_true, ite_false] at hpts
    rw [← hl] at hpts
    set P' := (regHost li Q.n N r).poly Q with hP'
    have hverts : P'.vertices = (WP.map (SymPt.eval Q)).reverse := by
      show ((regHost li Q.n N r).pts Q.n).map (SymPt.eval Q) = _
      rw [hpts, ← hWP, List.map_reverse]
    have hP'n : P'.n = K := by
      show P'.vertices.length = K
      rw [hverts, List.length_reverse, List.length_map, hlen]
    have hrn : ((Q.hostPoly S (reg r)).rotate i0).n = K := by
      rw [Existence.n_rotate, hostPoly_n]
    have hP'v : ∀ k, k < K → P'.vtx k = ((Q.hostPoly S (reg r)).rotate i0).vtx
        (((Q.hostPoly S (reg r)).rotate i0).n - 1 - k) := by
      intro k hk
      rw [hrn, ← poly_of_rep hQ hFam hne hR hli hdh hlen fun j hj => auto hrep j]
      show P'.vertices.getD k (0, 0) = (WP.map (SymPt.eval Q)).getD (K - 1 - k) (0, 0)
      rw [hverts, List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_reverse,
        auto List.getD_eq_getElem]
      simp [hlen]
    have hfacts : PolyFacts Q S (reg r) P' := auto polyFacts_rev hQ hFam hne hR i0
    obtain ⟨hs, hint, hbd, hvx⟩ := hfacts
    refine ⟨?_, ?_, hs, hint, hbd, hvx, ?_⟩
    · rw [hH]; intro it hit; exact hwf it (List.mem_reverse.1 hit)
    · apply hostRegular_of_list
      rw [hpts, ← hWP]
      exact regular_reverse hedge
    · intro C hP hs0 hm
      refine extractOK_rev ⟨hQ, hFam, hne, hR⟩ hgK hgc hgi (by grind) (fun k hk => ?_) (hP ▸ hs) hs0 hm
      rw [hP, hP'v k hk, Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hostPoly_n,
        Existence.n_rotate, hostPoly_n]
