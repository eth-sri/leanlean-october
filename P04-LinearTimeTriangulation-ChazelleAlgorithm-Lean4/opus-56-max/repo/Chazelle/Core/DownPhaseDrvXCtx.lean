module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvXDef

/-!
# Down phase, extraction (D6): the setting

`XHyp`: the hypotheses of the extraction (region `r` of `N = buildNF I Q L E`, the region chain
`C = ⟨H.poly Q, 0, m⟩` of `H = regHost li n N r`, a normal form `NR` of `chainModel C`).

`XCtx … i0 g`: the derived facts (from the proof of H-R1, `DownMath.walk_rep`): the host point
`k` of `H` represents the host key `σ k = (i0 + ρ k) mod K` of the region (`ρ k = k` if `li`,
`K - 1 - k` otherwise, `K = nk`), so `C.P.vtx k = (hostPoly Q S R).vtx (σ k)`; the host key `g`
before `i0` is a chord gap.  `XHyp.ctx`: the context exists.
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set DownHost DownMath
open BuildNF (buildNF)
open DrvR (regHost walkItems)

/-- **The hypotheses of the extraction.** -/
structure XHyp (P : Polygon) (li : Bool) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ)
    (reg : ℕ → Set Point) (r : ℕ) (C : Chain) (NR : NF) : Prop where
  hG : P.GoodEnv
  hli : li = true ↔ P.sheared.LeftInside
  hLne : L ≠ []
  hL : P.sheared.interiorModel.ChordTriplesOK P.sheared L
  hperm : E.Perm (List.range (2 * L.length))
  hsort : E.Pairwise (P.sheared.interiorModel.codeLe P.sheared L)
  hregs : P.sheared.interiorModel.NFRegs P.sheared
    (buildNF P.sheared.interiorModel P.sheared L E) reg
  hr : r < (buildNF P.sheared.interiorModel P.sheared L E).nRegions
  hCP : C.P = (regHost li P.sheared.n (buildNF P.sheared.interiorModel P.sheared L E) r).poly P.sheared
  hCs : C.s = 0
  hCm : C.m + 1 = C.P.n
  hNR : C.model.IsNF P.sheared NR

/-- The walk-order index of host point `k`. -/
def rho (li : Bool) (K k : ℕ) : ℕ := if li then k else K - 1 - k

theorem rho_lt (li : Bool) {K k : ℕ} (hk : k < K) : rho li K k < K := by
  grind [rho]

/-- **The context of the extraction.** -/
structure XCtx (P : Polygon) (li : Bool) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ)
    (reg : ℕ → Set Point) (r : ℕ) (C : Chain) (NR : NF) (i0 g : ℕ) : Prop where
  X : XHyp P li L E reg r C NR
  hg : g < nk P.sheared.interiorModel
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r)
  hgc : ChordGap P.sheared.interiorModel
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) g
  hgi : (g + 1) % nk P.sheared.interiorModel
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) =
      i0 % nk P.sheared.interiorModel
        ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r)
  hn : C.P.n = nk P.sheared.interiorModel
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r)
  hrep : ∀ k, k < nk P.sheared.interiorModel
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) →
    RepPt li P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel
      P.sheared) (reg r)
      ((i0 + rho li (nk P.sheared.interiorModel
        ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r))
          k) % nk P.sheared.interiorModel
        ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r))
      (hpt P.sheared.n (regHost li P.sheared.n (buildNF P.sheared.interiorModel P.sheared L E) r) k)
  hvtx : ∀ k, k < nk P.sheared.interiorModel
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) →
    C.P.vtx k = (P.sheared.hostPoly
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r)).vtx
      ((i0 + rho li (nk P.sheared.interiorModel
        ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r))
          k) % nk P.sheared.interiorModel
        ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r))
  hfacts : PolyFacts P.sheared
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) C.P
  hext : DownDrv.ExtractOK P.sheared
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) C
  hbd : C.P.boundary = (P.sheared.hostPoly
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r)).boundary

namespace XHyp

variable {P : Polygon} {li : Bool} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
  {r : ℕ} {C : Chain} {NR : NF}

section
variable (X : XHyp P li L E reg r C NR)
include X

theorem hQ : P.sheared.Simple :=
  (shearInvariance P.epsOf P).1 X.hG.1

theorem hdh : P.sheared.DistinctHeights :=
  (goodShear_epsOf X.hG.2).2.1

theorem hK : 0 < L.length :=
  List.length_pos_iff_exists_mem.2 (List.exists_mem_of_ne_nil _ X.hLne)

theorem regCtx : RegCtx P.sheared L E reg r :=
  ⟨X.hQ, X.hdh, X.hL, X.hperm, X.hsort, X.hK, X.hregs, X.hr⟩

theorem hN :
    P.sheared.interiorModel.IsNF P.sheared (buildNF P.sheared.interiorModel P.sheared L E) :=
  isNF_build X.hQ X.hL X.hperm X.hsort

theorem hFam :
    P.sheared.interiorModel.ChordFamily P.sheared
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) :=
  X.hN.1

theorem hne :
    ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared).Nonempty := by
  exact ⟨_, (chordPos_attach X.hN (show 0 < (buildNF P.sheared.interiorModel P.sheared L E).nChords
    by rw [(nChords_build X.hQ X.hL X.hperm X.hsort)]; exact X.hK) (Or.inl rfl)).1⟩

theorem hR :
    reg r ∈ P.sheared.interiorModel.regions
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) :=
  X.hregs.1.1 r X.hr

theorem ectx :
    Extract.Ctx P.sheared
      ((buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) (reg r) :=
  ⟨X.hQ, X.hFam, X.hne, X.hR⟩

/-- **The context exists.** -/
theorem ctx : ∃ i0 g, XCtx P li L E reg r C NR i0 g := by
  classical
  set Q := P.sheared with hQdef
  set N := buildNF Q.interiorModel Q L E with hNdef
  set S := N.F Q.interiorModel Q with hSdef
  have hQ := X.hQ
  have hli := X.hli
  obtain ⟨i0, g, hrep, hlen, hgK, hgc, hgi, -⟩ := walk_rep X.regCtx hli
  set WP := (walkItems li Q.n N r).flatMap (wpts li Q.n) with hWP
  have hFam := X.hFam
  have hne := X.hne
  have hR := X.hR
  set K := nk Q.interiorModel S (reg r) with hKdef
  have h3 : 3 ≤ K := auto three_le_nk
  have hrep' : ∀ j, j < K → RepPt li Q S (reg r) ((i0 + j) % K) (WP.getD j (.vtx 0)) :=
    fun j hj => auto hrep j
  have hrot : (⟨WP.map (SymPt.eval Q)⟩) = (Q.hostPoly S (reg r)).rotate i0 :=
    poly_of_rep hQ hFam hne hR hli X.hdh hlen hrep'
  have hpts := regHost_pts li Q.n N r
  -- the host points in walk order
  have hHp : ∀ k, k < K → hpt Q.n (regHost li Q.n N r) k = WP.getD (rho li K k) (.vtx 0) := by
    grind [hpt, rho]
  have hHlen : ((regHost li Q.n N r).pts Q.n).length = K := by
    grind
  have hn : C.P.n = K := by
    grind [hCP, Polygon.n, Host.poly]
  have hrepH : ∀ k, k < K → RepPt li Q S (reg r) ((i0 + rho li K k) % K)
      (hpt Q.n (regHost li Q.n N r) k) := by
    grind [rho_lt]
  have hvtx : ∀ k, k < K → C.P.vtx k = (Q.hostPoly S (reg r)).vtx ((i0 + rho li K k) % K) := by
    intro k hk
    have hι : (i0 + rho li K k) % K < K := auto Nat.mod_lt
    rw [hostPoly_vtx hι, ← rep_eval hQ hFam hli X.hdh hι (hrepH k hk), X.hCP]
    show (((regHost li Q.n N r).pts Q.n).map (SymPt.eval Q)).getD k (0, 0) = _
    rw [auto List.getD_eq_getElem, List.getElem_map]
    unfold hpt
    rwd [List.getD_eq_getElem]
  -- polygon facts and extraction facts
  have hrn : ((Q.hostPoly S (reg r)).rotate i0).n = K := by
    grind [Polygon.n]
  by_cases hLI : Q.LeftInside
  · have hpoly : C.P = (Q.hostPoly S (reg r)).rotate i0 := by
      apply poly_eq_of_vtx (by omega)
      intro k hk
      rw [hn] at hk
      rw [hvtx k hk, Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hostPoly_n]
      unfold rho; grind
    refine ⟨i0, g, ⟨X, hgK, hgc, hgi, hn, hrepH, hvtx, ?_, ?_, ?_⟩⟩
    · rw [hpoly]; exact polyFacts_rotate hQ hFam hne hR i0
    · exact extractOK_rot X.ectx hgK hgc hgi hpoly X.hCs X.hCm
    · rw [hpoly, Existence.boundary_rotate]
  · have hPv : ∀ k, k < K → C.P.vtx k = ((Q.hostPoly S (reg r)).rotate i0).vtx
        (((Q.hostPoly S (reg r)).rotate i0).n - 1 - k) := by
      intro k hk
      rw [hvtx k hk, hrn, Existence.vtx_rotate _ _ (by rw [hostPoly_n]; omega), hostPoly_n]
      unfold rho; grind
    refine ⟨i0, g, ⟨X, hgK, hgc, hgi, hn, hrepH, hvtx, ?_, ?_, ?_⟩⟩
    · exact auto polyFacts_rev hQ hFam hne hR i0
    · refine extractOK_rev X.ectx hgK hgc hgi hn (fun k hk => ?_)
        (polyFacts_rev hQ hFam hne hR i0 (by grind)
          (by grind)).1 X.hCs X.hCm
      rw [hvtx k hk]
      unfold rho; grind
    · rw [Mountain.rev_boundary (by rw [hn, hrn]) fun k hk => hPv k (by rw [hrn] at hk; exact hk),
        Existence.boundary_rotate]
