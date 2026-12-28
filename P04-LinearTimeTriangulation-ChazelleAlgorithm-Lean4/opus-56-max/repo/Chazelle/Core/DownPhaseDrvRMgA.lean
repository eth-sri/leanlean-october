module

public import Chazelle.Auto
public import Chazelle.Core.Lemma41Node

/-!
# Down-phase driver (RAM side): merges on a region host, the precondition

`mergePreR`: two consecutive sub-chains `C₁`, `C₂` of a region host `H` (well formed, regular,
simple, at most `64` items) with descriptors on the host handle, the descriptor of their union,
canonical normal forms of both, a generic junction and the degree cap of the union give
`MergePre X OkModel` (the analogue of `L41.mergePre_of` for an arbitrary host).
-/

namespace Chazelle.Core.DrvR

open Chazelle L41

@[expose] public section

variable {P : Polygon} {H : Host} {C C1 C2 : Chain} {E d HB W d1 f1 d2 f2 TD γ1 γ2 : ℕ}

/-- The models of chains on a well-formed, regular, simple host are served by the oracles. -/
theorem okModel_host (hHok : H.length ≤ 64)
    (hreg : HostRegular P.sheared.n H) (hP : C.P = H.poly P.sheared) (hsimp : (H.poly P.sheared).Simple) :
    OkModel P C.model :=
  ⟨H, C, hHok, hreg, hP, by grind, rfl⟩

/-- A chain descriptor on a well-formed host is well formed. -/
theorem chainWF_host {m : ℕ → ℕ}
    (hHA : HostAt m HB H) (hHok : H.length ≤ 64) (hwf : HostWF P.n H)
    (hHB : HB + 3 * H.length + 4 ≤ E) (hd : ChainDescAt m d P.sheared H C) (hdh : m d = HB)
    (hdA : d + 5 ≤ E) (hs : C.s < C.P.n) : ChainWF P E m d := by
  refine ⟨hdA, fun H' C' hC' => ?_⟩
  have hH : H' = H := auto NFLoc.hostAt_unique hC'.1
  grind [ChainDescAt]

/-- **The precondition of a merge on a region host** (`L41.mergePre_of` for an arbitrary host). -/
theorem mergePreR {c : Config} {X : MemCtx} (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W) (hX : X.holds P c.nmem (rd c bMerge 9) (c.nreg ALLOC))
    (hcap : rd c bMerge 5 + fuseLoss ≤ X.cap P c.nmem (rd c bMerge 9))
    (h7 : 4 ≤ rd c bMerge 7) (h56 : rd c bMerge 5 + fuseLoss ≤ rd c bMerge 6)
 {N1 N2 : NF}
    (hHA : HostAt c.nmem HB H) (hHok : H.length ≤ 64) (hwf : HostWF P.n H)
    (hreg : HostRegular P.sheared.n H) (hsimp : (H.poly P.sheared).Simple)
    (hHB : HB + 3 * H.length + 4 ≤ c.nreg ALLOC)
    (hd1 : ChainDescAt c.nmem d1 P.sheared H C1) (hd1h : c.nmem d1 = HB) (hd1A : d1 + 5 ≤ c.nreg ALLOC)
    (hd2 : ChainDescAt c.nmem d2 P.sheared H C2) (hd2h : c.nmem d2 = HB) (hd2A : d2 + 5 ≤ c.nreg ALLOC)
    (hcons : C2.s = C1.s + C1.m) (hlen : C1.m + C2.m + 1 ≤ C1.P.n)
    (hs1 : C1.s < C1.P.n) (hs2 : C2.s < C2.P.n)
    (hTD : ChainDescAt c.nmem TD P.sheared H (jOf C1 C2 hlen).whole) (hTDh : c.nmem TD = HB)
    (hTDA : TD + 5 ≤ c.nreg ALLOC)
    (r0 : rd c bMerge 0 = d1) (r1 : rd c bMerge 1 = d2) (r2 : rd c bMerge 2 = TD)
    (r3 : rd c bMerge 3 = f1) (r4 : rd c bMerge 4 = f2)
    (hN1 : NFWithin c.nmem f1 (c.nreg ALLOC) N1) (hN2 : NFWithin c.nmem f2 (c.nreg ALLOC) N2)
    (hc1 : IsCanonicalNF C1.model P.sheared N1 γ1 (rd c bMerge 7))
    (hc2 : IsCanonicalNF C2.model P.sheared N2 γ2 (rd c bMerge 7))
    (hγ1 : γ1 ≤ rd c bMerge 5) (hγ2 : γ2 ≤ rd c bMerge 5)
    (hgen : SharedGeneric (jOf C1 C2 hlen))
    (hfd : (jOf C1 C2 hlen).whole.model.FullDegLe P.sheared (rd c bMerge 7)) :
    MergePre X OkModel P W c := by
  set J := jOf C1 C2 hlen with hJ
  have hP1 := hd1.2.1
  have hP2 := hd2.2.1
  have hl : J.left = C1 := jOf_left C1 C2 hlen
  have hr : J.right = C2 := auto jOf_right
  have hwP : J.whole.P = H.poly P.sheared := by rw [jOf_whole_P]; omega
  have hsT : J.whole.s < J.whole.P.n := by rw [jOf_whole_s, jOf_whole_P]; omega
  refine ⟨hG, hWh, hX, hcap, h7, h56,
    ⟨?_, ?_, ?_, fun H' hH' => ?_⟩, H, J, N1, N2, ⟨?_, ?_, ?_⟩,
    by rw [show J.P = H.poly P.sheared from hwP]; omega, hgen,
    by grind [okModel_host],
    by grind [okModel_host], auto okModel_host,
    hfd, by grind⟩
  · grind [chainWF_host]
  · grind [chainWF_host]
  · grind [chainWF_host]
  · rw [r2, hTDh] at hH'
    rw [NFLoc.hostAt_unique hH' hHA, ← show P.sheared.n = P.n from shear_n _ _]; omega
  · rwa [r0, hl]
  · rwa [r1, hr]
  · rwa [r2]
