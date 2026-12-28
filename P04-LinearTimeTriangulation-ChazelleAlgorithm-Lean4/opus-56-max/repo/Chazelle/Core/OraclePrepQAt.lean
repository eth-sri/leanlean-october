module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepCost

/-!
# Lemma 3.6 (WP-H), preprocessing part 35: the structure from the memory facts

`qat_of`: from the memory facts established by the preprocessing (the header at `O`, the
descriptors, tables and arrays below `E = O + 18`, and the input descriptors below `A₀`), the
structure `QAt` holds for every memory agreeing below `E`.
-/

namespace Chazelle.Core.OracleR

open OracleQ OracleBook

@[expose] public section

variable {A₀ D NB γ O E k POS FL LAB DL nD ORD RK CH MD TB L : ℕ}

/-- The values of the structure. -/
def qvFin (P : Polygon) (m₀ : ℕ → ℕ) (D NB A K POS FL LAB DL nD ORD RK CH MD TB L : ℕ) : QV where
  D := D
  NB := NB
  s := m₀ (D + 1)
  m := m₀ (D + 2)
  tIdx := m₀ (D + 3)
  β := m₀ (D + 4)
  sS := if m₀ (D + 4) = 1 then m₀ (D + 3) else 2 * m₀ (D + 2) - m₀ (D + 3)
  tv := (m₀ (D + 1) + m₀ (D + 3)) % P.n
  hz := 0
  σb := 0
  zo := none
  A := A
  POS := POS
  FL := FL
  LAB := LAB
  DL := DL
  nD := nD
  ORD := ORD
  RK := RK
  CH := CH
  K := K
  MD := MD
  TB := TB
  L := L
  CB := m₀ (NB + 3)
  AB := m₀ (NB + 4)
  RB := m₀ (NB + 5)
  SB := m₀ (NB + 6)
  LB := m₀ (NB + 7)
  μ := A + 3

/-- The words of the header. -/
def hdrVals (D NB γ E A POS FL LAB DL nD ORD RK CH K MD TB L μ : ℕ) : List ℕ :=
  [D, NB, γ, E, A, POS, FL, LAB, DL, nD, ORD, RK, CH, K, MD, TB, L, μ]

set_option maxHeartbeats 16000000 in
/-- **The structure from the memory facts.** -/
theorem qat_of {P : Polygon} {m m₀ : ℕ → ℕ} {H : Host} {C : Chain}
    {N : NF} {B : BookData} {Vc : QV}
    (hG : P.GoodEnv) (hCQ : C.P = P.sheared)
    (hD : ChainDescAt m₀ D P.sheared H C) (hwf : ChainWF P A₀ m₀ D)
    (hNFw : NFWithin m₀ NB A₀ N) (hcan : IsCanonicalNF C.model P.sheared N γ 4)
    (hagree : sameBelow A₀ m m₀)
    (hhdr : ∀ i, i < 18 → m (O + i) = (hdrVals D NB γ E N.arcs.length POS FL LAB DL nD ORD RK CH
      N.chords.length MD TB L (N.arcs.length + 3)).getD i 0)
    (hE : E = O + 18)
    (hCHA : A₀ ≤ CH) (hCHM : CH + N.chords.length ≤ MD) (hTB : TB = MD + 6)
    (hPOS : TB + L ≤ POS) (hPOSO : POS + N.arcs.length ≤ O)
    (hFL : FL + (N.arcs.length + 3) ≤ O) (hLAB : LAB + (N.arcs.length + 3) ≤ O)
    (hDL : DL + nD ≤ O) (hORD : ORD + (N.arcs.length + 3) ≤ O)
    (hRK : RK + (N.arcs.length + 3) ≤ O)
    (hmd0 : m MD = 0) (hmdc : ∀ i, i < 5 → m (MD + 1 + i) = m₀ (D + i))
    (htab : ∀ j, j < L → m (TB + j) = 2 ^ j) (hAlt : N.arcs.length < 2 ^ L)
    (hKlt : N.chords.length < 2 ^ L) (hL : L = Nat.clog 2 (N.arcs.length + N.chords.length + 1))
    (hpos : ∀ j, j < N.arcs.length → m (POS + j) < N.arcs.length ∧
      N.seq.getD (m (POS + j)) 0 = j)
    (hchlt : ∀ q, q < N.chords.length → m (CH + q) < N.chords.length)
    (hchinj : ∀ q q', q < N.chords.length → q' < N.chords.length → m (CH + q) = m (CH + q') →
      q = q')
    (hVc : Vc.CB = m₀ (NB + 3) ∧ Vc.m = m₀ (D + 2) ∧ Vc.s = m₀ (D + 1) ∧
      Vc.tv = (m₀ (D + 1) + m₀ (D + 3)) % P.n)
    (hchsort : ∀ q q', q ≤ q' → q' < N.chords.length →
      ChLe P C Vc m₀ (m (CH + q)) (m (CH + q')))
    (hgok : GraphOK C P.sheared N B) (hBN : B.N = N.arcs.length + 3)
    (hcl : ClFacts m B FL LAB k) (hord : OrdFacts m (N.arcs.length + 3) FL LAB DL nD ORD RK) :
    Robust E m fun m'' => ∃ V H C N B k, QAt P m'' O E V H C N B k := by
  intro m'' hm''
  have_hsimp
  obtain ⟨hNB7⟩ := NFLoc.nfWithin_bounds hNFw hcan.1 (arcs_pos hsimp hcan.1)
  have hNB11 := NFLoc.robust_addr fun m' hm' => (hNFw m' hm').2.2.2.2.1
  obtain ⟨hDA, hall⟩ := hwf
  obtain ⟨hHl, hHwf, hHb, hCs⟩ := hall H C hD
  have hOE : O + 18 ≤ E := by omega
  have hA₀O : A₀ ≤ O := by omega
  have ag0 : sameBelow A₀ m'' m₀ := fun a ha => by grind
  have agE : sameBelow O m'' m := fun a ha => auto hm'' a
  have hNF'' : NFAt m'' NB N := hNFw m'' ag0
  set A := N.arcs.length with hAdef
  set K := N.chords.length with hKdef
  set V := qvFin P m₀ D NB A K POS FL LAB DL nD ORD RK CH MD TB L with hV
  have hVA : V.A = A := rfl
  have hVK : V.K = K := rfl
  have hVL : V.L = L := rfl
  have hVCH : V.CH = CH := rfl
  have hh : ∀ i, i < 18 → m'' (O + i) = (hdrVals D NB γ E A POS FL LAB DL nD ORD RK CH K MD TB L
      (A + 3)).getD i 0 := fun i hi => by grind
  have hcb : ∀ i, i < K → m₀ (NB + 3) + 5 * i + 4 < A₀ := fun i hi => by
    have h1 : Robust A₀ m₀ fun m' => m' (m' (NB + 3) + (5 * i + 4)) = (N.chord i).dn :=
      fun m' hm' => by
        have := ((hNFw m' hm').2.2.2.2.2.1 i hi).2.2.2.2
        omega
    have := (NFLoc.robust_addr2 h1).2; omega
  refine ⟨V, H, C, N, B, k, ?_⟩
  exact
    { lD := auto hh 0
      lNB := auto hh 1
      lE := auto hh 3
      lA := auto hh 4
      lPOS := auto hh 5
      lFL := auto hh 6
      lLAB := auto hh 7
      lDL := auto hh 8
      lnD := auto hh 9
      lORD := auto hh 10
      lRK := auto hh 11
      lCH := auto hh 12
      lK := auto hh 13
      lMD := auto hh 14
      lTB := auto hh 15
      lL := auto hh 16
      lμ := auto hh 17
      O_le := hOE
      ds := by grind [qvFin]
      dm := by grind [qvFin]
      dt := by grind [qvFin]
      dβ := by grind [qvFin]
      sS := rfl
      tv := rfl
      desc := by exact auto chainDescAt_agree
      CQ := hCQ
      simple := hsimp
      hostLen := hHl
      hostWF := hHwf
      D_le := by grind [qvFin]
      host_le := by grind [qvFin]
      s_lt := hCs
      nCB := by grind [qvFin]
      nAB := by grind [qvFin]
      nRB := by grind [qvFin]
      nSB := by grind [qvFin]
      nLB := by grind [qvFin]
      nf := by show NFAt m'' NB N; omega
      canon := by rwd [hh]; exact hcan
      hA := rfl
      hK := rfl
      regs := fun r hr => by
        have h1 : Robust A₀ m₀ fun m' => m' (m' (NB + 5) + (5 * r + 4)) = (N.region r).wt :=
          fun m' hm' => by
            have := ((hNFw m' hm').2.2.2.2.2.2.2.1 r hr).2.2.1
            omega
        obtain ⟨h5⟩ := NFLoc.robust_addr2 h1
        refine ⟨by grind [qvFin], fun t ht => ?_⟩
        show m₀ (NB + 7) + m'' (m₀ (NB + 5) + 5 * r + 1) + t < E
        rwd [ag0]
        have := auto robust_addrF
          _
          fun m' hm' => ((hNFw m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.1 t ht
        omega
      pos := fun j hj => by
        rw [hVA] at hj
        show m'' (POS + j) < A ∧ N.seq.getD (m'' (POS + j)) 0 = j
        rwd [agE]; grind
      POS_le := by grind [qvFin]
      gOK := hgok
      μ := hBN
      FL_le := by grind [qvFin]
      LAB_le := by grind [qvFin]
      hlab := (auto hcl.mono).hlab
      dl := (auto hord.mono (m' := m'') (X := O)).dl
      dl_all := (auto hord.mono (m' := m'') (X := O)).dl_all
      DL_le := by grind [qvFin]
      nD_le := by
        show nD ≤ 7 * k ^ 2
        rw [hord.nD_eq]
        have := hcl.card; grind
      clus := fun l => by
        have := (auto hcl.mono).clus l
        rw [hBN] at this; exact this
      k_pos := hcl.k_pos
      μ_le := by have := hcl.μ_le; rw [hBN] at this; exact this
      μ_A := le_rfl
      k_min := by have := hcl.k_min; rw [hBN] at this; exact this
      ord_lt := (auto hord.mono (m' := m'') (X := O)).ord_lt
      ord_inj := (auto hord.mono (m' := m'') (X := O)).ord_inj
      ord_rk := (auto hord.mono (m' := m'') (X := O)).ord_rk
      ord_sorted := (auto hord.mono (m' := m'') (X := O)).ord_sorted
      ORD_le := by grind [qvFin]
      RK_le := by grind [qvFin]
      ch_lt := fun q hq => by
        rw [hVK] at hq
        show m'' (CH + q) < K; grind
      ch_inj := fun q q' hq hq' e => by
        rw [hVK] at hq hq'
        rw [hVCH, auto agE, auto agE] at e; grind
      ch_sorted := fun q q' hqq hq' => by
        rw [hVK] at hq'
        show ChLe P C V m'' (m'' (CH + q)) (m'' (CH + q'))
        rwd [agE, agE]
        have hs := hchsort q q' hqq hq'
        have a1 := auto hchlt q
        have a2 := hchlt q' hq'
        rw [chLe_V_congr (V' := V) hVc.1 hVc.2.1 hVc.2.2.1 hVc.2.2.2] at hs
        refine (chLe_congr fun x hx => ?_).1 hs
        grind [qvFin]
      tab := fun j hj => by
        show m'' (TB + j) = 2 ^ j; grind
      A_lt := hAlt
      K_lt := hKlt
      L_le := by
        show L ≤ Nat.clog 2 (A + K) + 1
        rw [hL]; exact clog_succ_le _
      TB_le := by grind [qvFin]
      CH_le := by grind [qvFin]
      NB_TB := by grind [qvFin]
      AB_TB := by grind [qvFin]
      SB_TB := by grind [qvFin]
      CB_TB := fun i hi => by grind [qvFin]
      md0 := by grind [qvFin]
      md := fun i hi => by
        show m'' (MD + 1 + i) = m'' (D + i)
        rwd [agE, hmdc i hi, ag0]
      MD_le := by grind [qvFin] }
