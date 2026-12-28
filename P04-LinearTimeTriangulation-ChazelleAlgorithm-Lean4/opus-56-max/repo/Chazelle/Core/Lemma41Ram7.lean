module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Ram6

/-!
# WP-J, part 15: one merge step

`pairS sM`: read two consecutive nodes from the level array, write the descriptor of their union,
merge them with the merge program `sM`, and append the cell `[TD, NF, prev]` of the new node
(`pairS_exec`).  Everything below the entry allocator is kept, so earlier nodes survive
(`NodeOK.agree`), and the context keeps holding (with the same capacity).
-/

namespace Chazelle.Core.L41

open Machine Programs WalkKey

@[expose] public section

variable {r A ptr prev i j hX γ₀ tgt hp d1 f1 d2 f2 γ1 γ2 : ℕ}

/-- **One merge step.** -/
def pairS (sM : Stmt) : Stmt := preB ;; descS ;; setupB ;; sM ;; postB

/-- The registers of band `bL41` written by a merge step. -/
def PairRG (r : ℕ) : Prop :=
  DescRG r ∨ r = 160035 ∨ r = 160036 ∨ r = 160037 ∨ r = 160090 ∨ r = 160091 ∨ r = 160092 ∨
    r = 160093 ∨ r = 160062 ∨ r = 160063 ∨ r = 160064 ∨ r = 160065

attribute [grind =] PairRG

/-- The cost of one merge, in terms of the chord counts `x, y`, the granularity `γ` of the parts
and the length `M` of the union. -/
def mergeCostV (κ F G H : ℕ → ℕ) (x y γ M : ℕ) : ℕ :=
  κ 4 * (x + y + 1) * F (γ + fuseLoss) * G (γ + fuseLoss) *
    (H (γ + fuseLoss) + Nat.clog 2 (M + 1) + 1)

theorem band_l41_notin : bL41 ∉ mergeBands ∪ oracleBands := by decide

theorem bandOf_l41 (h1 : 160000 ≤ r) (h2 : r < 170000) : bandOf r = bL41 := by
  grind

section
variable (h : bandOf r ∉ mergeBands ∪ oracleBands)
include h

theorem bk_false_of : Bk r = false := by
  grind

theorem not_mergeReg_of :
    r < 100000 ∨ 100009 < r := by
  by_contra hc
  grind

end

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **One merge step on the RAM.** -/
theorem pairS_exec (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hWn : P.n + 3 ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
    (hMM : MergeMeets sM κ F G H X Ok) (hXc : X.CapLocal)
    (hOk : ∀ C : Chain, C.P = P.sheared → Ok P C.model)
    {c : Config} (hw : WordsBounded W c)
 {C1 C2 : Chain}
    (hA : c.nreg ALLOC = A) (h65 : c.nreg 160065 = ptr) (h63 : c.nreg 160063 = prev)
    (h62 : c.nreg 160062 = i) (h64 : c.nreg 160064 = j) (h33 : c.nreg 160033 = γ₀)
    (h34 : c.nreg 160034 = tgt) (h00 : c.nreg 160000 = hX)
    (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2) (h81 : c.nreg 160081 = 5)
    (h83 : c.nreg 160083 = 3) (h84 : c.nreg 160084 = 4)
    (m1 : c.nmem ptr = d1) (m2 : c.nmem (ptr + 1) = f1) (m3 : c.nmem (ptr + 2) = d2)
    (m4 : c.nmem (ptr + 3) = f2)
    (hn1 : NodeOK P c.nmem A hp d1 f1 C1 γ1) (hn2 : NodeOK P c.nmem A hp d2 f2 C2 γ2)
    (hγ1 : γ1 ≤ γ₀) (hγ2 : γ2 ≤ γ₀) (hcons : C2.s = C1.s + C1.m)
    (hXh : X.holds P c.nmem hX A) (hcap : γ₀ + fuseLoss ≤ X.cap P c.nmem hX)
    (htg : γ₀ + fuseLoss ≤ tgt)
    (hptr : ptr + 4 ≤ W) (hi : i + 2 ≤ W) (hj : j + 1 ≤ W)
    (hbud : A + 5 + mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀ (C1.m + C2.m) + 3 ≤ W) :
    ∃ c' k, Exec P W (pairS sM) c c' k ∧
      k ≤ mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀ (C1.m + C2.m) + 329 ∧
      WordsBounded W c' ∧ c'.nreg ALLOC ≤ A + k ∧
      ∃ E TD f C, A + 5 ≤ E ∧ E ≤ A + 5 + mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀
          (C1.m + C2.m) ∧
        c'.nreg ALLOC = E + 3 ∧ c'.nmem E = TD ∧ c'.nmem (E + 1) = f ∧ c'.nmem (E + 2) = prev ∧
        C.s = C1.s ∧ C.m = C1.m + C2.m ∧ NodeOK P c'.nmem (E + 3) hp TD f C tgt ∧
        c'.nreg 160063 = E ∧ c'.nreg 160065 = ptr + 4 ∧ c'.nreg 160062 = i + 2 ∧
        c'.nreg 160064 = j + 1 ∧
        sameBelow A c'.nmem c.nmem ∧ sameBelow A c'.rmem c.rmem ∧
        c'.output = c.output ∧
        X.holds P c'.nmem hX (E + 3) ∧ X.cap P c'.nmem hX = X.cap P c.nmem hX ∧
        (agreesOn r c' c, bandOf r ∉ mergeBands ∪ oracleBands → ¬ PairRG r → r ≠ ALLOC) ∧
        (∀ r, bandOf r ∉ mergeBands ∪ oracleBands → ¬ PairRG r → c'.rreg r = c.rreg r) := by
  have_hAl
  have_hQn
  obtain ⟨d1a, d1P, d1h, d1A, hpA, d1n, N1, hN1, hc1⟩ := hn1
  obtain ⟨d2a, d2P, d2h, d2A, -, d2n, N2, hN2, hc2⟩ := hn2
  have hlen : C1.m + C2.m + 1 ≤ C1.P.n := by grind
  obtain ⟨c1, k1, e1, hk1, hw1, l35, l90, l36, l91, l37, lA, fr1, hm1, hrr1, hrm1, ho1⟩ :=
    auto preB_exec (P := P)
  rw [m1] at l35; rw [m2] at l90; rw [m3] at l36; rw [m4] at l91
  have c1r : agreesOn r c1 c, 160000 ≤ r → r < 160035 := by grind
  -- 2. the descriptor of the union
  obtain ⟨c2, k2, e2, hk2, hw2, -, t0, t1, t2, t3, t4, hm2, fr2, frr2, hrm2, ho2⟩ :=
    auto descS_exec hG hWn hw1 l35 l36 l37 _
      (by rwa [hm1]) (by rwa [hm1])
  have c21 : agreesOn r c2 c1, bandOf r ∉ mergeBands ∪ oracleBands → ¬ PairRG r :=
    by grind
  have c2r : agreesOn r c2 c, 160000 ≤ r → r < 160035 := by grind
  have c2A : c2.nreg ALLOC = A + 5 := by
    grind
  have c2_37 : c2.nreg 160037 = A := by
    grind
  have c2_84 : c2.nreg 160084 = 4 := by
    grind
  have mem2 : sameBelow A c2.nmem c.nmem := by grind
  -- the descriptor of the union at `A`
  have hTDm : c2.nmem A = hp := by grind
  -- 3. the merge registers
  obtain ⟨c3, k3, e3, hk3, hw3, r0, r1, r2, r3, r4, r5, r6, r7, r9, fr3, hm3, hrr3, hrm3, ho3⟩ :=
    setupB_exec (P := P) hw2
  rw [show c2.nreg 160035 = d1 by
      grind] at r0; rw [show c2.nreg 160036 = d2 by
                        grind] at r1; rw [c2_37] at r2; rw [show c2.nreg 160090 = f1 by
                                                            grind] at r3; rw [show c2.nreg 160091 = f2 by
                                                                              grind] at r4
  rwd [c2r, h33] at r5; rwd [c2r, h34] at r6
  rw [c2_84] at r7; rwd [c2r, h00] at r9
  have c3A : c3.nreg ALLOC = A + 5 := by grind
  have mem3 : sameBelow A c3.nmem c.nmem := by grind
  have hcap3 := auto hXc
  -- the nodes at `c3`
  have hn1' : NodeOK P c3.nmem (c3.nreg ALLOC) hp d1 f1 C1 γ1 := by
    exact auto (NodeOK.agree ⟨d1a, d1P, d1h, d1A, hpA, d1n, N1, hN1, hc1⟩ mem3).mono
  have hn2' : NodeOK P c3.nmem (c3.nreg ALLOC) hp d2 f2 C2 γ2 := by
    exact auto (NodeOK.agree ⟨d2a, d2P, d2h, d2A, by omega, d2n, N2, hN2, hc2⟩ mem3).mono
  have hTD3 : ChainDescAt c3.nmem A P.sheared (Host.whole P.n) (jOf C1 C2 hlen).whole := by
    rw [hm3]; exact (by
                  refine descWhole hlen (by grind) hcons (auto chainDescAt_agree) (auto chainDescAt_agree) ?_ t1 t2 t3 ?_
                  · grind
                  · rwd [t4, hm1, mem2, mem2])
  have hcost : mergeCost κ F G H c3 =
      mergeCostV κ F G H (c.nmem f1) (c.nmem f2) γ₀ (C1.m + C2.m) := by
    unfold mergeCost mergeCostV
    rw [r7, r3, r4, r5, r2, show c3.nmem f1 = c.nmem f1 by
        rw [(hN1.transport mem3).holds.1, hN1.holds.1], show c3.nmem f2 = c.nmem f2 by
        rw [(hN2.transport mem3).holds.1, hN2.holds.1], hm3, t2]
  -- 4. the merge
  obtain ⟨c4, k4, e4, hk4, hpost, fr4⟩ := auto hMM P W c3 hw3 (auto mergePre_of hG hWh (by
        rw [r9, c3A]; exact auto X.mono _ _ _ _ _ _ (auto X.local_ _ _ _ _ _ _ hXh)) _ r7 _
        hn1' hn2' _ _ hcons hlen r0 r1 r2 r3 r4 hTD3
        _ _
        hOk)
  replace hk4 : k4 ≤ mergeCost κ F G H c3 := hk4
  rw [hcost] at hk4
  obtain ⟨fr4r, fr4rr, fr4m, fr4rm, fr4o, fr4a, fr4b⟩ := fr4
  obtain ⟨N, -, hNW, hNc⟩ := hpost _ _ N1 N2 (by
      rw [r0, r1, r2]
      refine ⟨?_, ?_, hTD3⟩
      · exact hn1'.1
      · rw [auto jOf_right]; exact hn2'.1) (by rw [r3]; exact (hN1.transport mem3).holds)
    (by rw [r4]; exact (hN2.transport mem3).holds)
  rw [r6, r7] at hNc
  set E := c4.nreg ALLOC with hE
  have c43 : agreesOn r c4 c3, bandOf r ∉ mergeBands ∪ oracleBands → r ≠ ALLOC :=
    by omega
  have c4_37 : c4.nreg 160037 = A := by
    grind [band_l41_notin]
  have c4_84 : c4.nreg 160084 = 4 := by
    grind [band_l41_notin]
  have c4k : agreesOn r c4 c, 160065 ≤ r → r < 160090 := fun r a b => by
    rw [auto c43 r (by grind [band_l41_notin, bandOf_l41]), auto fr3 r,
      auto fr2 r]
    exact auto fr1 r
  have c4k' : agreesOn r c4 c, 160057 ≤ r → r < 160065 := fun r a b => by
    rw [auto c43 r (by grind [band_l41_notin, bandOf_l41]), auto fr3 r,
      auto fr2 r]
    exact auto fr1 r
  -- 5. the cell and the advance
  obtain ⟨c5, k5, e5, hk5, hw5, w0, w1, w2, hm5, a5, q63, q65, q62, q64, fr5, hrr5, hrm5, ho5⟩ :=
    auto postB_exec (P := P) e4.wb_right hE.symm c4_37 rfl (by rwd [c4k', h63])
      _ _
      _ (by grind [bandOf_l41, band_l41_notin])
      _ _
      c4_84 _ hptr hi hj
  -- memory
  have mem53 : sameBelow (A + 5) c5.nmem c3.nmem := by grind
  have mem5 : sameBelow A c5.nmem c.nmem := fun a ha => by
    grind
  refine ⟨c5, k1 + (k2 + (k3 + (k4 + k5))), e1 ;; e2 ;; e3 ;; e4 ;; e5,
    by omega, hw5, by grind, E, A, c4.nreg 100008, (jOf C1 C2 hlen).whole, by omega, by
      omega, a5, w0, w1, w2,
    rfl, rfl, ⟨?_, ?_, ?_, by omega, by omega, ?_, N, ?_, hNc⟩, q63, q65, q62, q64, mem5,
    fun a ha => ?_, ?_, ?_, ?_, fun r h1 h2 h3 => ?_, fun r h1 h2 => ?_⟩
  · exact auto chainDescAt_agree hTD3 _ (by rw [hm3]; try exact hTDm) _ mem53
  · rw [jOf_whole_P]; omega
  · rw [auto mem53, hm3]; omega
  · show C1.s + (C1.m + C2.m) + 1 ≤ P.n; omega
  · exact (hNW.transport fun a ha => hm5 a (Or.inl ha)).mono (by omega)
  · rwd [hrm5, fr4rm, hrm3, hrm2, hrm1]
  · grind
  · refine X.mono _ _ _ _ _ (by grind) (X.local_ _ _ _ _ _ ?_ hXh)
    intro a ha; exact (mem5 a ha).symm
  · exact auto hXc
  all_goals grind [bk_false_of, not_mergeReg_of]
