module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandQ4
public import Chazelle.Core.SweepIoS0CandBsMain

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query, part 5

* `candQ_spec`: the per-query clause of `S0CandSpec` for `candQ ls` (with a binary search `ls`
  meeting the body of `LSearchSpec`), cost `qK κL (TLR + 1)`;
* `initSpec_mono`: `InitSpec` for a larger cost function;
* **`s0CandSpec_of`**: `S0CandSpec` from the contract of the initialisation (`InitPartSpec`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Machine Programs SweepRam Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {m m' κ κ' : ℕ → ℕ} {AL G E j κL : ℕ} {ls init : Stmt}

/-- The body of `LSearchSpec` for a given statement and constant. -/
def LSearchOK (lsearch : Stmt) (κ : ℕ) : Prop :=
  ∀ (P : Polygon) (W : ℕ) (J : Merge.Junction) (c₀ c : Config),
    IInv W c₀ c → Consts c₀ → ChainCtx P W c (sw 2) J.whole →
    (∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j) →
    c.nreg TBR + c.nreg TLR ≤ c.nreg ALLOC →
    c.nreg (sw 301) < 2 ^ c.nreg TLR →
    c.nreg (sw 300) + 7 * c.nreg (sw 301) ≤ c.nreg ALLOC →
    c.nreg (sw 40) < J.whole.model.W.n →
    (∀ j, j < c.nreg (sw 301) → P.PosW J (c.nmem (c.nreg (sw 300) + 7 * j))
      (c.nmem (c.nreg (sw 300) + 7 * j + 1))) →
    P.PosW J (c.nreg lsxE) (c.nreg lsxH) →
    (∀ i j, i ≤ j → j < c.nreg (sw 301) →
      lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j →
      lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ i) →
    c.nreg ALLOC + κ * (c.nreg TLR + 1) ≤ W →
    IRS P W c₀ lsearch c (κ * (c.nreg TLR + 1)) fun c' =>
      c'.nreg lsI ≤ c.nreg (sw 301) ∧
      (∀ j, j < c'.nreg lsI →
        lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (∀ j, c'.nreg lsI ≤ j → j < c.nreg (sw 301) →
        ¬ lsPr P J c.nmem (c.nreg (sw 300)) (c.nreg (sw 40)) ⟨c.nreg lsxE, c.nreg lsxH⟩ j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem

theorem lsearchOK_of (h : LSearchSpec) : ∃ ls κ, LSearchOK ls κ := h

/-- The constant of the per-query cost. -/
def qK (κL : ℕ) : ℕ := κL + checkK + 10

attribute [grind =] qK

/-- The predicate of the search does not depend on the memory outside the log. -/
theorem lsPr_congr {P : Polygon} {J : Merge.Junction} {x : WPos}
 (hm : sameBelow (AL + 7 * E) m m') (hj : j < E) :
    lsPr P J m AL G x j ↔ lsPr P J m' AL G x j := by
  grind [lsPr]

theorem frQ_partFr {c c' : Config} (h : FrQ c c') : PartFr c c' :=
  ⟨fun r hr h1 _ h3 hra => auto h.1 r, h.2.1, h.2.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The per-query clause of `S0CandSpec`** for `candQ ls`. -/
theorem candQ_spec (hLs : LSearchOK ls κL) :
    ∀ (P : Polygon) (W : ℕ) (X : MemCtx) (Ok : Polygon → Model → Prop) (J : Merge.Junction)
      (H : Host) (N₁ N₂ : NF) (E : ℕ) (c₀ c : Config) (L : Set ℝ) (z : Point),
      AEnv P W X Ok J H N₁ N₂ E c₀ → Aux P J N₂ c₀ → IInv W c₀ c →
      z ∈ J.left.set → z ≠ J.shared → z.2 ≤ J.right.top.2 →
      J.whole.FreeAt z (dirOf (c.nreg qD)) →
      c.nreg zP < J.whole.model.W.n →
      J.whole.model.ProperPos P.sheared P.n ⟨c.nreg zP, c.nreg zPh⟩ →
      Arrival J.whole.model.W z (-dirOf (c.nreg qD)) (c.nreg zP)
        (J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩) →
      c.nreg bL = 1 → c.nreg bR = 1 →
      AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z (dirOf (c.nreg qD)) L c →
      c.nreg ALLOC + qK κL * (c₀.nreg TLR + 1) ≤ W →
      IRS P W c₀ (candQ ls) c (qK κL * (c₀.nreg TLR + 1))
        (fun c' =>
          (∃ L', AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z
              (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
            (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
            (∀ (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)), rs.length = rd c₀ bSweep 201 →
              StopRecsAt c₀.nmem (rd c₀ bSweep 200) rs →
              ∀ r ∈ rs, r.1 = c.nreg zP →
                J.whole.model.param P.sheared ⟨r.1, r.2.1⟩ =
                  J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩ →
                dirOf r.2.2.2.2 = -dirOf (c.nreg qD) →
                ∀ τ, 0 < τ → stopOrig J P.sheared N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
                  rayPt z (dirOf (c.nreg qD)) τ → τ ∈ L') ∧
            (∀ j, j < 2 * N₂.nChords →
              tabOf J P.sheared c₀.nmem (rd c₀ bSweep 302) j =
                some (c.nreg zP, J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩) →
              endDir j = -dirOf (c.nreg qD) → J.endOrigin P.sheared N₂ j ∈ J.right.set →
              J.endOrigin P.sheared N₂ j ≠ J.shared → J.endOrigin P.sheared N₂ j ≠ J.right.top →
              ∀ τ, 0 < τ → J.endOrigin P.sheared N₂ j = rayPt z (dirOf (c.nreg qD)) τ →
                τ ∈ L')) ∧
          PartFr c c') := by
  intro P W X Ok J H N₁ N₂ E c₀ c L z hA hAux hI hz hzs hz2 _hfree hzP hzPp harr hbL hbR hacc
    hroom
  have hX := core_of_aux hAux
  rw [hbL, hbR] at hacc ⊢
  set zp := c.nreg zP with hzpdef
  set zh := c.nreg zPh with hzhdef
  set d := c.nreg qD with hddef
  have hA0 := hI.hA
  have fix : ∀ k, k < 700 → c.nreg (sw k) = c₀.nreg (sw k) := fun k hk =>
    auto hI.hin
  -- copy the query position
  have hcost : cIn.length + (κL * (c₀.nreg TLR + 1) + (checkK + 2)) ≤
      qK κL * (c₀.nreg TLR + 1) := by
    rw [show cIn.length = 2 by simp [cIn]]; unfold qK
    grind
  refine IRS.seq
    (IRS.block cIn hI (cIn_ok _ _)) ?_ |>.mono hcost fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨v1E, v1H, k1⟩ := cIn_val c.nmem c.nreg
  set c₁ := { c with nreg := regB c.nmem cIn c.nreg } with hc₁
  have nk1 : agreesOn q c₁ c, (q < sw 4020 ∨ sw 4021 < q) := by grind
  have fix1 : ∀ k, k < 700 → c₁.nreg (sw k) = c₀.nreg (sw k) := by grind
  have hAc₁ : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have hlog := hA.hlog
  rw [rd_sw, rd_sw] at hlog
  have hm1 : sameBelow (c₀.nreg ALLOC) c₁.nmem c₀.nmem := hI.hm
  have h6z : zh = 0 → 6 ≤ zp := (query_h6 hz harr)
  have hcongr : ∀ x : WPos, ∀ j, j < c₀.nreg (sw 301) →
      (lsPr P J c₁.nmem (c₁.nreg (sw 300)) (c₁.nreg (sw 40)) x j ↔
        lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) x j) := by grind [rd, lsPr_congr]
  have hTLR : c₁.nreg TLR = c₀.nreg TLR := by grind
  have hTBR : c₁.nreg TBR = c₀.nreg TBR := by grind
  -- the binary search
  have hsearch := auto hLs P W J c₀ c₁ hI₁ hA.hK (hA.ctxW hI₁)
    (fun j hj => by
      rw [hTLR] at hj; rw [hTBR, hm1 _ (by have := hA.hTW; omega)]; exact hA.htab j hj)
    (by rw [hTBR, hTLR]; have := hA.hTW; omega)
    (by rwd [fix1, hTLR]; have := hA.hbigE; grind [rd])
    _
    (by rwd [fix1, aenv_gW hA]; exact gW_lt_nat J)
    (fun j hj => by
      rwd [fix1] at hj
      rwd [fix1, hm1, hm1]
      exact log_posW hA hj)
    (by grind [Polygon.PosW])
    (fun i j hij hj hpr => by
      rwd [fix1] at hj
      rwd [hcongr]
      rw [hcongr _ j hj] at hpr
      exact auto log_mono)
    (by rw [hTLR, hAc₁]; omega)
  rw [hTLR] at hsearch
  refine IRS.seq hsearch ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨ht0, hs1, hs2, k2, hal2⟩
  rwd [fix1] at ht0 hs2
  rw [show c₁.nreg lsxE = zp from v1E, show c₁.nreg lsxH = zh from v1H] at hs1 hs2
  have hs2' : ∀ j, c₂.nreg lsI ≤ j → j < rd c₀ bSweep 301 →
      ¬ lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) ⟨zp, zh⟩ j := fun j hj1 hj2 h =>
    hs2 j hj1 hj2 ((hcongr _ j hj2).2 h)
  have nk2 : agreesOn q c₂ c, bandOf q ∉ oracleBands → (q < sw 4000 ∨ sw 4021 < q) → q ≠ ALLOC := fun q hb hq hqa => by
    grind
  have hfr2 : FrQ c c₂ := ⟨by grind,
    by omega, by grind⟩
  have hd₂ : c₂.nreg qD = d := auto nk2 qD (nob (by grind) (by grind))
  have hacc₂ :=
    hacc.transport fun j hj => auto nk2 (accA + j) (nob (by grind)
      (by grind))
  have h301 : c₂.nreg (sw 301) = rd c₀ bSweep 301 := auto hI₂.hin
  -- the final assembly from the completeness of the slot read
  have fin : ∀ c' L', AccOK P accA (J.ModB 1 1) J.whole.radius z (dirOf d) L' c' → L ⊆ L' →
      (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf d) τ))) →
      HC P J c₀ z zp zh d L' → FrQ c c' →
      ((∃ L', AccOK P accA (J.ModB 1 1) J.whole.radius z (dirOf d) L' c' ∧ L ⊆ L' ∧
            (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf d) τ))) ∧
            (∀ rs, rs.length = rd c₀ bSweep 201 →
              StopRecsAt c₀.nmem (rd c₀ bSweep 200) rs →
              ∀ r ∈ rs, r.1 = zp →
                J.whole.model.param P.sheared ⟨r.1, r.2.1⟩ =
                  J.whole.model.param P.sheared ⟨zp, zh⟩ →
                dirOf r.2.2.2.2 = -dirOf d →
                ∀ τ, 0 < τ → stopOrig J P.sheared N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
                  rayPt z (dirOf d) τ → τ ∈ L') ∧
            (∀ j, j < 2 * N₂.nChords →
              tabOf J P.sheared c₀.nmem (rd c₀ bSweep 302) j =
                some (zp, J.whole.model.param P.sheared ⟨zp, zh⟩) →
              endDir j = -dirOf d → J.endOrigin P.sheared N₂ j ∈ J.right.set →
              J.endOrigin P.sheared N₂ j ≠ J.shared → J.endOrigin P.sheared N₂ j ≠ J.right.top →
              ∀ τ, 0 < τ → J.endOrigin P.sheared N₂ j = rayPt z (dirOf d) τ →
                τ ∈ L')) ∧
          PartFr c c') := fun c' L' hacc' hLL hsnd hHC hfr => by
    obtain ⟨hst, htb⟩ := auto compl_of
    exact ⟨⟨L', hacc', hLL, hsnd, hst, htb⟩, frQ_partFr hfr⟩
  refine IRS.ite (fun ht => ?_) fun ht => ?_
  · rw [h301] at ht
    refine (check_irs hA hX hI₂ hz hzs hz2 hzP hzPp (by grind) (by rw [auto k2 _ (nob (by grind) (by grind))]; omega) (by rw [auto k2 _ (nob (by grind) (by grind))]; omega) ht
      (by grind) hs2' (by rw [hd₂]; omega) (by omega)).mono le_rfl ?_
    rintro c' ⟨L', hacc', hLL, hsnd, hHC, hfr⟩
    rw [hd₂] at hacc' hsnd hHC
    exact fin c' L' hacc' hLL hsnd hHC (hfr2.trans hfr)
  · refine IRS.skip hI₂ (fin c₂ L hacc₂ le_rfl (by grind) ?_ hfr2)
    intro i hi h1 h2 _ o τ _ _ _
    exfalso
    have := auto search_eq hA _ hs2' hi (key_of_match h1 h2)
    omega

/-- **`InitSpec` for a larger cost function.** -/
theorem initSpec_mono {Aux' : Polygon → Merge.Junction → NF → Config → Prop}
 (h : InitSpec init Aux' κ) (hκ : ∀ D, κ D ≤ κ' D) :
    InitSpec init Aux' κ' := by
  refine ⟨fun P W X Ok J H N₁ N₂ E c hw hA hroom => ?_, h.2⟩
  have hle : κ (c.nreg (sw 6)) * (rd c bSweep 201 + rd c bSweep 301 + 2 * N₂.nChords + 1) *
      (c.nreg TLR + 1) ≤ κ' (c.nreg (sw 6)) *
        (rd c bSweep 201 + rd c bSweep 301 + 2 * N₂.nChords + 1) * (c.nreg TLR + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hκ _))
  obtain ⟨c'⟩ := auto h.1 P W X Ok J H N₁ N₂ E c
  grind

/-- **`S0CandSpec` from the initialisation contract.** -/
theorem s0CandSpec_of (hI : InitPartSpec) : S0CandSpec := by
  obtain ⟨initC, κI, hInit⟩ := hI
  obtain ⟨ls, κL, hLs⟩ := lsearchOK_of lsearchSpec
  refine ⟨initC, candQ ls, Aux, fun D => κI D + qK κL,
    auto initSpec_mono,
    fun P W J N₂ c₀ c h hI => aux_iinv h hI, ?_⟩
  intro P W X Ok J H N₁ N₂ E c₀ c L z hA hAux hI hz hzs hz2 hfree hzP hzPp harr hbL hbR hacc hroom
  exact (candQ_spec hLs P W X Ok J H N₁ N₂ E c₀ c L z hA hAux hI hz hzs hz2 hfree hzP hzPp
    harr hbL hbR hacc (le_trans (Nat.add_le_add_left (by grind) _) hroom)).mono (by grind) (by grind)
