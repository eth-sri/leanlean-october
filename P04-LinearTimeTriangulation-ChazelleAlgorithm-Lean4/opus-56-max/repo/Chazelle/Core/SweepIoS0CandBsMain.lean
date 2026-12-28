module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandBsProg

/-!
# The sweep RAM (WP-D), answers: the binary search in the event log, the proof

**`lsearchSpec : LSearchSpec`** with the program `lsearchS` (`SweepIoS0CandBsProg`), cost
`11106 (TLR + 1)`.  Invariant of the loop (`LInv`): the answer `i ≤ E`, every record `< i`
satisfies the predicate, no record `j < E` with `i + 2^k ≤ j + 1` does; each step halves the
power (`lsBody_irs`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam

@[expose] public section

variable {r k : ℕ} {d d' : Config}

/-- The predicate of the search, read off the configuration `c` at the start. -/
def lsP (P : Polygon) (J : Merge.Junction) (c : Config) (j : ℕ) : Prop :=
  lsPr P J c.nmem (c.nreg 240300) (c.nreg 240040) ⟨c.nreg 244020, c.nreg 244021⟩ j

/-- **The invariant of the search loop.** -/
structure LInv (P : Polygon) (J : Merge.Junction) (c d : Config) : Prop where
  fr : ∀ r, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC → d.nreg r = c.nreg r
  hA : c.nreg ALLOC ≤ d.nreg ALLOC
  hm : ∀ a, a < c.nreg ALLOC → d.nmem a = c.nmem a
  hk : d.nreg 244001 ≤ c.nreg 240601
  hi : d.nreg 244000 ≤ c.nreg 240301
  hlo : ∀ j, j < d.nreg 244000 → lsP P J c j
  hhi : ∀ j, d.nreg 244000 + 2 ^ d.nreg 244001 ≤ j + 1 → j < c.nreg 240301 → ¬ lsP P J c j

theorem lb_false_of_lset (h : ¬ LSet r) : LB r = false := by
  grind

theorem fix_keep {P : Polygon} {J : Merge.Junction} {c : Config} (h : LInv P J c d)
    (h1 : 240000 ≤ r) (h2 : r < 244000 ∨ (244019 < r ∧ r < 250000)) : d.nreg r = c.nreg r :=
  auto h.fr r (by rw [auto band_sw]; decide)

section

variable {P : Polygon} {W : ℕ} {J : Merge.Junction} {c₀ c : Config}

/-- A straight-line block of the search as a run step. -/
theorem irs_blk {s : Stmt} (hI : IInv W c₀ d) (ex : Exec P W s d d' k)
    (f : agreesOn r d' d, LB r = false) (rr : d'.rreg = d.rreg) (m : d'.nmem = d.nmem)
    (rm : d'.rmem = d.rmem) (o : d'.output = d.output) : IRS P W c₀ s d k (fun x => x = d') :=
  auto IRS.ofExec hI ex le_rfl _ rr _ rm o
    _ _ rfl

set_option maxHeartbeats 16000000 in
/-- **One step of the search.** -/
theorem lsBody_irs (hctx : ChainCtx P W c 240002 J.whole)
    (htab : ∀ j, j < c.nreg 240601 → c.nmem (c.nreg 240600 + j) = 2 ^ j)
    (hTB : c.nreg 240600 + c.nreg 240601 ≤ c.nreg ALLOC)
    (hAL : c.nreg 240300 + 7 * c.nreg 240301 ≤ c.nreg ALLOC)
    (hG : c.nreg 240040 < J.whole.model.W.n)
    (hrec : ∀ j, j < c.nreg 240301 → P.PosW J (c.nmem (c.nreg 240300 + 7 * j))
      (c.nmem (c.nreg 240300 + 7 * j + 1)))
    (hx : P.PosW J (c.nreg 244020) (c.nreg 244021))
    (hdc : ∀ i j, i ≤ j → j < c.nreg 240301 → lsP P J c j → lsP P J c i)
    (k0 : c.nreg 240610 = 0) (k1 : c.nreg 240611 = 1) (hI : IInv W c₀ d)
    (hL : LInv P J c d) (hpos : d.nreg 240610 < d.nreg 244001)
    (hroom : d.nreg ALLOC + 11100 ≤ W) :
    IRS P W c₀ lsBody d 11100 (fun d' => LInv P J c d' ∧ d'.nreg 244001 < d.nreg 244001) := by
  have d0 := (fix_keep hL (by norm_num) (by norm_num)).trans k0
  have dK1 := (fix_keep hL (by norm_num) (by norm_num)).trans k1
  have dE : d.nreg 240301 = c.nreg 240301 := auto fix_keep
  have dAL : d.nreg 240300 = c.nreg 240300 := auto fix_keep
  have dxH : d.nreg 244021 = c.nreg 244021 := auto fix_keep
  have hKK : 0 < d.nreg 244001 := by omega
  have hAd := hL.hA
  have hkTL := hL.hk
  -- 1. `k := k - 1`, the power, the room
  obtain ⟨d1, k₁, e1, hk1, a01, a03, a16, a00, f1, rr1, m1, rm1, o1⟩ := auto lsB1_exec (P := P) d hI.hw rfl rfl (auto fix_keep)
  rw [show d.nmem (c.nreg 240600 + (d.nreg 244001 - 1)) = 2 ^ (d.nreg 244001 - 1) by
      grind [LInv.hm]] at a03
  have h2 : 2 ^ d.nreg 244001 = 2 * 2 ^ (d.nreg 244001 - 1) := by
    grind
  have F1 : agreesOn r d1 d, ¬ LSet r := by grind
  refine (IRS.seq (auto irs_blk) (K₂ := 11021 + 2) fun d1' hI1 _ _ h1 => ?_).mono (by omega)
    fun _ h => h
  subst d1'
  have A1 := auto f1 ALLOC
  by_cases hlt : d1.nreg 244016 < d1.nreg 244003
  · -- no room: no record `j < E` above
    refine IRS.ifT hlt (IRS.skip hI1 ⟨⟨fun r hr1 hr2 hr3 => (F1 r hr2).trans (auto hL.fr r),
      by omega, fun a ha => by rw [m1]; exact hL.hm a ha, by omega, by rw [a00]; exact hL.hi,
      by grind [LInv.hlo], fun j hj hjE => ?_⟩, by omega⟩)
    exfalso
    rw [a16, a03] at hlt
    rw [a00, a01] at hj
    omega
  refine IRS.ifF hlt ?_
  -- 2. the test
  rw [a16, a03] at hlt
  have hle : d.nreg 244000 + 2 ^ (d.nreg 244001 - 1) ≤ c.nreg 240301 := by
    have := hL.hi; omega
  have hp1 : 1 ≤ 2 ^ (d.nreg 244001 - 1) := Nat.one_le_two_pow
  obtain ⟨d2, k₂, e2, hk2, b04, b12, b13, b00, b01, f2, rr2, m2, rm2, o2⟩ := auto lsB2_exec (P := P) d1
    hI1.hw
    (AL := c.nreg 240300)
  have F2 : agreesOn r d2 d, ¬ LSet r := fun r hr =>
    (f2 r (lb_false_of_lset hr)).trans (F1 r hr)
  refine (IRS.seq (auto irs_blk) (K₂ := 11008 + (1 + 2)) fun d2' hI2 _ _ h2' => ?_).mono (by omega)
    fun _ h => h
  subst d2'
  have A2 : d2.nreg ALLOC = d.nreg ALLOC := by rwd [f2, A1]
  -- the record and its key
  set j0 := d.nreg 244000 + 2 ^ (d.nreg 244001 - 1) - 1 with hj0
  have hj0E : j0 < c.nreg 240301 := by omega
  have hmem : sameBelow (c.nreg ALLOC) d1.nmem c.nmem := fun a ha => by
    rw [m1]; exact hL.hm a ha
  rwd [hmem] at b12
  rwd [hmem] at b13
  obtain ⟨hpe⟩ := hrec j0 hj0E
  obtain ⟨hxe⟩ := hx
  have g20 : d2.nreg 244020 = c.nreg 244020 := by rwd [F2 _ (by unfold LSet sw; omega), fix_keep]
  have g21 : d2.nreg 244021 = c.nreg 244021 := by rw [F2 _ (by unfold LSet sw; omega), dxH]
  have g40 : d2.nreg 240040 = c.nreg 240040 := by rwd [F2 _ (by unfold LSet sw; omega), fix_keep]
  refine IRS.seq (auto callOff_irs hI2 (auto hctx.transport (by rwd [F2 _ (by unfold LSet sw; omega), fix_keep]))) fun d3 hI3 _ _ h3 => ?_
  obtain ⟨bit, -, fr3, A3⟩ := h3
  have F3 : agreesOn r d3 d, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC :=
    fun r hr1 hr2 hr3 => (fr3 r hr1 (by unfold LSet sw at hr2; omega)
      (by unfold LSet sw at hr2; omega) hr3).trans (F2 r hr2)
  have hbit : d3.nreg 244014 = 1 ↔ lsP P J c j0 := by
    rw [bit.2, b12, b13, g20, g21, g40]; rfl
  have hb1' := bit.1
  have e10 : d3.nreg 240610 = 0 := by
    rw [auto F3 _ _ (by unfold LSet sw; omega), d0]
  have e01 : d3.nreg 244001 = d.nreg 244001 - 1 := by
    rwd [fr3,
      b01, a01]
  have e00 : d3.nreg 244000 = d.nreg 244000 := by
    rwd [fr3, b00]
  have e04 : d3.nreg 244004 = d.nreg 244000 + 2 ^ (d.nreg 244001 - 1) := by
    rwd [fr3, b04]
  have hmem3 : sameBelow (c.nreg ALLOC) d3.nmem c.nmem := by grind
  by_cases hlt3 : d3.nreg 240610 < d3.nreg 244014
  · -- accept
    refine IRS.ifT hlt3 ?_
    have hlt := hlt3
    rw [e10] at hlt
    obtain ⟨d4, k₄, e4, hk4, c00, c01, f4, rr4, m4, rm4, o4⟩ := lsB3_exec (P := P) d3 hI3.hw
    refine (auto irs_blk).mono (by omega) fun x hx' => ?_
    subst x
    refine ⟨⟨fun r hr1 hr2 hr3 => (((fun r hr => f4 r (lb_false_of_lset hr)) r hr2).trans (auto F3 r)).trans (auto hL.fr r),
      by rw [auto f4 ALLOC]; omega, fun a ha => by grind,
      by omega, by omega, fun j hj => ?_, fun j hj hjE => ?_⟩, by omega⟩
    · rw [show d4.nreg 244000 = d.nreg 244000 + 2 ^ (d.nreg 244001 - 1) by omega] at hj
      by_cases hji : j < d.nreg 244000
      · exact hL.hlo j hji
      · exact auto hdc j j0
    grind [LInv.hhi]
  · -- reject
    refine IRS.ifF hlt3 ?_
    have hge' := hlt3
    rw [e10] at hge'
    have hnpr : ¬ lsP P J c j0 := by grind
    refine IRS.skip hI3 ⟨⟨fun r hr1 hr2 hr3 => (auto F3 r).trans (auto hL.fr r),
      by omega, hmem3, by omega, by omega, by grind [LInv.hlo], fun j hj hjE hpr => ?_⟩, by omega⟩
    rw [e00, e01] at hj
    exact hnpr (auto hdc j0 j)

end

/-- **The binary search in the log meets its contract.** -/
theorem lsearchSpec : LSearchSpec := by
  refine ⟨lsearchS, 11106, ?_⟩
  intro P W J c₀ c hI hC hctx htab hTB hET hAL hG hrec hx hdc hroom
  obtain ⟨k0, k1, -⟩ := hC.fix hI
  replace k0 : c.nreg 240610 = 0 := k0
  replace k1 : c.nreg 240611 = 1 := k1
  replace hctx : ChainCtx P W c 240002 J.whole := hctx
  replace htab : ∀ j, j < c.nreg 240601 → c.nmem (c.nreg 240600 + j) = 2 ^ j := htab
  replace hTB : c.nreg 240600 + c.nreg 240601 ≤ c.nreg ALLOC := hTB
  replace hET : c.nreg 240301 < 2 ^ c.nreg 240601 := hET
  replace hAL : c.nreg 240300 + 7 * c.nreg 240301 ≤ c.nreg ALLOC := hAL
  replace hG : c.nreg 240040 < J.whole.model.W.n := hG
  replace hrec : ∀ j, j < c.nreg 240301 → P.PosW J (c.nmem (c.nreg 240300 + 7 * j))
      (c.nmem (c.nreg 240300 + 7 * j + 1)) := hrec
  replace hx : P.PosW J (c.nreg 244020) (c.nreg 244021) := hx
  replace hdc : ∀ i j, i ≤ j → j < c.nreg 240301 → lsP P J c j → lsP P J c i := hdc
  replace hroom : c.nreg ALLOC + 11106 * (c.nreg 240601 + 1) ≤ W := hroom
  show IRS P W c₀ lsearchS c (11106 * (c.nreg 240601 + 1)) fun c' =>
    c'.nreg 244000 ≤ c.nreg 240301 ∧ (∀ j, j < c'.nreg 244000 → lsP P J c j) ∧
      (∀ j, c'.nreg 244000 ≤ j → j < c.nreg 240301 → ¬ lsP P J c j) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem
  obtain ⟨c1, k₁, e1, hk1, i00, i01, f1, rr1, m1, rm1, o1⟩ := lsInit_exec (P := P) c hI.hw
  refine (IRS.seq (auto irs_blk) (K₂ := (11100 + 2) * c.nreg 240601 + 2) fun c1' hI1 _ _ h1 => ?_).mono
    (by omega) fun _ h => h
  subst c1'
  have F1 : agreesOn r c1 c, ¬ LSet r := by grind
  have A1 : c1.nreg ALLOC = c.nreg ALLOC := by grind
  have hw := auto IRS.while
    (LInv P J c) (fun d => d.nreg 244001) 11100
    _
    (fun d hId hd hlt hr => auto lsBody_irs)
    hI1 ⟨by grind, by omega, by grind,
      by omega, by omega, by omega, by grind⟩
  rw [i01] at hw
  refine hw.mono le_rfl fun d ⟨hd, hn⟩ => ?_
  have h10 := (fix_keep hd (by norm_num) (by norm_num)).trans k0
  refine ⟨hd.hi, hd.hlo, fun j hj hjE => hd.hhi j (by grind) hjE, hd.fr, hd.hA,
    hd.hm⟩
