module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvTasks3

/-!
# The sweep (WP-D), stage 3: the next key (task K), registers and building blocks

Scratch registers `sw 2480 … 2496` (in `KR`) of the next-key step, and its building blocks:

* `kqIsOne r s`: run `s` iff the register `r` holds `1`;
* `offerQ`: offer the position `(kqSE, kqSH)` to the running minimum `(kqF; kqE, kqH)` (offsets
  compared by `callOff`);
* `storeL x vs`: store the registers `vs` at `x, x + 1, …`;
* `ldStopL`, `ldAuxL`: the loads of a stop record and of the flag of an auxiliary record.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim SweepRam Sweep

@[expose] public section

/-! ## Scratch registers -/

variable {r K : ℕ}

/-- The running minimum: flag, position. -/
def kqF : ℕ := sw 2480
def kqE : ℕ := sw 2481
def kqH : ℕ := sw 2482
/-- The position offered (a stop or the window end). -/
def kqSE : ℕ := sw 2483
def kqSH : ℕ := sw 2484
/-- The comparison bits (`kqO`, `kqO + 1`). -/
def kqO : ℕ := sw 2485
/-- The flags "the best candidate is at the key" and "an anchored stop was skipped". -/
def kqB : ℕ := sw 2487
def kqA : ℕ := sw 2488
/-- The label list under construction: count `kqN`, labels `kqL … kqL + 3`. -/
def kqN : ℕ := sw 2489
def kqL : ℕ := sw 2490
/-- An address and two values. -/
def kqX : ℕ := sw 2494
def kqV : ℕ := sw 2495
def kqY : ℕ := sw 2496

attribute [grind =] kqF kqE kqH kqSE kqSH kqO kqB kqA kqN kqL kqX kqV kqY

/-! ## `kqIsOne` -/

/-- Run `s` iff the register `r` holds `1`. -/
def kqIsOne (r : ℕ) (s : Stmt) : Stmt := .ifLtN K0 r (.ifLtN r K2 s .skip) .skip

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem kqIsOne_irs {s : Stmt} {Q : Config → Prop} (hI : IInv W c₀ c)
    (hK : Consts c) (hs : c.nreg r = 1 → IRS P W c₀ s c K Q) (hq : c.nreg r ≠ 1 → Q c) :
    IRS P W c₀ (kqIsOne r s) c (K + 4) Q := by
  obtain ⟨k0, -, -, -, -, k2, -⟩ := hK
  unfold kqIsOne
  by_cases h1 : c.nreg K0 < c.nreg r
  · by_cases h2 : c.nreg r < c.nreg K2
    · exact auto (IRS.ifT h1 (IRS.ifT h2 (auto hs))).mono
    · exact auto (IRS.ifT h1 (IRS.ifF h2 (IRS.skip (K := 0) hI (auto hq)))).mono
  · exact auto (IRS.ifF h1 (IRS.skip (K := 0) hI (auto hq))).mono

/-! ## Offer to the running minimum -/

/-- Take the offered position. -/
def kqTake : List Instr := [.constN kqF 1, .copyN kqE kqSE, .copyN kqH kqSH]

/-- **Offer `(kqSE, kqSH)` to the running minimum** (taken if there is none, or if its offset is
smaller). -/
def offerQ : Stmt :=
  .ifLtN K0 kqF
    (callOff (sw 2) kqSE kqSH kqE kqH cGW kqO ;; .ifLtN K0 kqO (block kqTake) .skip)
    (block kqTake)

/-- The registers the offer writes. -/
def OffR (r : ℕ) : Prop := r = kqF ∨ r = kqE ∨ r = kqH ∨ r = kqO ∨ r = kqO + 1

attribute [grind =] OffR

/-- The outputs of the offer. -/
def OfferQOut (P : Polygon) (J : Merge.Junction) (c c' : Config) : Prop :=
  c'.nreg kqF = 1 ∧
  ((c.nreg kqF = 1 ∧ c'.nreg kqE = c.nreg kqE ∧ c'.nreg kqH = c.nreg kqH) ∨
    (c'.nreg kqE = c.nreg kqSE ∧ c'.nreg kqH = c.nreg kqSH)) ∧
  P.offK J (c'.nreg kqE) (c'.nreg kqH) ≤ P.offK J (c.nreg kqSE) (c.nreg kqSH) ∧
  (c.nreg kqF = 1 →
    P.offK J (c'.nreg kqE) (c'.nreg kqH) ≤ P.offK J (c.nreg kqE) (c.nreg kqH)) ∧
  EFr OffR c c'

set_option hygiene false

local macro "simp_kqTake" : tactic => `(tactic| (
    simp [kqTake, regB, regI, upd, kqF, kqE, kqH, kqSE, kqSH, sw]))

section
variable (hI : IInv W c₀ c)
include hI

theorem kqTake_irs (hW : 1 ≤ W) :
    IRS P W c₀ (block kqTake) c 3 (fun c' => c'.nreg kqF = 1 ∧ c'.nreg kqE = c.nreg kqSE ∧
      c'.nreg kqH = c.nreg kqSH ∧ EFr OffR c c') := by
  refine (IRS.block kqTake hI ?_).mono le_rfl ?_
  · simp only [kqTake, okB, okI]
    grind
  · rintro c' rfl
    refine ⟨?_, ?_, ?_, ⟨fun r _ hr hra => ?_, ?_, by grind⟩⟩
    · simp_kqTake
    · simp_kqTake
    · simp_kqTake
    · simp only [kqTake, regB, regI]
      grind
    · simp only [kqTake, regB, regI]
      grind

/-- **The offer.** -/
theorem offerQ_irs {J : Merge.Junction} (hK : Consts c)
    (hctx : ChainCtx P W c (sw 2) J.whole) (hgw : c.nreg cGW = gW J)
    (hgn : gW J < J.whole.model.W.n) (hF : c.nreg kqF ≤ 1)
    (ht : c.nreg kqF = 1 → P.PosW J (c.nreg kqE) (c.nreg kqH))
    (hq : P.PosW J (c.nreg kqSE) (c.nreg kqSH)) (hroom : c.nreg ALLOC + 11008 ≤ W) :
    IRS P W c₀ offerQ c 11020 (OfferQOut P J c) := by
  obtain ⟨k0, -⟩ := hK
  unfold offerQ
  by_cases h1 : c.nreg K0 < c.nreg kqF
  · have htP := auto ht
    refine IRS.mono (K := 11015 + 2) (IRS.ifT h1 ?_) (by norm_num) fun _ h => h
    refine IRS.seq (K₂ := 7) (auto callOff_irs hI hctx
      _
      _ hq.1 htP.1 _
      hq.2.1 htP.2.1 hq.2.2 htP.2.2) ?_
    rintro c₁ hI₁ hA₁ hA₁' ⟨b1, -, k₁, ha₁, hm₁⟩
    rw [show ((c.nreg cGW : ℕ)) = (gW J) by grind] at b1
    change BitIs c₁ kqO (P.offK J (c.nreg kqSE) (c.nreg kqSH) <
      P.offK J (c.nreg kqE) (c.nreg kqH)) at b1
    have fr1 : EFr OffR c c₁ := ⟨by grind, ha₁, hm₁⟩
    have keep : agreesOn r c₁ c, r = kqF ∨ r = kqE ∨ r = kqH ∨ r = kqSE ∨ r = kqSH := by
      intro r hr
      have hr' : 242480 ≤ r ∧ r ≤ 242484 := by
        unfold kqF kqE kqH kqSE kqSH sw at hr; omega
      exact auto k₁ r (not_oracle_sw (by omega) (by omega))
    have k01 : c₁.nreg K0 = 0 := by
      rw [auto k₁ K0 (not_oracle_sw (by grind) (by grind))]
      omega
    by_cases h2 : c₁.nreg K0 < c₁.nreg kqO
    · rw [k01] at h2
      have hlt := b1.2.1 (by have := b1.1; omega)
      refine IRS.mono (auto IRS.ifT _ (auto kqTake_irs))
        (by norm_num) ?_
      rintro c' ⟨e1, e2, e3, fr2⟩
      rwd [keep] at e2
      rwd [keep] at e3
      exact ⟨e1, by omega, by grind, by grind,
        fr1.trans fr2⟩
    · rw [k01] at h2
      have hnlt : ¬ P.offK J (c.nreg kqSE) (c.nreg kqSH) < P.offK J (c.nreg kqE) (c.nreg kqH) :=
        fun h => by have := b1.2.2 h; omega
      refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₁ rfl))
        (by norm_num) ?_
      grind [OfferQOut]
  · refine IRS.mono (IRS.ifF h1 (auto kqTake_irs)) (by norm_num) ?_
    grind [OfferQOut]

end

/-! ## Stores -/

/-- Store the registers `vs` at `x, x + 1, …` (raising `x`). -/
def storeL (x : ℕ) : List ℕ → Stmt
  | [] => .skip
  | v :: vs => .instr (.storeN x v) ;; .instr (.addN x x K1) ;; storeL x vs

/-- **The stores.** -/
theorem storeL_irs {x : ℕ} (hx : IScr x) (hx1 : x ≠ K1) :
    ∀ (vs : List ℕ) {c : Config}, IInv W c₀ c → c.nreg K1 = 1 → (∀ v ∈ vs, v ≠ x) →
      c₀.nreg ALLOC ≤ c.nreg x → c.nreg x + vs.length ≤ W →
      IRS P W c₀ (storeL x vs) c (2 * vs.length) fun c' =>
        (∀ i (h : i < vs.length), c'.nmem (c.nreg x + i) = c.nreg (vs[i])) ∧
        (∀ y, (y < c.nreg x ∨ c.nreg x + vs.length ≤ y) → c'.nmem y = c.nmem y) ∧
        keeps c' c [x]
  | [], c, hI, _, _, _, _ => auto IRS.skip
  | v :: vs, c, hI, hK1, hv, hA, hW => by
    simp only [List.length_cons] at hW ⊢
    rw [show 2 * (vs.length + 1) = 1 + (1 + 2 * vs.length) by ring]
    refine IRS.seq (IRS.store hI hA) ?_
    rintro c₁ hI₁ - - rfl
    refine IRS.seq (IRS.instr1 hI₁ ⟨hx, by grind⟩) ?_
    rintro c₂ hI₂ - - rfl
    have hx2 : (upd c.nreg x (c.nreg x + c.nreg K1)) x = c.nreg x + 1 := by
      grind
    refine (auto storeL_irs hx hx1 vs hI₂ (by simp only [regI]; grind)
      _
      (by simp only [regI]; omega)
      (by simp only [regI]; omega)).mono le_rfl ?_
    rintro c' ⟨s1, s2, s3⟩
    simp only [regI, hx2] at s1 s2 s3
    refine ⟨fun i hi => ?_, fun y hy => ?_, fun r hr => ?_⟩
    · rcases i with _ | i
      all_goals grind
    · rwd [s2]
      grind
    · rw [s3 r hr, auto upd_other]

/-! ## Loads -/

/-- Load the position of stop `sP`: `kqX = sB + 5 sP + 1`. -/
def ldStopL : List Instr :=
  [.addN kqX sP sP, .addN kqX kqX kqX, .addN kqX kqX sP, .addN kqX kqX sB, .loadN kqSE kqX,
    .addN kqX kqX K1, .loadN kqSH kqX]

section
variable (hI : IInv W c₀ c)
include hI

theorem ldStop_irs (hK1 : c.nreg K1 = 1)
    (hW : c.nreg sB + 5 * c.nreg sP + 1 ≤ W) :
    IRS P W c₀ (block ldStopL) c 7 (fun c' =>
      c'.nreg kqSE = c.nmem (c.nreg sB + 5 * c.nreg sP) ∧
      c'.nreg kqSH = c.nmem (c.nreg sB + 5 * c.nreg sP + 1) ∧
      keeps c' c [kqX, kqSE, kqSH] ∧ c'.nmem = c.nmem) := by
  simp only [sw, K1, sB, sP, Nat.reduceAdd] at hK1 hW
  refine (IRS.block ldStopL hI ?_).mono le_rfl ?_
  · simp [ldStopL, okB, okI, regI, upd, kqX, kqSE, kqSH, sP, sB, K1, sw, IScr, hK1]
    omega
  · rintro c' rfl
    simp [ldStopL, regB, regI, upd, kqX, kqSE, kqSH, sP, sB, K1, sw, hK1]
    grind

/-- Load the flag of the auxiliary record `sP`: `kqX = aB + 5 sP`. -/
def ldAuxL : List Instr :=
  [.addN kqX sP sP, .addN kqX kqX kqX, .addN kqX kqX sP, .addN kqX kqX aB, .loadN kqV kqX]

theorem ldAux_irs (hW : c.nreg aB + 5 * c.nreg sP ≤ W) :
    IRS P W c₀ (block ldAuxL) c 5 (fun c' =>
      c'.nreg kqX = c.nreg aB + 5 * c.nreg sP ∧
      c'.nreg kqV = c.nmem (c.nreg aB + 5 * c.nreg sP) ∧
      keeps c' c [kqX, kqV] ∧ c'.nmem = c.nmem) := by
  refine (IRS.block ldAuxL hI ?_).mono le_rfl ?_
  · simp [ldAuxL, okB, okI, regI, upd, kqX, kqV, sP, aB, sw, IScr]
    grind
  · rintro c' rfl
    simp [ldAuxL, regB, regI, upd, kqX, kqV, sP, aB, sw]
    grind

end

/-- Advance `kqX` and load `kqV` (resp. `kqY`) from it. -/
theorem ldNext_irs (hr : r = kqV ∨ r = kqY) (hI : IInv W c₀ c) (hK1 : c.nreg K1 = 1)
    (hW : c.nreg kqX + 1 ≤ W) :
    IRS P W c₀ (block [.addN kqX kqX K1, .loadN r kqX]) c 2 (fun c' =>
      c'.nreg kqX = c.nreg kqX + 1 ∧ c'.nreg r = c.nmem (c.nreg kqX + 1) ∧
      keeps c' c [kqX, r] ∧ c'.nmem = c.nmem) := by
  simp only [sw, K1, kqX, Nat.reduceAdd] at hK1 hW
  refine (IRS.block _ hI ?_).mono le_rfl ?_
  · rcases hr with rfl | rfl <;>
    simp [okB, okI, kqX, kqV, kqY, K1, sw, IScr, hK1] <;> omega
  · rintro c' rfl
    rcases hr with rfl | rfl <;>
    · simp [regB, regI, upd, kqX, kqV, kqY, K1, sw, hK1]
      grind
