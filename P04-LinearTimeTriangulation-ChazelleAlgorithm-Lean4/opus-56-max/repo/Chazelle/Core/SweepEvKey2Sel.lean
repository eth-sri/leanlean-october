module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvKey2

/-!
# The sweep (WP-D), stage 3: the next key (task K), the selection of the least candidate

`kqSel`: the running minimum `(kqF; kqE, kqH)` of the three candidates — the best candidate
`(bE, bH)` (if `bF = 1`), the stop `sP` (if `sP < sC`) and the window end `(wE, wH)` (if
`wX = 0`).  `sel_irs`: `SelInv … True True` (the flag says whether a candidate exists; the
minimum is a candidate of least offset).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep

@[expose] public section

variable {e h r i : ℕ} {X : ℕ → Prop}

/-- Register arithmetic of the next-key step. -/
macro "kqr" : tactic => `(tactic| ((try simp only [kqF, kqE, kqH, kqSE, kqSH, kqO, kqB, kqA, kqN, kqL,
  kqX, kqV, kqY, kE, kH, kN, kL, bF, bE, bH, bN, bL, sP, sC, sB, aB, dF, lB, lC, wX, wE, wH, cGW,
  K0, K1, K2, K3, K4, ALLOC, OffR, LblR, KR, sw, ne_eq, not_or]) <;> omega))

/-! ## The program -/

/-- The best candidate. -/
def kqSelB : Stmt :=
  block [.constN kqF 0] ;; kqIsOne bF (block [.constN kqF 1, .copyN kqE bE, .copyN kqH bH])

/-- The next stop. -/
def selS : Stmt := .ifLtN sP sC (block ldStopL ;; offerQ) .skip

/-- The window end. -/
def selW : Stmt := .ifLtN K0 wX .skip (block [.copyN kqSE wE, .copyN kqSH wH] ;; offerQ)

/-- **The selection of the least candidate.** -/
def kqSel : Stmt := kqSelB ;; selS ;; selW

/-- The registers the selection writes. -/
def SelR (r : ℕ) : Prop := OffR r ∨ r = kqSE ∨ r = kqSH ∨ r = kqX

attribute [grind =] SelR

/-- A candidate position. -/
def CandK (_P : Polygon) (_J : Merge.Junction) (c : Config) (e h : ℕ) : Prop :=
  (c.nreg bF = 1 ∧ e = c.nreg bE ∧ h = c.nreg bH) ∨
  (c.nreg sP < c.nreg sC ∧ e = stopE c (c.nreg sP) ∧ h = stopH c (c.nreg sP)) ∨
  (c.nreg wX = 0 ∧ e = c.nreg wE ∧ h = c.nreg wH)

/-- **The invariant of the selection** (stops considered iff `ps`, window end iff `pw`). -/
def SelInv (P : Polygon) (J : Merge.Junction) (c d : Config) (ps pw : Prop) : Prop :=
  EFr SelR c d ∧ d.nreg kqF ≤ 1 ∧
  (d.nreg kqF = 1 ↔ (c.nreg bF = 1 ∨ (ps ∧ c.nreg sP < c.nreg sC) ∨ (pw ∧ c.nreg wX = 0))) ∧
  (d.nreg kqF = 1 → CandK P J c (d.nreg kqE) (d.nreg kqH) ∧
    (c.nreg bF = 1 →
      P.offK J (d.nreg kqE) (d.nreg kqH) ≤ P.offK J (c.nreg bE) (c.nreg bH)) ∧
    (ps → c.nreg sP < c.nreg sC → P.offK J (d.nreg kqE) (d.nreg kqH) ≤
      P.offK J (stopE c (c.nreg sP)) (stopH c (c.nreg sP))) ∧
    (pw → c.nreg wX = 0 →
      P.offK J (d.nreg kqE) (d.nreg kqH) ≤ P.offK J (c.nreg wE) (c.nreg wH)))

/-- The hypotheses on the candidates. -/
def CandHyp (P : Polygon) (J : Merge.Junction) (c : Config) : Prop :=
  (c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH)) ∧
  (c.nreg wX = 0 → P.PosW J (c.nreg wE) (c.nreg wH)) ∧
  (∀ i, i < c.nreg sC → P.PosW J (stopE c i) (stopH c i)) ∧
  c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC

variable {P : Polygon} {W : ℕ} {c₀ c d : Config} {J : Merge.Junction}

theorem candK_posW (hH : CandHyp P J c) (hc : CandK P J c e h) : P.PosW J e h := by
  rcases hc with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · exact hH.1 h1
  · exact hH.2.2.1 _ h1
  · exact hH.2.1 h1

theorem EFr.kkeep {c d : Config} (h : EFr X c d) (hr : ¬ X r)
    (h1 : 240000 ≤ r ∧ r < 250000) : d.nreg r = c.nreg r :=
  auto h.1 r (not_oracle_sw h1.1 h1.2)

/-- The frame of a block. -/
theorem kqEfr_block (l : List Instr) (hX : ∀ i ∈ l, X (dstI i)) (hA : ¬ X ALLOC) :
    EFr X c { c with nreg := regB c.nmem l c.nreg } :=
  ⟨fun r _ hr _ => auto regB_other,
    (regB_other _ _ _ (by grind)).ge, by grind⟩

/-- The stop records below the allocator are kept. -/
theorem kqStop_keep {c d : Config} (h : EFr X c d) (hsB : ¬ X sB)
    (hH : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC) (hi : i < c.nreg sC) :
    d.nmem (d.nreg sB + 5 * i) = stopE c i ∧ d.nmem (d.nreg sB + 5 * i + 1) = stopH c i := by
  rwd [h.kkeep]
  exact ⟨auto h.2.2, auto h.2.2⟩

/-! ## The steps -/

theorem selB_irs (hI : IInv W c₀ c) (hK₀ : Consts c₀) (hW : 1 ≤ W) :
    IRS P W c₀ kqSelB c 8 (fun d => SelInv P J c d False False) := by
  refine IRS.seq (K₂ := 7) (IRS.block [.constN kqF 0] hI
    ⟨⟨by grind, by omega⟩, trivial⟩) ?_
  rintro c₁ hI₁ - - hc₁
  have fr1 : EFr SelR c c₁ := by
    rw [hc₁]; exact auto kqEfr_block _ (by simp [dstI, SelR, OffR])
  have e0 : c₁.nreg kqF = 0 := by rw [hc₁]; simp [regB, regI]
  have eF : c₁.nreg bF = c.nreg bF := auto fr1.kkeep _ (by kqr)
  refine kqIsOne_irs hI₁ (hK₀.fix hI₁) (fun h1 => ?_) fun h1 => ?_
  · refine (IRS.block _ hI₁ (by
      simp only [okB, okI]
      grind)).mono
      le_rfl ?_
    rintro d hd
    have v1 : d.nreg kqF = 1 := by rw [hd]; simp [regB, regI, upd, kqF, kqE, kqH, sw]
    have v2 : d.nreg kqE = c₁.nreg bE := by rw [hd]; simp [regB, regI, upd, kqF, kqE, kqH, bE, sw]
    have v3 : d.nreg kqH = c₁.nreg bH := by
      rw [hd]; simp [regB, regI, upd, kqF, kqE, kqH, bH, sw]
    rw [auto fr1.kkeep _ (by kqr)] at v2; rw [auto fr1.kkeep _ (by kqr)] at v3; refine ⟨fr1.trans (by rw [hd]; exact auto kqEfr_block _ (by simp [dstI, SelR, OffR])), by omega, by omega, by grind [CandK]⟩
  · rw [eF] at h1
    refine ⟨fr1, by omega, ⟨fun h => by omega, fun h => ?_⟩,
      by omega⟩
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h h1
    · exact h.elim
    · exact h.elim

set_option hygiene false

local macro "rintro_d_2" : tactic => `(tactic| (
    rintro d' ⟨o1, o2, o3, o4, fr2⟩
    rw [s1, s2] at o2 o3
    rwd [k1 _ (Or.inl rfl), k1, k1] at o2 o4
    refine ⟨fr.trans (fr1.trans (auto fr2.mono)), by omega,
      by grind, fun _ => ?_⟩
    rcases o2 with ⟨hF', e1, e2⟩ | ⟨e1, e2⟩))

section
variable (hK₀ : Consts c₀) (hH : CandHyp P J c) (hctx : ChainCtx P W d (sw 2) J.whole)
  (hgw : d.nreg cGW = gW J) (hgn : gW J < J.whole.model.W.n) (hId : IInv W c₀ d)
include hK₀ hH hctx hgw hgn hId

theorem selS_irs
    (hS : SelInv P J c d False False) (hroom : d.nreg ALLOC + 11030 ≤ W) :
    IRS P W c₀ selS d 11029 (fun d' => SelInv P J c d' True False) := by
  obtain ⟨fr, hF, hiff, hmin⟩ := hS
  have eSP : d.nreg sP = c.nreg sP := auto fr.kkeep _ (by kqr)
  have eSC : d.nreg sC = c.nreg sC := auto fr.kkeep _ (by kqr)
  unfold selS
  by_cases hs : d.nreg sP < d.nreg sC
  · rw [eSP, eSC] at hs
    obtain ⟨l1, l2⟩ := auto kqStop_keep fr _ hH.2.2.2
    refine IRS.mono (IRS.ifT (by omega) ?_) le_rfl fun _ h => h
    refine IRS.seq (K₂ := 11020) (ldStop_irs hId (hK₀.fix hId).2.1 (by
      rw [eSP, auto fr.kkeep _ (by kqr)]
      have := hH.2.2.2; have := fr.2.1; omega)) ?_
    rintro d₁ hI₁ hA₁ hA₁' ⟨s1, s2, s3⟩
    rw [eSP, l1] at s1; rw [eSP, l2] at s2
    have fr1 : EFr SelR d d₁ := ⟨by grind,
      by omega, by grind⟩
    have k1 : agreesOn r d₁ d, r = kqF ∨ r = kqE ∨ r = kqH := by grind
    refine (auto offerQ_irs hI₁ (hK₀.fix hI₁) (auto hctx.transport _
      _ fr1.2.1) _
      hgn _ (fun h => by grind [candK_posW]) (by rw [s1, s2]; exact hH.2.2.1 _ hs)).mono le_rfl ?_
    rintro_d_2
    · obtain ⟨m1, m2, -⟩ := hmin hF'
      rw [e1, e2]
      refine ⟨m1, m2, fun _ _ => by rwa [← e1, ← e2], fun h => h.elim⟩
    · rw [e1, e2]
      refine ⟨Or.inr (Or.inl ⟨hs, rfl, rfl⟩), fun hb => ?_, fun _ _ => le_rfl, fun h => h.elim⟩
      have hF' := hiff.2 (Or.inl hb)
      rw [← e1, ← e2]
      exact (o4 hF').trans ((hmin hF').2.1 hb)
  · rw [eSP, eSC] at hs
    refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hId rfl))
      (by norm_num) ?_
    grind [SelInv]

theorem selW_irs
    (hS : SelInv P J c d True False) (hroom : d.nreg ALLOC + 11030 ≤ W) :
    IRS P W c₀ selW d 11024 (fun d' => SelInv P J c d' True True) := by
  obtain ⟨fr, hF, hiff, hmin⟩ := hS
  have eWX : d.nreg wX = c.nreg wX := auto fr.kkeep _ (by kqr)
  unfold selW
  by_cases hs : d.nreg K0 < d.nreg wX
  · refine IRS.mono (K := 0 + 2) (IRS.ifT hs (IRS.skip hId rfl)) (by norm_num) ?_
    grind [SelInv]
  · have hw : c.nreg wX = 0 := by rw [(hK₀.fix hId).1] at hs; omega
    refine IRS.mono (IRS.ifF hs ?_) le_rfl fun _ h => h
    refine IRS.seq (K₂ := 11020) (IRS.block [.copyN kqSE wE, .copyN kqSH wH] hId
      ⟨auto iscr_sw', auto iscr_sw', trivial⟩) ?_
    rintro d₁ hI₁ hA₁ hA₁' hd₁
    have fr1 : EFr SelR d d₁ := by
      rw [hd₁]; exact auto kqEfr_block _ (by simp [dstI, SelR])
    have s1 : d₁.nreg kqSE = d.nreg wE := by rw [hd₁]; simp [regB, regI, upd, kqSE, kqSH, wE, sw]
    have s2 : d₁.nreg kqSH = d.nreg wH := by rw [hd₁]; simp [regB, regI, upd, kqSE, kqSH, wH, sw]
    rw [auto fr.kkeep _ (by kqr)] at s1; rw [auto fr.kkeep _ (by kqr)] at s2
    have k1 : agreesOn r d₁ d, r = kqF ∨ r = kqE ∨ r = kqH := fun r hr => by
      rw [hd₁]
      rcases hr with rfl | rfl | rfl <;> simp [regB, regI, upd, kqF, kqE, kqH, kqSE, kqSH, sw]
    refine (auto offerQ_irs hI₁ (hK₀.fix hI₁) (hctx.transport (fr1.kkeep (by unfold SelR; kqr) (by kqr))
      (fr1.2.2) fr1.2.1) (by rw [auto fr1.kkeep _ (by kqr)]; omega)
      hgn _ (fun h => by grind [candK_posW]) (by rw [s1, s2]; exact hH.2.1 hw)).mono le_rfl ?_
    rintro_d_2
    · obtain ⟨m1, m2, m3, -⟩ := hmin hF'
      rw [e1, e2]
      exact ⟨m1, m2, m3, fun _ _ => by rwa [← e1, ← e2]⟩
    · rw [e1, e2]
      have hle : ∀ x : ℝ, d.nreg kqF = 1 → P.offK J (d.nreg kqE) (d.nreg kqH) ≤ x →
          P.offK J (c.nreg wE) (c.nreg wH) ≤ x := fun x hF' hx => by
        rw [← e1, ← e2]; exact (o4 hF').trans hx
      refine ⟨Or.inr (Or.inr ⟨hw, rfl, rfl⟩), fun hb => hle _ (hiff.2 (Or.inl hb)) ((hmin (hiff.2 (Or.inl hb))).2.1 hb), fun _ hs' => hle _ (hiff.2 (Or.inr (Or.inl ⟨trivial, hs'⟩)))
          ((hmin (hiff.2 (Or.inr (Or.inl ⟨trivial, hs'⟩)))).2.2.1 trivial hs'), fun _ _ => le_rfl⟩
