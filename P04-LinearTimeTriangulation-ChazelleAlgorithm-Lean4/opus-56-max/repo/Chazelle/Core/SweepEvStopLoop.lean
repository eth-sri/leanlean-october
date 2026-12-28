module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopTasks2
public import Chazelle.Core.SweepEvStopTasks
public import Chazelle.Core.SweepEvStopL

/-!
# The sweep (WP-D), stage 2: the loop over the stop origins and the assembly of `StopTask`

`stopTask_of (hO : OrgTask) (hS : SortTask) : StopTask`: the model descriptor of `C₂`
(`md2Init`), the raw array (`11 (4 K₂ + 8)` words, `gRB`, `gRC := 0`), the per-origin step for the
codes `(0, 0, b)`, `(2, 0, b)` and `(1, k, b)` (`k < K₂`, `b ≤ 1`), the sort, and `StopOut` from
`stopsOK_of'` and `stop_complete`.  Loop registers `sw 4200 …`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {J : Merge.Junction} {N N₂ : NF} {m m' Ko : ℕ → ℕ} {RB i r u kd b kv u' K L x : ℕ}
  {M1 c' c'' c₁ : Config} {D D' : ℕ → ℕ → ℕ → Prop} {o : Stmt}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Registers of the loop -/

def slK : ℕ := sw 4200
def slN : ℕ := sw 4201
def slV : ℕ := sw 4202

attribute [grind =] slK slN slV

/-- `n` increments of the allocator. -/
def slInc : ℕ → Stmt
  | 0 => .skip
  | n + 1 => .instr (.addN ALLOC ALLOC K1) ;; slInc n

theorem slInc_irs (hK : Consts c₀) : ∀ (n : ℕ) {c : Config}, IInv W c₀ c →
    c.nreg ALLOC + n ≤ W →
    IRS P W c₀ (slInc n) c n fun c' => c'.nreg ALLOC = c.nreg ALLOC + n ∧
      keeps c' c [ALLOC] ∧ c'.nmem = c.nmem
  | 0, c, hI, _ => auto IRS.skip
  | n + 1, c, hI, hroom => by
    have k1 := (hK.fix hI).2.1
    refine (IRS.seq (K₂ := n) (show IRS P W c₀ (.instr (.addN ALLOC ALLOC K1)) c 1 (fun c' =>
        c' = { c with nreg := upd c.nreg ALLOC (c.nreg ALLOC + c.nreg K1) }) by
        refine IRS.ofExec hI (auto Exec.addN hI.hw ALLOC ALLOC K1) le_rfl (fun r _ hr => ?_) rfl (by grind) rfl rfl
          (by grind) (by grind) rfl
        dsimp only; rw [auto upd_other]) ?_).mono (by omega) fun _ h => h
    rintro c₁ hI₁ - - rfl
    have hA : ({ c with nreg := upd c.nreg ALLOC (c.nreg ALLOC + c.nreg K1) }).nreg ALLOC =
        c.nreg ALLOC + 1 := by grind
    refine (auto slInc_irs hK n).mono le_rfl ?_
    grind


/-- The raw records only read their eleven words. -/
theorem slRawV_congr
    (h : ∀ j, j < 11 → m' (RB + 11 * i + j) = m (RB + 11 * i + j)) (hv : RawV P J N m RB i) :
    RawV P J N m' RB i := by
  have e1 : rawRec m' RB i = rawRec m RB i := by
    unfold rawRec
    rw [show RB + 11 * i = RB + 11 * i + 0 by ring, auto h 0, auto h 1,
      auto h 3, auto h 4, auto h 5]
  grind [rawAux, RawV, rawDc]

/-- **The invariant of the origin loop** (`M1` the configuration after `md2Init`, the raw array
at `A0 = M1.ALLOC`, `u` codes done, the set `D` of done codes). -/
structure SlpInv (P : Polygon) (J : Merge.Junction) (N₂ : NF) (c M1 : Config) (u : ℕ)
    (D : ℕ → ℕ → ℕ → Prop) (c' : Config) : Prop where
  rb : c'.nreg gRB = M1.nreg ALLOC
  room : M1.nreg ALLOC + 11 * (4 * N₂.nChords + 8) ≤ c'.nreg ALLOC
  cnt : c'.nreg gRC ≤ 2 * u
  valid : ∀ i, i < c'.nreg gRC → RawV P J N₂ c'.nmem (M1.nreg ALLOC) i
  compl : ∀ kind k b, D kind k b → OrgD P J N₂ kind k b → ∀ (p : ℕ) (t : ℝ),
    J.whole.model.W.SideAttach (J.stopSet P.sheared N₂ kind k b) p t →
    (Lst J : ℝ) ≤ J.oW (p + t) → ∃ i, i < c'.nreg gRC ∧
      (rawRec c'.nmem (M1.nreg ALLOC) i).1 = p ∧
      rPar P J (rawRec c'.nmem (M1.nreg ALLOC) i) = t ∧
      rSet P J N₂ (rawRec c'.nmem (M1.nreg ALLOC) i) = J.stopSet P.sheared N₂ kind k b
  memM : ∀ a, a < M1.nreg ALLOC → c'.nmem a = M1.nmem a
  regM : c'.nreg gMD2 = M1.nreg gMD2 ∧ c'.nreg gCD2 = M1.nreg gCD2
  regs : ∀ r, bandOf r ∉ oracleBands → ¬ S2R r → r ≠ ALLOC → c'.nreg r = c.nreg r

theorem slpOrgR_S2R (h : SOrgR r) : S2R r := by
  grind

/-- The model context of `C₂` along the invariant. -/
theorem SlpInv.ctx {c : Config}
 (hS : SlpInv P J N₂ c M1 u D c')
    (hctx : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) M1)
    (hIM : IInv W c₀ M1) (hI' : IInv W c₀ c') :
    MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c' := by
  refine hctx.transport (fun r hr => ?_) (hS.memM) (by have := hS.room; omega)
  rcases_hr
  · exact hS.regM.1
  · exact hS.regM.2
  · exact (hI'.hin _ (by grind)).trans (hIM.hin _ (by grind)).symm
  · exact (hI'.hin _ (by grind)).trans
      (hIM.hin _ (by grind)).symm
  · exact (hI'.hin _ (by grind)).trans
      (hIM.hin _ (by grind)).symm

/-- **One per-origin step** keeps the invariant and adds its code. -/
theorem slOrg_step
    (hS : SlpInv P J N₂ c M1 u D c') (hu : u + 1 ≤ 2 * N₂.nChords + 4)
    (hO : OrgOut P J N₂ (c'.nreg oKd) (c'.nreg oKk) (c'.nreg oB) c' c'') :
    SlpInv P J N₂ c M1 (u + 1)
      (fun kind k b => D kind k b ∨ (kind = c'.nreg oKd ∧ k = c'.nreg oKk ∧ b = c'.nreg oB)) c'' ∧
      (agreesOn r c'' c', bandOf r ∉ oracleBands → ¬ SOrgR r → r ≠ ALLOC) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hO
  have hcnt := hS.cnt
  rw [hS.rb] at o3 o4 o5
  have keepOld : ∀ i, i < c'.nreg gRC → ∀ j, j < 11 →
      c''.nmem (M1.nreg ALLOC + 11 * i + j) = c'.nmem (M1.nreg ALLOC + 11 * i + j) :=
    fun i hi j hj => auto o5 _ (by have := hS.room; omega)
  have hR : agreesOn r c'' c', 240000 ≤ r → r < 250000 → ¬ SOrgR r := fun r h1 h2 h3 =>
    auto o7 r (not_oracle_sw h1 h2)
  have rB : c''.nreg gRB = c'.nreg gRB := by grind
  have rM : c''.nreg gMD2 = c'.nreg gMD2 := by grind
  refine ⟨⟨by grind [SlpInv.rb], by have := hS.room; omega, by omega,
    fun i hi => ?_, fun kind k b hD hOD p t hA hL => ?_, fun a ha => ?_,
    ⟨by grind [SlpInv.regM], by rw [show c''.nreg gCD2 = c'.nreg gCD2 by grind, hS.regM.2]⟩, fun r h0 h1 h2 => ?_⟩, o7⟩
  · by_cases hi' : i < c'.nreg gRC
    · exact slRawV_congr (keepOld i hi') (hS.valid i hi')
    grind
  · rcases hD with hD | ⟨rfl, rfl, rfl⟩
    · obtain ⟨i, hi, e1⟩ := hS.compl kind k b hD hOD p t hA hL
      have hrr : rawRec c''.nmem (M1.nreg ALLOC) i = rawRec c'.nmem (M1.nreg ALLOC) i := by
        unfold rawRec
        rw [show M1.nreg ALLOC + 11 * i = M1.nreg ALLOC + 11 * i + 0 by ring,
          auto keepOld i hi 0, auto keepOld i hi 1,
          auto keepOld i hi 3, auto keepOld i hi 4, auto keepOld i hi 5]
      grind
    · obtain ⟨i⟩ := o4 hOD p t hA hL
      grind
  · rw [auto o5 a (by have := hS.room; omega), hS.memM a ha]
  grind [slpOrgR_S2R, SlpInv.regs]

/-- The invariant survives changes of the code and loop registers `sw 4010 … sw 4999`. -/
theorem SlpInv.regChange {c : Config}
 (h : SlpInv P J N₂ c M1 u D c')
    (hr : agreesOn r c'' c', ¬ (sw 4010 ≤ r ∧ r < sw 5000))
    (hm : c''.nmem = c'.nmem) : SlpInv P J N₂ c M1 u D c'' := by
  have eB : c''.nreg gRB = c'.nreg gRB := by grind
  refine ⟨by grind [rb], by rw [show c''.nreg ALLOC = c'.nreg ALLOC by grind]; exact h.room, by rw [show c''.nreg gRC = c'.nreg gRC by grind]; exact h.cnt,
    by grind [valid],
    fun kind k b hD hOD p t hA hL => ?_, fun a ha => by rw [hm]; exact h.memM a ha,
    by grind [regM], fun r h0 h1 h2 => ?_⟩
  all_goals grind [regs, compl]

/-- Set the code registers and run the per-origin step. -/
def slCode (o : Stmt) (kd : ℕ) (ins : Instr) (b : ℕ) : Stmt :=
  block [.constN oKd kd, ins, .constN oB b] ;; o

set_option hygiene false

local macro "rwd_auto" : tactic => `(tactic| (
    rwd [auto h2 _ (not_oracle_sw (by grind) (by grind)),
      v4]))

set_option maxHeartbeats 4000000 in
theorem slCode_irs
    {ins : Instr}
    (hctx : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) M1)
    (hO : ∀ c', IInv W c₀ c' → MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c' →
      c'.nreg oKd ≤ 2 → c'.nreg oB ≤ 1 → (c'.nreg oKd = 1 → c'.nreg oKk < N₂.nChords) →
      c₀.nreg ALLOC ≤ c'.nreg gRB →
      c'.nreg gRB + 11 * (c'.nreg gRC + 2) ≤ c'.nreg ALLOC → c'.nreg ALLOC + Ko (c'.nreg oKd) ≤ W →
      IRS P W c₀ o c' (Ko (c'.nreg oKd)) (OrgOut P J N₂ (c'.nreg oKd) (c'.nreg oKk) (c'.nreg oB) c'))
    (hA0 : Consts c₀) (hIM : IInv W c₀ M1) (hI : IInv W c₀ c) (hS : SlpInv P J N₂ c₁ M1 u D c)
    (hins : (ins = .constN oKk 0 ∧ kv = 0) ∨ (ins = .copyN oKk slK ∧ kv = c.nreg slK))
    (hkd : kd ≤ 2) (hb : b ≤ 1) (hk : kd = 1 → kv < N₂.nChords)
    (hu : u + 1 ≤ 2 * N₂.nChords + 4) (hroom : c.nreg ALLOC + (3 + Ko kd) ≤ W) :
    IRS P W c₀ (slCode o kd ins b) c (3 + Ko kd) (fun c' => SlpInv P J N₂ c₁ M1 (u + 1)
      (fun kind k b' => D kind k b' ∨ (kind = kd ∧ k = kv ∧ b' = b)) c' ∧
      c'.nreg slK = c.nreg slK ∧ c'.nreg slN = c.nreg slN ∧ c'.nreg slV = c.nreg slV) := by
  refine (IRS.seq (K₂ := Ko kd) (IRS.block _ hI (by
      rcases hins with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact by grind [okB, okI]
      · exact by grind [okB, okI])) ?_).mono (by simp) fun _ h => h
  rintro c₂ hI₂ - - hc2
  have vals : c₂.nreg oKd = kd ∧ c₂.nreg oKk = kv ∧ c₂.nreg oB = b ∧
      keeps c₂ c [oKd, oKk, oB] ∧ c₂.nmem = c.nmem := by
    subst hc2
    rcases hins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp only [regB, regI, oKd, oKk, oB, slK, sw, Nat.reduceAdd]
      grind
  obtain ⟨v1, v2, v3, v4, v5⟩ := vals
  have hS2 : SlpInv P J N₂ c₁ M1 u D c₂ := by grind [SlpInv.regChange]
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by grind
  refine (auto hO c₂ hI₂ (auto hS2.ctx) _ _
      _ (by rw [hS2.rb]; exact hIM.hA)
      (by rw [hS2.rb]; have := hS2.room; have := hS2.cnt; omega)).mono (by grind) ?_
  intro c' hc'
  obtain ⟨h1, h2⟩ := auto slOrg_step
  rw [v1, v2, v3] at h1
  refine ⟨h1, ?_, ?_, ?_⟩
  · rwd_auto
  · rwd_auto
  · rwd_auto


/-- The allocation of the raw array: `44` words per round, `slV` rounds. -/
def slAlloc : Stmt := .whileLtN slK slV (slInc 44 ;; block [.addN slK slK K1])

theorem slAlloc_irs (hK : Consts c₀) (hI : IInv W c₀ c) (h0 : c.nreg slK = 0)
    (hroom : c.nreg ALLOC + (47 * c.nreg slV + 2) ≤ W) :
    IRS P W c₀ slAlloc c (47 * c.nreg slV + 2) (fun c' =>
      c'.nreg ALLOC = c.nreg ALLOC + 44 * c.nreg slV ∧ c'.nreg slK = c.nreg slV ∧
      keeps c' c [slK, ALLOC] ∧ c'.nmem = c.nmem) := by
  set V := c.nreg slV
  refine (IRS.while (Kb := 45) (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 44 * c'.nreg slK ∧
      c'.nreg slK ≤ V ∧ keeps c' c [slK, ALLOC] ∧ c'.nmem = c.nmem)
      (fun c' => V - c'.nreg slK) ?_ ?_ hI (by grind)
      (by omega)).mono (by omega) ?_
  · grind
  · rintro c' hI' ⟨a1⟩ ht hroom'
    rw [show c'.nreg slV = V by grind] at ht
    refine IRS.seq (K₂ := 1) (auto slInc_irs hK 44) ?_
    rintro c₁ hI₁ - - ⟨b1⟩
    have k1 := (hK.fix hI₁).2.1
    refine (IRS.block [.addN slK slK K1] hI₁ (by grind [okB, okI])).mono le_rfl ?_
    rintro c'' rfl
    have v : ∀ r, r ≠ slK → regB c₁.nmem [.addN slK slK K1] c₁.nreg r = c₁.nreg r := by
      intro_r_2
    have vk : regB c₁.nmem [.addN slK slK K1] c₁.nreg slK = c'.nreg slK + 1 := by
      simp only [regB, regI, upd_same, k1, show c₁.nreg slK = c'.nreg slK by grind]
    grind
  grind


/-- The codes done after the shared and top codes and the wall codes of the chords `< k₀`. -/
def slD (k₀ kind k b : ℕ) : Prop := b ≤ 1 ∧ (((kind = 0 ∨ kind = 2) ∧ k = 0) ∨ (kind = 1 ∧ k < k₀))

attribute [grind =] slD

theorem SlpInv.monoD {c : Config}
 (h : SlpInv P J N₂ c M1 u D c')
    (hD : ∀ kind k b, D' kind k b → D kind k b) (hu : u ≤ u') : SlpInv P J N₂ c M1 u' D' c' :=
  ⟨h.rb, h.room, by have := h.cnt; omega, h.valid,
    fun kind k b hd => h.compl kind k b (by grind), h.memM, h.regM, h.regs⟩

/-- The loop over the chords of `N₂` (both directions). -/
def slKLoop (o : Stmt) : Stmt :=
  .whileLtN slK slN (slCode o 1 (.copyN oKk slK) 0 ;;
    slCode o 1 (.copyN oKk slK) 1 ;; block [.addN slK slK K1])

theorem slKLoop_irs
    (hctx : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) M1)
    (hO : ∀ c', IInv W c₀ c' → MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c' →
      c'.nreg oKd ≤ 2 → c'.nreg oB ≤ 1 → (c'.nreg oKd = 1 → c'.nreg oKk < N₂.nChords) →
      c₀.nreg ALLOC ≤ c'.nreg gRB →
      c'.nreg gRB + 11 * (c'.nreg gRC + 2) ≤ c'.nreg ALLOC → c'.nreg ALLOC + Ko (c'.nreg oKd) ≤ W →
      IRS P W c₀ o c' (Ko (c'.nreg oKd)) (OrgOut P J N₂ (c'.nreg oKd) (c'.nreg oKk) (c'.nreg oB) c'))
    (hK : Consts c₀) (hIM : IInv W c₀ M1) (hI : IInv W c₀ c)
    (hS : SlpInv P J N₂ c₁ M1 4 (slD 0) c) (h0 : c.nreg slK = 0) (hN : c.nreg slN = N₂.nChords)
    (hroom : c.nreg ALLOC + ((7 + 2 * Ko 1 + 2) * N₂.nChords + 2) ≤ W) :
    IRS P W c₀ (slKLoop o) c ((7 + 2 * Ko 1 + 2) * N₂.nChords + 2) (fun c' =>
      SlpInv P J N₂ c₁ M1 (4 + 2 * N₂.nChords) (slD N₂.nChords) c') := by
  refine (IRS.while (Kb := 7 + 2 * Ko 1) (fun c' => SlpInv P J N₂ c₁ M1 (4 + 2 * c'.nreg slK)
      (slD (c'.nreg slK)) c' ∧ c'.nreg slN = N₂.nChords ∧ c'.nreg slK ≤ N₂.nChords)
      (fun c' => N₂.nChords - c'.nreg slK) ?_ ?_ hI ⟨by rw [h0]; omega, hN, by omega⟩
      (by grind)).mono (by grind) ?_
  · omega
  · rintro c' hI' ⟨hS', hN', hk'⟩ ht hroom'
    rw [hN'] at ht
    set k := c'.nreg slK with hk_def
    refine (IRS.seq (K₂ := 4 + Ko 1) (auto slCode_irs hctx hO hK hIM hI' hS'
      _ _ _ fun _ => ht) ?_).mono
      (by omega) fun _ h => h
    rintro c₂ hI₂ - hA₂' ⟨hS₂, k2, n2, -⟩
    refine (IRS.seq (K₂ := 1) (auto slCode_irs hctx hO hK hIM hI₂ hS₂
      (Or.inr ⟨rfl, rfl⟩)) ?_).mono (by omega) fun _ h => h
    rintro c₃ hI₃ - - ⟨hS₃, k3, n3, -⟩
    have k1 := (hK.fix hI₃).2.1
    refine (IRS.block [.addN slK slK K1] hI₃ (by grind [okB, okI])).mono le_rfl ?_
    rintro c'' rfl
    have v : ∀ r, r ≠ slK → regB c₃.nmem [.addN slK slK K1] c₃.nreg r = c₃.nreg r := by
      intro_r_2
    have vk : regB c₃.nmem [.addN slK slK K1] c₃.nreg slK = k + 1 := by
      simp only [regB, regI, upd_same, k1, k3, k2, hk_def]
    have hS₄ := hS₃.regChange (c'' := { c₃ with nreg := regB c₃.nmem [.addN slK slK K1] c₃.nreg })
      (fun r hr => v r fun h => hr (by subst h; unfold slK sw; omega)) rfl
    grind [SlpInv.monoD]
  grind


theorem slp_clog_le (hL : L = Nat.clog 2 K) (hx : x ≤ 16 * K) :
    Nat.clog 2 x ≤ L + 4 := by
  have h1 : K ≤ 2 ^ L := by rw [hL]; exact auto Nat.le_pow_clog _ K
  exact (auto Nat.clog_le_of_le_pow)

theorem slp_cost (κo κs K₁ K₂ F T L : ℕ) (hL : L = Nat.clog 2 (K₁ + K₂ + 1)) (hT : T ≤ L + 3) :
    25 + (5 + ((47 * (K₂ + 2) + 2) + (1 + ((3 + κo * (K₁ + K₂ + 1) * (F + T + 1)) +
      ((3 + κo * (K₁ + K₂ + 1) * (F + T + 1)) + ((3 + κo * (K₁ + K₂ + 1) * (F + T + 1)) +
      ((3 + κo * (K₁ + K₂ + 1) * (F + T + 1)) + (((7 + 2 * (κo * 1 * (F + T + 1)) + 2) * K₂ + 2) +
      κs * (4 * K₂ + 8 + 1) * (Nat.clog 2 (4 * K₂ + 8 + 1) + 1))))))))) ≤
    (24 * κo + 45 * κs + 400) * (K₁ + K₂ + 1) * (F + L + 1) := by
  have hc : Nat.clog 2 (4 * K₂ + 8 + 1) ≤ L + 4 := auto slp_clog_le
  set Kc := K₁ + K₂ + 1 with hKc
  set Y := F + L + 1 with hY
  have e1 : κo * Kc * (F + T + 1) ≤ κo * Kc * (4 * Y) := auto Nat.mul_le_mul_left
  have e3 : κs * (4 * K₂ + 8 + 1) * (Nat.clog 2 (4 * K₂ + 8 + 1) + 1) ≤ κs * (9 * Kc) * (5 * Y) := by
    apply Nat.mul_le_mul (by grind) (by omega)
  grind


/-- The setup of the raw array. -/
def slSetup : List Instr :=
  [.copyN gRB ALLOC, .constN gRC 0, .loadN slN (sw 4), .addN slV slN K2, .constN slK 0]

/-- **Stage 2**: the model descriptor of `C₂`, the raw array, the codes, the sort. -/
def slpStopP (o srt : Stmt) : Stmt :=
  md2Init ;; block slSetup ;; slAlloc ;; block [.constN slK 0] ;;
    slCode o 0 (.constN oKk 0) 0 ;; slCode o 0 (.constN oKk 0) 1 ;;
    slCode o 2 (.constN oKk 0) 0 ;; slCode o 2 (.constN oKk 0) 1 ;;
    slKLoop o ;; srt

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **`StopTask` from the per-origin step and the sort.** -/
theorem stopTask_of (hO : OrgTask) (hS : SortTask) : StopTask := by
  obtain ⟨org, κo, hOrg⟩ := hO
  obtain ⟨srt, κs, hSrt⟩ := hS
  refine ⟨fun sh => slpStopP (org sh) srt, fun D => 24 * κo D + 45 * κs + 400, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI hroom
  set Kc := N₁.nChords + N₂.nChords + 1 with hKc
  set XX := F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1 with hXX
  set Ko : ℕ → ℕ := fun kd => κo (c₀.nreg (sw 6)) * (if kd = 1 then 1 else Kc) * XX with hKo
  have hOc : ∀ c', IInv W c₀ c' → MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) c' →
      c'.nreg oKd ≤ 2 → c'.nreg oB ≤ 1 → (c'.nreg oKd = 1 → c'.nreg oKk < N₂.nChords) →
      c₀.nreg ALLOC ≤ c'.nreg gRB →
      c'.nreg gRB + 11 * (c'.nreg gRC + 2) ≤ c'.nreg ALLOC → c'.nreg ALLOC + Ko (c'.nreg oKd) ≤ W →
      IRS P W c₀ (org sh) c' (Ko (c'.nreg oKd))
        (OrgOut P J N₂ (c'.nreg oKd) (c'.nreg oKk) (c'.nreg oB) c') :=
    by grind
  have hK := E.hK
  have hcost := slp_cost (κo (c₀.nreg (sw 6))) κs N₁.nChords N₂.nChords (F (c₀.nreg (sw 5)))
    (c₀.nreg TLR) _ rfl E.hTLR
  set K₂ := N₂.nChords with hK₂d
  set R9 := κs * (4 * K₂ + 8 + 1) * (Nat.clog 2 (4 * K₂ + 8 + 1) + 1) with hR9
  set R8 := ((7 + 2 * Ko 1 + 2) * K₂ + 2) + R9 with hR8
  set R7 := (3 + Ko 2) + R8 with hR7
  set R6 := (3 + Ko 2) + R7 with hR6
  set R5 := (3 + Ko 0) + R6 with hR5
  set R4 := (3 + Ko 0) + R5 with hR4
  set R3 := 1 + R4 with hR3
  set R2 := (47 * (K₂ + 2) + 2) + R3 with hR2
  set R1 := 5 + R2 with hR1
  have hKo0 : Ko 0 = κo (c₀.nreg (sw 6)) * Kc * XX := by grind
  have hKo2 : Ko 2 = κo (c₀.nreg (sw 6)) * Kc * XX := by grind
  have hT : 25 + R1 ≤ (24 * κo (c₀.nreg (sw 6)) + 45 * κs + 400) * Kc *
      (F (c₀.nreg (sw 5)) + Nat.clog 2 Kc + 1) := by
    grind
  have hroom' : c.nreg ALLOC + (25 + R1) ≤ W := by
    grind
  refine (IRS.seq (md2Init_irs E hI (by omega)) ?_).mono hT fun _ h => h
  have hRge : 47 * (K₂ + 2) + 8 ≤ R1 := by grind
  rintro c₁ hI₁ hA₁ hA₁' ⟨hctx₁, r1, a1, m1⟩
  -- the setup
  have hK2m : c₁.nmem (c₁.nreg (sw 4)) = K₂ := (show NFWithin c₁.nmem (c₁.nreg (sw 4)) (c₀.nreg ALLOC) N₂ by
      rw [auto hI₁.hin]
      exact E.hNW₂.transport hI₁.hm).holds.1
  have k2c := (hK.fix hI₁).2.2.2.2.2.1
  refine IRS.seq (IRS.block _ hI₁ (by
      simp only [slSetup, okB, okI, regI, gRB, gRC, slN, slV, slK, K2, ALLOC, sw, Nat.reduceAdd]
        at hK2m k2c ⊢
      grind)) ?_
  rintro M1 hIM hAMa hAMb hM1
  have vals : M1.nreg gRB = c₁.nreg ALLOC ∧ M1.nreg gRC = 0 ∧ M1.nreg slN = K₂ ∧
      M1.nreg slV = K₂ + 2 ∧ M1.nreg slK = 0 ∧
      keeps M1 c₁ [gRB, gRC, slN, slV, slK] ∧
      M1.nmem = c₁.nmem := by
    subst hM1
    simp only [slSetup, gRB, gRC, slN, slV, slK, K2, ALLOC, sw, Nat.reduceAdd] at hK2m k2c ⊢
    simp only [regB, regI, upd, Nat.reduceEqDiff, ite_true, ite_false, hK2m, k2c]
    grind
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := vals
  have hAM : M1.nreg ALLOC = c₁.nreg ALLOC := auto v6
  have hctxM : MCtx P W J.right N₂ (c₀.nreg TBR) gMD2 gCD2 (sw 4) M1 := by
    refine hctx₁.transport (fun r hr => ?_) (by grind) (by omega)
    grind
  -- the raw array
  refine IRS.seq (K₂ := R3) (slAlloc_irs hK hIM v5 (by grind)) ?_ |>.mono
    (by grind) fun _ h => h
  rintro c₃ hI₃ hA3a hA3b ⟨a3, k3, r3, m3⟩
  refine IRS.seq (IRS.block [.constN slK 0] hI₃
    ⟨⟨iscr_sw (by unfold slK sw; omega) (by unfold slK sw; omega), Nat.zero_le _⟩, trivial⟩) ?_
  rintro c₄ hI₄ hA4a hA4b hc4
  have v4' : keeps c₄ c₃ [slK] := fun r hr => by
    rw [hc4]; simp only [regB, regI]; grind
  have k4 : c₄.nreg slK = 0 := by rw [hc4]; simp only [regB, regI, upd_same]
  have m4 : c₄.nmem = c₃.nmem := by grind
  have r4 : keeps c₄ M1 [slK, ALLOC] := fun r h1 h2 => by
    grind
  have hA4 : c₄.nreg ALLOC = M1.nreg ALLOC + 44 * (K₂ + 2) := by
    rwd [v4', a3, v4]
  have hS4 : SlpInv P J N₂ c M1 0 (fun _ _ _ => False) c₄ := by
    refine ⟨by rw [r4 _ (by unfold gRB slK sw; omega) (by unfold gRB ALLOC sw; omega), v1, hAM],
      by grind, by rw [r4 _ (by unfold gRC slK sw; omega) (by unfold gRC ALLOC sw; omega),
      v2], fun i hi => ?_, fun _ _ _ h => h.elim, fun a _ => by grind,
      ⟨r4 _ (by unfold gMD2 slK sw; omega) (by unfold gMD2 ALLOC sw; omega),
        r4 _ (by unfold gCD2 slK sw; omega) (by unfold gCD2 ALLOC sw; omega)⟩,
      fun r h0 h1 h2 => ?_⟩
    · rw [auto r4 _ _ (by unfold gRC ALLOC sw; omega), v2] at hi; omega
    · have hS2R : ∀ x, sw 3000 ≤ x → x < sw 6000 → S2R x := fun x a b => auto Or.inr
      rw [r4 r (fun h => h1 (hS2R _ (by subst h; unfold slK sw; omega) (by subst h; unfold slK sw; omega))) h2,
        v6 r (fun h => h1 (hS2R _ (by subst h; unfold gRB sw; omega) (by subst h; unfold gRB sw; omega)))
          (fun h => h1 (hS2R _ (by subst h; unfold gRC sw; omega) (by subst h; unfold gRC sw; omega)))
          (fun h => h1 (hS2R _ (by subst h; unfold slN sw; omega) (by subst h; unfold slN sw; omega)))
          (fun h => h1 (hS2R _ (by subst h; unfold slV sw; omega) (by subst h; unfold slV sw; omega)))
          fun h => h1 (hS2R _ (by subst h; unfold slK sw; omega) (by subst h; unfold slK sw; omega))]
      exact r1 r (fun h => h1 (by
        unfold MD2W gMD2 gCD2 gTP gTV at h
        rcases h with rfl | rfl | rfl | rfl <;> exact hS2R _ (by grind) (by grind))) h2
  have hN4 : c₄.nreg slN = K₂ := by
    rw [v4' _ (by unfold slN slK sw; omega), r3 _ (by unfold slN slK sw; omega)
      (by unfold slN ALLOC sw; omega), v3]
  -- the shared and top codes
  refine IRS.seq (K₂ := R5) (slCode_irs (kd := 0) (b := 0) hctxM hOc hK hIM hI₄ hS4
    (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega)) ?_
  rintro c₅ hI₅ hA5a hA5b ⟨hS5, k5, n5, -⟩
  refine IRS.seq (K₂ := R6) (slCode_irs (kd := 0) (b := 1) hctxM hOc hK hIM hI₅ hS5
    (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega)) ?_
  rintro c₆ hI₆ hA6a hA6b ⟨hS6, k6, n6, -⟩
  refine IRS.seq (K₂ := R7) (slCode_irs (kd := 2) (b := 0) hctxM hOc hK hIM hI₆ hS6
    (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega)) ?_
  rintro c₇ hI₇ hA7a hA7b ⟨hS7, k7, n7, -⟩
  refine IRS.seq (K₂ := R8) (slCode_irs (kd := 2) (b := 1) hctxM hOc hK hIM hI₇ hS7
    (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega)) ?_
  rintro c₈ hI₈ hA8a hA8b ⟨hS8, k8, n8, -⟩
  refine IRS.seq (slKLoop_irs hctxM hOc hK hIM hI₈ (by
      refine hS8.monoD ?_ le_rfl
      rintro kind k b ⟨hb, ⟨h0k, rfl⟩ | ⟨-, hk⟩⟩
      · rcases h0k with rfl | rfl <;> omega <;>
          simp
      omega)
    (by omega) (by omega) (by
      grind)) ?_
  rintro c₉ hI₉ hA₉ hA₉' hS9
  -- the sort
  have hcnt9 : c₉.nreg gRC ≤ 4 * K₂ + 8 := by have := hS9.cnt; omega
  have hsc : κs * (c₉.nreg gRC + 1) * (Nat.clog 2 (c₉.nreg gRC + 1) + 1) ≤ R9 := by
    rw [hR9]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by have := Nat.clog_mono_right 2 (show c₉.nreg gRC + 1 ≤ 4 * K₂ + 8 + 1 by omega); omega)
  refine (hSrt sh Bs F X Ok P W c₀ c₉ J N₁ N₂ E hI₉ (fun i hi => ?_)
    (by rw [hS9.rb]; grind) (by omega)).mono hsc ?_
  · obtain ⟨hok, hpw, -⟩ := hS9.valid i hi
    rw [hS9.rb]
    exact ⟨hpw, hok.2.2.2.2.1⟩
  rintro c' ⟨O, hO1, hO2, hO3, hO4, hO5, hO6, hO7, hO8, hO9, hO10, hO11, hO12⟩
  rw [hS9.rb] at hO2 hO3 hO5 hO6
  have hget : ∀ i hi f,
      (O.map f).getD i (0, 0, 0, 0, 0) = f (O[i]'hi) := fun i hi f => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hMc : sameBelow (c.nreg ALLOC) M1.nmem c.nmem := fun a ha => by
    rw [v7, m1 a ha]
  refine ⟨O.map (rawRec c₉.nmem (M1.nreg ALLOC)), O.map (rawAux c₉.nmem (M1.nreg ALLOC)), by simp [hO4], by simp, hO5, hO6, ?_, ?_, ?_,
    by simpa using by
           have h2 := Finset.card_le_card fun x hx =>
               Finset.mem_range.2 (hO1 x (List.mem_toFinset.1 hx))
           rw [List.toFinset_card_of_nodup (hO2.imp fun {a b} h hab => by
               subst hab; unfold KLt at h; grind), Finset.card_range] at h2
           omega, by omega, by simpa using hO8, by omega, by simpa using hO10,
    fun a ha => ?_, fun r h0 h1 h2 => ?_⟩
  · -- the stops
    refine stopsOK_of'
      E.hP E.hNF₂ (fun x hx => (hS9.valid x (List.mem_range.1 hx)).1) ?_
      (fun y hy => List.mem_range.2 (hO1 y hy)) hO2
      fun x hx => by
        obtain ⟨j, hj, hk⟩ := hO3 x (List.mem_range.1 hx)
        exact ⟨j, hj, hk⟩
    intro e he hsc p t hA hL
    obtain ⟨kind, k, b, hst, hfree, rfl⟩ := stop_complete E.hNF₂ hsc
    obtain ⟨hk2, hb1, hk1, htop⟩ := hst
    by_cases h1 : kind = 1
    · subst h1
      obtain ⟨i, hi, e1, e2, e3⟩ := hS9.compl 1 k b ⟨hb1, auto Or.inr⟩
        ⟨⟨hk2, hb1, hk1, htop⟩, hfree⟩ p t hA hL
      exact ⟨i, List.mem_range.2 hi, e1, e2, e3⟩
    · have hso : J.stOrig P.sheared N₂ kind 0 b = J.stOrig P.sheared N₂ kind k b := by
        simp [Merge.Junction.stOrig, h1]
      have hss : J.stopSet P.sheared N₂ kind 0 b = J.stopSet P.sheared N₂ kind k b := by
        simp [Merge.Junction.stopSet, h1]
      obtain ⟨i, hi, e1, e2, e3⟩ := auto hS9.compl kind 0 b
        ⟨hb1, by omega⟩
        ⟨⟨hk2, hb1, by omega, htop⟩, by grind⟩ p t
      exact ⟨i, List.mem_range.2 hi, e1, e2, by grind⟩
  · -- the word facts
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hok, hpw, -⟩ := (fun i hi => hS9.valid i (hO1 i hi)) i hi
    obtain ⟨⟨hk2, hb1, hk1, -⟩, -⟩ := hok
    grind
  · -- the auxiliary data
    intro i hi
    simp only [List.length_map] at hi
    rw [hget i hi, hget i hi]
    exact ((fun i hi => hS9.valid i (hO1 i hi)) _ (List.getElem_mem hi)).2.2
  · rwd [hO11, hS9.memM, hMc a ha]
  · rw [hO12 r h0 (fun h => h1 ?_) h2, auto hS9.regs r]
    unfold S2R
    rcases_h_3
    · omega
    · omega
    · right; right; unfold sw at *; omega
    · right; right; unfold sw at *; omega
