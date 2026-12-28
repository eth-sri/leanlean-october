module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreDrvCopy

/-!
# WP-E, part 8: the restoration driver — the region loop

`regS sF` visits the regions `r = 0 … R - 1` of the current normal form; for every region with
more than `D` exit chords (the length of its chord list, `Gran.deg_region`) it calls the splitting
step `sF` (`FindOK`) and appends the returned chord triple to the list at `LB`.  By completeness
of `sF` (the full augmented maps have degree `≤ D`) every such region receives a chord.

`reg_exec`: after the loop the list at `LB` is `oldL N ++ newL.map Prod.snd`, where `newL` pairs
the high regions (in increasing order) with their chords, each sound (`FoundOK`).
-/

namespace Chazelle.Core.Restore

open Machine Machine.Stmt Programs
open Chazelle.Chain (regionsIn)

@[expose] public section

variable {P : Polygon} {m m' : ℕ → ℕ} {D W d A : ℕ} {M : Model} {c₀ c : Config}
  {newL : List (ℕ × (ℕ × ℕ × ℕ))}

/-- The chord triples of a normal form, in order. -/
def oldL (N : NF) : List (ℕ × ℕ × ℕ) := N.chords.map fun x => (x.h, x.lp, x.rp)

/-- The degree of region `r` as stored. -/
def degOf (N : NF) (r : ℕ) : ℕ := (N.region r).chords.length

/-- The regions below `r` with more than `D` exit chords. -/
def highList (N : NF) (D r : ℕ) : List ℕ := (List.range r).filter fun r' => D < degOf N r'

theorem highList_succ (N : NF) (D r : ℕ) :
    highList N D (r + 1) = highList N D r ++ (if D < degOf N r then [r] else []) := by
  unfold highList
  rw [List.range_succ, List.filter_append]
  grind

theorem highList_length_le (N : NF) (D r : ℕ) : (highList N D r).length ≤ r := by
  grind [highList]

/-- A chord triple found for region `r`: attached, at a vertex height, admissible, splitting the
region well. -/
def FoundOK (M : Model) (Q : Polygon) (N : NF) (reg : ℕ → Set Point) (r : ℕ)
    (t : ℕ × ℕ × ℕ) : Prop :=
  (recOf t).Attached M Q ∧ t.1 < Q.n ∧ (recOf t).toSet M Q ∈ M.Adm ∧
    SplitsWell M (N.F M Q) (reg r) ((recOf t).toSet M Q)

/-- The memory context has a local capacity. -/
abbrev CapLocal (X : MemCtx) : Prop := X.CapLocal

/-- The cost of one call of the splitting step. -/
def costF (κf F G Hc : ℕ → ℕ) (dcap γ : ℕ) : ℕ :=
  κf dcap * F γ * G γ * (Hc γ + Nat.clog 2 γ + 1)

/-- The fixed data of the region loop. -/
structure RegEnv where
  P : Polygon
  W : ℕ
  M : Model
  N : NF
  reg : ℕ → Set Point
  A₀ : ℕ
  m₀ : ℕ → ℕ
  LB : ℕ
  H : ℕ
  MD : ℕ
  D : ℕ
  γ : ℕ
  ctx : ℕ
  dcap : ℕ
  sF : Stmt
  κf : ℕ → ℕ
  F : ℕ → ℕ
  G : ℕ → ℕ
  Hc : ℕ → ℕ
  X : MemCtx
  Ok : Polygon → Model → Prop

namespace RegEnv

variable (E : RegEnv)

/-- The number of chords. -/
def K : ℕ := E.N.nChords

/-- The number of regions. -/
def R : ℕ := E.N.nRegions

/-- The chord family. -/
def S : Set (Set Point) := E.N.F E.M E.P.sheared

/-- The body bound of the region loop. -/
def Bf : ℕ := costF E.κf E.F E.G E.Hc E.dcap E.γ + 20

end RegEnv

/-- **Host regularity of a descriptor** survives a change of the memory at or above the bound of
a well-formed descriptor (G10/G11). -/
theorem hregKeep {E : ℕ}
    (hwf : ModelDescWF P E m D) (hMD : ModelDescAt m D P.sheared M)
    (h : m D = 0 → ∀ H C, ChainDescAt m (D + 1) P.sheared H C → HostRegular P.sheared.n H)
    (he : sameBelow E m' m) :
    m' D = 0 → ∀ H C, ChainDescAt m' (D + 1) P.sheared H C → HostRegular P.sheared.n H := by
  intro_h0
  · obtain_hEb_2
    have := NFLoc.hostAt_unique (by rw [← show m' (D + 1) = m (D + 1) by grind]; exact hC.1) (Gran.hostAt_agree' hC₀.1 hEb he)
    grind
  omega

/-- A chain descriptor's polygon stays simple when the memory changes above its bound. -/
theorem simpKeep {E : ℕ}
    (hwf : ModelDescWF P E m D) (hMD : ModelDescAt m D P.sheared M)
    (h : m D = 0 → ∀ H C, ChainDescAt m (D + 1) P.sheared H C → C.P.Simple)
    (he : sameBelow E m' m) :
    m' D = 0 → ∀ H C, ChainDescAt m' (D + 1) P.sheared H C → C.P.Simple := by
  intro_h0
  · obtain_hEb_2
    have hPP : C.P = C₀.P := by rw [hC.2.1, hC₀.2.1, show H = H₀ from NFLoc.hostAt_unique (by rw [← show m' (D + 1) = m (D + 1) by grind]; exact hC.1) (Gran.hostAt_agree' hC₀.1 hEb he)]
    grind
  omega

/-- The facts about the region-loop data and the configuration `c₀` at the start of the loop. -/
structure RegGood (E : RegEnv) (c₀ : Config) : Prop where
  hF : FindOK E.sF E.κf E.F E.G E.Hc E.X E.Ok oracleBands
  hG : E.P.GoodEnv
  hWh : hostWords E.P.n ≤ E.W
  hX : E.X.holds E.P E.m₀ E.ctx E.A₀
  hcap : ∀ m : ℕ → ℕ, (∀ a, a < E.A₀ → m a = E.m₀ a) → E.γ ≤ E.X.cap E.P m E.ctx
  hA₀ : E.A₀ ≤ E.LB
  hwf : ModelDescWF E.P E.A₀ E.m₀ E.MD
  hMD : ModelDescAt E.m₀ E.MD E.P.sheared E.M
  hreg : E.m₀ E.MD = 0 → ∀ H C, ChainDescAt E.m₀ (E.MD + 1) E.P.sheared H C →
    HostRegular E.P.sheared.n H
  hsimp : E.m₀ E.MD = 0 → ∀ H C, ChainDescAt E.m₀ (E.MD + 1) E.P.sheared H C → C.P.Simple
  hGM : E.M.GoodModel
  hOk : E.Ok E.P E.M
  hfull : E.M.FullDegLe E.P.sheared E.D
  hNW : NFWithin c₀.nmem E.H E.LB E.N
  hNF : E.M.IsNF E.P.sheared E.N
  hregs : E.M.NFRegs E.P.sheared E.N E.reg
  hdeg : E.M.DegLe E.S E.dcap
  hsg : E.M.Semigranular E.S E.γ
  hlow : ∀ a, a < E.A₀ → c₀.nmem a = E.m₀ a
  wb : WordsBounded E.W c₀
  r00 : c₀.nreg 80000 = E.MD
  r03 : c₀.nreg 80003 = E.D
  r04 : c₀.nreg 80004 = E.γ
  r06 : c₀.nreg 80006 = E.ctx
  r12 : c₀.nreg 80012 = E.H
  r14 : c₀.nreg 80014 = E.R
  r19 : c₀.nreg 80019 = E.dcap
  r20 : c₀.nreg 80020 = 1
  r23 : c₀.nreg 80023 = 5
  r24 : c₀.nreg 80024 = 0
  r40 : c₀.nreg 80040 = 0
  r41 : c₀.nreg 80041 = c₀.nmem (E.H + 5) + 2
  r18 : c₀.nreg 80018 = E.K
  r43 : c₀.nreg 80043 = E.LB + 3 * E.K
  alloc : E.LB + 3 * (E.K + E.R) ≤ c₀.nreg ALLOC
  list : ChordListAt c₀.nmem E.LB (oldL E.N)
  room : c₀.nreg ALLOC + (E.Bf + 2) * E.R + 2 ≤ E.W

/-- The region-loop invariant. -/
structure RegI (E : RegEnv) (c₀ : Config) (newL : List (ℕ × (ℕ × ℕ × ℕ))) (c : Config) :
    Prop where
  wb : WordsBounded E.W c
  r_le : c.nreg 80040 ≤ E.R
  ptr : c.nreg 80041 = c₀.nmem (E.H + 5) + 2 + 5 * c.nreg 80040
  hfst : newL.map Prod.fst = highList E.N E.D (c.nreg 80040)
  hgood : ∀ p ∈ newL, FoundOK E.M E.P.sheared E.N E.reg p.1 p.2
  cnt : c.nreg 80018 = E.K + newL.length
  dst : c.nreg 80043 = E.LB + 3 * (E.K + newL.length)
  list : ChordListAt c.nmem E.LB (oldL E.N ++ newL.map Prod.snd)
  low : ∀ a, a < E.LB → c.nmem a = c₀.nmem a
  regs : ∀ q, 80000 ≤ q → q < 81000 → q ≠ 80040 → q ≠ 80041 → q ≠ 80042 → q ≠ 80018 →
    q ≠ 80043 → c.nreg q = c₀.nreg q
  alloc : c₀.nreg ALLOC ≤ c.nreg ALLOC
  room : c.nreg ALLOC + (E.Bf + 2) * (E.R - c.nreg 80040) ≤ c₀.nreg ALLOC + (E.Bf + 2) * E.R

/-! ## Straight-line pieces -/

theorem load42_exec (c : Config) (hw : WordsBounded W c) :
    runsEq P W (block [.loadN 80042 80041]) c 1 c',
      c'.nreg 80042 = c.nmem (c.nreg 80041) ∧ keeps c' c [80042] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  grind

theorem argS_exec (c : Config) (hw : WordsBounded W c) :
    runsEq P W argS c 7 c', c'.nreg 81000 = c.nreg 80000 ∧ c'.nreg 81001 = c.nreg 80012 ∧
      c'.nreg 81002 = c.nreg 80040 ∧ c'.nreg 81003 = c.nreg 80004 ∧
      c'.nreg 81004 = c.nreg 80006 ∧ c'.nreg 81005 = c.nreg 80019 ∧
      c'.nreg 81006 = c.nreg 80003 ∧
      (agreesOn r c' c, (r < 81000 ∨ 81007 ≤ r)) ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  grind

theorem appS_exec (c : Config) (hw : WordsBounded W c)
    (h43 : c.nreg 80043 = d) (h20 : c.nreg 80020 = 1) (hd : d + 3 ≤ W)
    (hn : c.nreg 80018 + 1 ≤ W) :
    runsEq P W appS c 7 c', c'.nreg 80043 = d + 3 ∧
      c'.nreg 80018 = c.nreg 80018 + 1 ∧
      c'.nmem = upd (upd (upd c.nmem d (c.nreg 81008)) (d + 1) (c.nreg 81009)) (d + 2)
        (c.nreg 81010) ∧
      keeps c' c [80043, 80018] ∧
      sameRest c' c := by
  exec_block
  all_goals grind

theorem tail_exec (c : Config) (hw : WordsBounded W c)
    (h1 : c.nreg 80041 + c.nreg 80023 ≤ W) (h2 : c.nreg 80040 + c.nreg 80020 ≤ W) :
    runsEq P W (block [.addN 80041 80041 80023, .addN 80040 80040 80020]) c 2 c',
      c'.nreg 80041 = c.nreg 80041 + c.nreg 80023 ∧
      c'.nreg 80040 = c.nreg 80040 + c.nreg 80020 ∧
      keeps c' c [80041, 80040] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

/-! ## The call of the splitting step -/

/-- The memory of the loop agrees with the initial memory below `A₀`. -/
theorem RegI.agree {E : RegEnv}
    (hE : RegGood E c₀) (hI : RegI E c₀ newL c) : ∀ a, a < E.A₀ → c.nmem a = E.m₀ a :=
  fun a ha => (hI.low a (lt_of_lt_of_le ha hE.hA₀)).trans (hE.hlow a ha)

theorem RegI.nfWithin {E : RegEnv}
    (hE : RegGood E c₀) (hI : RegI E c₀ newL c) (hA : E.LB ≤ A) :
    NFWithin c.nmem E.H A E.N :=
  (hE.hNW.transport hI.low).mono hA

theorem RegGood.lb_le {E : RegEnv} (hE : RegGood E c₀) :
    E.LB ≤ c₀.nreg ALLOC := by have := hE.alloc; omega

/-- The degree word of region `r`. -/
theorem RegI.deg_word {E : RegEnv}
    (hE : RegGood E c₀) (hI : RegI E c₀ newL c) (hr : c.nreg 80040 < E.R) :
    c.nmem (c.nreg 80041) = degOf E.N (c.nreg 80040) := by
  have hareas := Gran.nf_areas (hI.nfWithin hE le_rfl)
  have h5 : c.nmem (E.H + 5) = c₀.nmem (E.H + 5) := auto hI.low
  have hreg := ((hI.nfWithin hE le_rfl).nfAt.2.2.2.2.2.2.2.1 (c.nreg 80040) hr).2.1
  grind [ptr, degOf]

set_option maxHeartbeats 4000000 in
/-- **One call of the splitting step** on a region with more than `D` exit chords: a sound chord
is appended to the list. -/
theorem call_step {E : RegEnv} (hE : RegGood E c₀)
 (hI : RegI E c₀ newL c)
    (hr : c.nreg 80040 < E.R) (hhigh : E.D < degOf E.N (c.nreg 80040)) :
    ∃ c' k t, Exec E.P E.W (callS E.sF) c c' k ∧ k ≤ costF E.κf E.F E.G E.Hc E.dcap E.γ + 16 ∧
      RF dBands E.A₀ c c' k ∧ WordsBounded E.W c' ∧
      FoundOK E.M E.P.sheared E.N E.reg (c.nreg 80040) t ∧
      c'.nreg 80018 = c.nreg 80018 + 1 ∧ c'.nreg 80043 = c.nreg 80043 + 3 ∧
      ChordListAt c'.nmem E.LB (oldL E.N ++ newL.map Prod.snd ++ [t]) ∧
      sameBelow E.LB c'.nmem c.nmem ∧
      (agreesOn q c' c, 80000 ≤ q → q < 81000 → q ≠ 80018 → q ≠ 80043) := by
  obtain ⟨hF, hG, hWh, hX, hcap, hA₀, hwf, hMD, hreg, hsimp, hGM, hOk, hfull, hNW, hNF, hregs, hdeg, hsg,
    hlow, wb₀, r00, r03, r04, r06, r12, r14, r19, r20, r23, r24, r40, r41, r18, r43, halloc,
    hlist₀, hroom₀⟩ := hE
  have hE' : RegGood E c₀ := ⟨hF, hG, hWh, hX, hcap, hA₀, hwf, hMD, hreg, hsimp, hGM, hOk, hfull, hNW, hNF,
    hregs, hdeg, hsg, hlow, wb₀, r00, r03, r04, r06, r12, r14, r19, r20, r23, r24, r40, r41, r18,
    r43, halloc, hlist₀, hroom₀⟩
  set r := c.nreg 80040 with hrdef
  have reg8 := hI.regs
  have c04 : c.nreg 80004 = E.γ := by
    grind
  have c12 : c.nreg 80012 = E.H := by
    grind
  have c19 : c.nreg 80019 = E.dcap := by
    grind
  have hagree := hI.agree hE'
  have hA0c : E.A₀ ≤ c.nreg ALLOC := by have := hI.alloc; omega
  have hLBc : E.LB ≤ c.nreg ALLOC := by have := hI.alloc; omega
  -- arguments
  obtain ⟨c₁, k₁, e₁, hk₁, a0, a1, a2, a3, a4, a5, a6, R₁, rr₁, m₁, rm₁, o₁⟩ :=
    argS_exec (P := E.P) c hI.wb
  have_A₁
  have hag₁ : ∀ a, a < E.A₀ → c₁.nmem a = E.m₀ a := by grind
  obtain ⟨hMD₁, hwf₁⟩ := auto Gran.desc_agree'
  have hNW₁ : NFWithin c₁.nmem E.H (c₁.nreg ALLOC) E.N := by
    grind [RegI.nfWithin]
  have hR : E.R = E.N.nRegions := rfl
  -- the precondition of the splitting step
  have pre : E.P.GoodEnv ∧ hostWords E.P.n ≤ E.W ∧
      E.X.holds E.P c₁.nmem (c₁.nreg 81004) (c₁.nreg ALLOC) ∧
      c₁.nreg 81003 ≤ E.X.cap E.P c₁.nmem (c₁.nreg 81004) ∧
      ModelDescWF E.P (c₁.nreg ALLOC) c₁.nmem (c₁.nreg 81000) ∧
      (c₁.nmem (c₁.nreg 81000) = 0 → ∀ H C, ChainDescAt c₁.nmem (c₁.nreg 81000 + 1) E.P.sheared H C →
        HostRegular E.P.sheared.n H) ∧
      (c₁.nmem (c₁.nreg 81000) = 0 → ∀ H C, ChainDescAt c₁.nmem (c₁.nreg 81000 + 1) E.P.sheared H C →
        C.P.Simple) ∧
      ∃ M N, ModelDescAt c₁.nmem (c₁.nreg 81000) E.P.sheared M ∧ M.GoodModel ∧ E.Ok E.P M ∧
        NFWithin c₁.nmem (c₁.nreg 81001) (c₁.nreg ALLOC) N ∧ M.IsNF E.P.sheared N ∧
        M.DegLe (N.F M E.P.sheared) (c₁.nreg 81005) ∧
        M.Semigranular (N.F M E.P.sheared) (c₁.nreg 81003) ∧ c₁.nreg 81002 < N.nRegions := by
    rw [a0, a1, a2, a3, a4, a5, show c.nreg 80000 = E.MD by
        grind, c12, c04, show c.nreg 80006 = E.ctx by
        grind, c19]
    refine ⟨hG, hWh, ?_, hcap _ hag₁, auto hwf₁.mono,
      hregKeep hwf hMD hreg hag₁, simpKeep hwf hMD hsimp hag₁, E.M, E.N, hMD₁, hGM,
      hOk, hNW₁, hNF, hdeg, hsg, by omega⟩
    exact auto E.X.mono _ _ _ _ _ _
      (auto E.X.local_ _ _ _ _ _ _ hX)
  have hcostle : costF E.κf E.F E.G E.Hc E.dcap E.γ + 20 = E.Bf := rfl
  obtain ⟨c₂, k₂, e₂, hk₂, ⟨P₂8, P₂fl, P₂⟩, F₂⟩ := hF E.P E.W c₁ e₁.wb_right pre (show c₁.nreg ALLOC + E.κf (c₁.nreg 81005) * E.F (c₁.nreg 81003) *
      E.G (c₁.nreg 81003) * (E.Hc (c₁.nreg 81003) + Nat.clog 2 (c₁.nreg 81003) + 1) ≤ E.W by
      rw [a5, a3, c19, c04, A₁]
      have h1 := hI.room
      have h2 : (E.Bf + 2) * 1 ≤ (E.Bf + 2) * (E.R - r) := auto Nat.mul_le_mul_left
      unfold costF at hcostle
      grind)
  beta_reduce at hk₂
  rw [a5, a3, c19, c04] at hk₂
  obtain ⟨hsnd, hcpl⟩ := auto P₂ E.M E.N E.reg _ (by rw [a1, c12]; exact hNW₁.nfAt)
  obtain ⟨hRC, -, -, hRO⟩ := hregs
  have hdegr : E.M.deg (E.N.F E.M E.P.sheared) (E.reg r) = degOf E.N r :=
    auto Gran.deg_region
  have hflag : c₂.nreg 81007 = 1 := by grind
  obtain ⟨s1, s2, s3, s4⟩ := hsnd hflag
  rw [a2] at s4
  set t := (c₂.nreg 81008, c₂.nreg 81009, c₂.nreg 81010) with htdef
  have d43 : c₂.nreg 80043 = E.LB + 3 * (E.K + newL.length) := by
    rwd [auto P₂8 _ (auto band8), R₁, hI.dst]
  have d18 : c₂.nreg 80018 = E.K + newL.length := by
    rwd [auto P₂8 _ (auto band8), R₁, hI.cnt]
  have hlen : newL.length ≤ r := by
    have := congrArg List.length hI.hfst
    rw [List.length_map] at this
    rw [this]; exact highList_length_le _ _ _
  have hdA : E.LB + 3 * (E.K + newL.length) + 3 ≤ c₁.nreg ALLOC := by
    rw [A₁]; have := hI.alloc; omega
  obtain ⟨c₃, k₃, e₃, hk₃, t43, t18, m₃, R₃, rr₃, rm₃, o₃⟩ := auto appS_exec (P := E.P) c₂ e₂.wb_right d43 (by
      rwd [auto P₂8 _ (auto band8), R₁, show c.nreg 80020 = 1 by
          grind])
  have f24 : c₂.nreg 80024 = 0 := by
    rwd [auto P₂8 _ (auto band8), R₁, show c.nreg 80024 = 0 by
        grind]
  have hmem : sameBelow (E.LB + 3 * (E.K + newL.length)) c₃.nmem c.nmem := by
    intro a ha
    rwd [m₃, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, F₂.2.2.1, m₁]
  refine ⟨c₃, k₁ + (k₂ + (k₃ + 1)), t, e₁ ;; e₂ ;; auto .ifLtN_true, ?_, ?_, e₃.wb_right, ⟨s1, s2, s3, s4⟩,
    ?_, ?_, ?_, fun a ha => auto hmem a, fun q q1 q2 q3 q4 => ?_⟩
  · unfold costF; omega
  · -- the frame
    exact ((rf_of_regs (fun q hq => auto R₁ q) rr₁ m₁ rm₁ o₁).trans ((RF.of_frame F₂ (by omega)).trans (by
        have hA₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := auto R₃
        refine ⟨fun q hq _ => R₃ q (fun h => hq (h ▸ (by exact mem_dBands_8))) fun h => hq (h ▸ (by exact mem_dBands_8)),
          fun q _ => by grind, fun a ha => ?_, fun a _ => by grind, o₃, by grind⟩
        grind)))
  · rw [t18, d18, hI.cnt]
  · rw [t43, hI.dst]
  · -- the list
    have hlen' : (oldL E.N ++ newL.map Prod.snd).length = E.K + newL.length := by
      simp [oldL, RegEnv.K, NF.nChords]
    refine Gran.ChordListAt.snoc hI.list (fun a a1 a2 => ?_) ?_ ?_ ?_
    · rw [hlen'] at a2; exact hmem a a2
    · rwd [hlen', m₃, Machine.upd_other, Machine.upd_other,
        Machine.upd_same]
    · rwd [hlen', m₃, Machine.upd_other, Machine.upd_same]
    · rw [hlen', m₃, Machine.upd_same]
  · rwd [R₃ q q4 q3, P₂8 q (auto band8) q2, R₁]

/-! ## One region, and the loop -/

/-- **One step of the region loop.** -/
theorem regBody_step {E : RegEnv} (hE : RegGood E c₀)
 (hI : RegI E c₀ newL c)
    (hr : c.nreg 80040 < E.R) :
    ∃ c' k newL', Exec E.P E.W (regBody E.sF) c c' k ∧ RegI E c₀ newL' c' ∧
      RF dBands E.A₀ c c' k ∧ k ≤ E.Bf ∧ c'.nreg 80040 = c.nreg 80040 + 1 := by
  have reg8 := hI.regs
  have c03 : c.nreg 80003 = E.D := by
    grind [RegGood.r03]
  have c20 : c.nreg 80020 = 1 := by
    grind [RegGood.r20]
  have c23 : c.nreg 80023 = 5 := by
    grind [RegGood.r23]
  have hdw := hI.deg_word hE hr
  obtain ⟨r, hrdef⟩ : ∃ r, c.nreg 80040 = r := by grind
  rw [hrdef] at hr hdw
  obtain ⟨c₁, k₁, e₁, hk₁, l42, R₁, rr₁, m₁, rm₁, o₁⟩ := load42_exec (P := E.P) c hI.wb
  rw [hdw] at l42
  have hI₁ : RegI E c₀ newL c₁ := ⟨e₁.wb_right, by grind,
    by grind [RegI.ptr],
    by grind [RegI.hfst], hI.hgood, by grind [RegI.cnt],
    by grind [RegI.dst], by grind [RegI.list],
    fun a ha => by rw [m₁]; exact hI.low a ha,
    by grind,
    by rwd [R₁]; exact hI.alloc, by
      rwd [R₁, R₁]; exact hI.room⟩
  have RF₁ : RF dBands E.A₀ c c₁ k₁ := auto rf_of_regs
  have r1 : c₁.nreg 80040 = r := by grind
  -- the conditional call
  obtain ⟨c₂, k₂, newL', e₂, hk₂, RF₂, w₂, hfst₂, hgood₂, cnt₂, dst₂, list₂, low₂, reg₂⟩ :
      ∃ (c₂ : Config) (k₂ : ℕ) (newL' : List (ℕ × (ℕ × ℕ × ℕ))),
      Exec E.P E.W (.ifLtN 80003 80042 (callS E.sF) .skip) c₁ c₂ k₂ ∧
      k₂ ≤ costF E.κf E.F E.G E.Hc E.dcap E.γ + 17 ∧ RF dBands E.A₀ c₁ c₂ k₂ ∧
      WordsBounded E.W c₂ ∧ newL'.map Prod.fst = highList E.N E.D (r + 1) ∧
      (∀ p ∈ newL', FoundOK E.M E.P.sheared E.N E.reg p.1 p.2) ∧
      c₂.nreg 80018 = E.K + newL'.length ∧ c₂.nreg 80043 = E.LB + 3 * (E.K + newL'.length) ∧
      ChordListAt c₂.nmem E.LB (oldL E.N ++ newL'.map Prod.snd) ∧
      sameBelow E.LB c₂.nmem c₁.nmem ∧
      (agreesOn q c₂ c₁, 80000 ≤ q → q < 81000 → q ≠ 80018 → q ≠ 80043) := by
    by_cases hhigh : E.D < degOf E.N r
    · obtain ⟨c₂, k₂, t, e₂, hk₂, RF₂, w₂, hgood, t18, t43, tlist, tlow, treg⟩ :=
        auto call_step
      rw [r1] at hgood
      refine ⟨c₂, k₂ + 1, newL ++ [(r, t)],
        auto .ifLtN_true, by omega,
        auto RF₂.mono, w₂, ?_, ?_, ?_, ?_, ?_, tlow, treg⟩
      · grind [RegI.hfst, highList_succ]
      · intro p hp
        grind [RegI.hgood]
      all_goals grind [RegI.cnt, RegI.dst]
    · refine ⟨c₁, 2, newL, auto .ifLtN_false _
        (.skip e₁.wb_right), by omega, RF.refl _ _, e₁.wb_right, ?_, hI.hgood, hI₁.cnt, hI₁.dst, hI₁.list,
        by grind⟩
      grind [RegI.hfst, highList_succ]
  -- the tail
  have k40 : c₂.nreg 80040 = r := by grind
  have k41 : c₂.nreg 80041 = c₀.nmem (E.H + 5) + 2 + 5 * r := by
    grind [RegI.ptr]
  have k20 : c₂.nreg 80020 = 1 := by
    grind
  have k23 : c₂.nreg 80023 = 5 := by
    grind
  -- the pointer stays below the allocator
  have hareas := (Gran.nf_areas (hI.nfWithin hE le_rfl)).2.2.1 r hr
  rw [hI.low _ (by
      have := (Gran.nf_areas (hI.nfWithin hE le_rfl)).1; omega)] at hareas
  have hLB3 : E.LB + 3 ≤ E.W := by
    have := hE.alloc; have := hE.wb.1 ALLOC; omega
  obtain ⟨c₃, k₃, e₃, hk₃, t41, t40, R₃, rr₃, m₃, rm₃, o₃⟩ := auto tail_exec (P := E.P) c₂
  rw [k41, k23] at t41
  rw [k40, k20] at t40
  have RF₃ : RF dBands E.A₀ c₂ c₃ k₃ := auto rf_of_regs fun q hq => auto R₃ q
  have RFall := RF₁.trans (RF₂.trans RF₃)
  have hBf : costF E.κf E.F E.G E.Hc E.dcap E.γ + 20 = E.Bf := rfl
  refine ⟨c₃, k₁ + (k₂ + k₃), newL', e₁ ;; e₂ ;; e₃, ⟨e₃.wb_right, by omega,
    by omega, by grind, hgood₂,
    by grind,
    by grind, by grind,
    fun a ha => by grind [RegI.low],
    fun q q1 q2 q3 q4 q5 q6 q7 => ?_, ?_, ?_⟩, RFall, by grind⟩
  · rw [R₃ q q4 q3, auto reg₂ q]; exact auto hI₁.regs q
  · exact le_trans hI.alloc RFall.2.2.2.2.2.1
  · have h1 := hI.room
    have h2 := RFall.2.2.2.2.2.2
    rw [t40]
    rw [hrdef] at h1
    have_h3

/-- **The region loop.** -/
theorem reg_exec {E : RegEnv} (hE : RegGood E c₀) :
    ∃ c' k newL, Exec E.P E.W (regS E.sF) c₀ c' k ∧ RegI E c₀ newL c' ∧
      c'.nreg 80040 = E.R ∧ RF dBands E.A₀ c₀ c' k ∧ k ≤ (E.Bf + 2) * E.R + 2 := by
  obtain ⟨c', k, e, ⟨newL, I'⟩, hx, RFl, hk⟩ := whileLtN_frame (P := E.P)
    (a := 80040) (body := regBody E.sF) (B := dBands) (A₀ := E.A₀)
    (fun c => ∃ newL, RegI E c₀ newL c) (fun c => E.R - c.nreg 80040) E.Bf
    (fun c ⟨_, h⟩ => h.wb)
    (fun c ⟨newL, I⟩ ht => by
      have t : c.nreg 80040 < E.R := by
        rw [auto I.regs 80014, hE.r14] at ht
        omega
      obtain ⟨c'⟩ := auto regBody_step
      grind) ⟨[], ⟨hE.wb, by grind [RegGood.r40], by rw [hE.r40, hE.r41],
      by rw [hE.r40]; rfl, by grind, by grind [RegGood.r18],
      by grind [RegGood.r43], by simpa using hE.list, by omega,
      by omega, le_rfl, by grind [RegGood.r40]⟩⟩
  refine ⟨c', k, newL, e, I', by
      rw [auto I'.regs 80014, hE.r14] at hx
      have := I'.r_le; omega, RFl, ?_⟩
  grind [RegGood.r40]
