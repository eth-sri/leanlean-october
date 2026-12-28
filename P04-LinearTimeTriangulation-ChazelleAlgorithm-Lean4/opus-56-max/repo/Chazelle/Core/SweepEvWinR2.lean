module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvWinR

/-!
# The sweep (WP-D), stage 3: the window of the event loop (RAM, part 2)

Double identification of the key (`locS`), the comparison of the key with an arc end (`cmpS`),
the step to the successor arc (`eqS`) and the gather of the region (`gatherS`).
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {p e h j : ℕ} {N : NF}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-! ## Environment facts at a run configuration -/

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

theorem win_nt :
    NFWithin c.nmem (c.nreg (sw 3)) (c.nreg TBR) N₁ := by
  rw [auto hI.hin,
    auto hI.hin]
  have h := E.hTBR
  exact Robust.transport E.hNT₁ fun a ha => auto hI.hm a

theorem win_tab :
    (∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j) ∧ N₁.arcs.length < 2 ^ c.nreg TLR ∧
      c.nreg TBR + c.nreg TLR ≤ c₀.nreg ALLOC ∧ c.nreg TLR = c₀.nreg TLR := by
  have eB : c.nreg TBR = c₀.nreg TBR := auto hI.hin
  have eL : c.nreg TLR = c₀.nreg TLR := auto hI.hin
  have h := E.hTBR
  refine ⟨fun j hj => ?_, by rw [eL]; exact E.hbig₁, by omega, eL⟩
  rw [eL] at hj
  rwd [eB, hI.hm]
  exact E.htab j hj

end

theorem chain_vtx_abs_snd_lt (C : Chain) (h6 : 6 ≤ p) (hp : p < C.model.W.n) :
    |(C.model.W.vtx p).2| < C.radius := by
  obtain_i
  have hn := cm_n C
  rwd [cm_W, C.sideWalk_vtx_tour, Chain.sideTour]
  exact lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (C.vertex_mem_set (C.sideIdx_le _ _))).2
    C.coordBound_lt_radius

/-- The key position in the walk of `C₁` is a vertex only on the tour. -/
theorem key6 (hP : J.P.Simple) (hpw : P.PosW J e h) (hL : (Lst J) ≤ P.offK J e h)
    (h0 : h = 0) : 6 ≤ ke₁ J e := by
  obtain ⟨-, -, -, -, -, -, -, hpt⟩ := auto key_map
  have hv := hpt 0
  rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at hv
  by_contra hlt
  have a1 := chain_vtx_abs_snd_lt J.whole (hpw.2.2 h0) hpw.1
  have a2 := auto Restore.chain_box_vtx_abs J.left (p := ke₁ J e)
  rw [hv, a2] at a1
  exact lt_irrefl _ a1

/-- An arc end of a nonempty family is a vertex only on the tour. -/
theorem end6 {C : Chain} (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hne : (N.F C.model P.sheared).Nonempty) (hj : j < N.arcs.length)
    (h0 : (N.arc j).e.hgt = 0) : 6 ≤ (N.arc j).e.edge := by
  have hab := (auto Restore.arc_abs_lt).2
  by_contra hlt
  rwd [show C.model.pos P.sheared (N.arc j).e = C.model.W.vtx (N.arc j).e.edge by
      grind [Model.wa, Model.pos, Model.param], Restore.chain_box_vtx_abs] at hab
  grind


/-! ## Double identification of the key -/

def locS : Stmt := locJ MD₁ (sw 3) wE1 kH wO

/-- The post of `locJ` at the key. -/
def LocPost (P : Polygon) (J : Merge.Junction) (N₁ : NF) (c c' : Config) : Prop :=
  c'.nreg wO < N₁.arcs.length ∧
    (¬ J.left.model.IsCut (N₁.F J.left.model P.sheared)
        (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) →
      N₁.F J.left.model P.sheared = ∅ ∨
        sideInArc (OracleQ.sk J.left.model P.sheared N₁ (c'.nreg wO))
          (OracleQ.ek J.left.model P.sheared N₁ (c'.nreg wO))
          (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩)) ∧
    (J.left.model.IsCut (N₁.F J.left.model P.sheared)
        (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) →
      OracleQ.sk J.left.model P.sheared N₁ (c'.nreg wO) =
          J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩ ∨
        OracleQ.ek J.left.model P.sheared N₁ (c'.nreg wO) =
          J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) ∧
    (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ wO) ∧ c'.nmem = c.nmem

set_option maxRecDepth 20000 in
theorem locS_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (he : c.nreg wE1 < J.left.model.W.n)
    (hpp : J.left.model.ProperPos P.sheared P.n ⟨c.nreg wE1, c.nreg kH⟩)
    :
    IRS P W c₀ locS c (5500 * (c₀.nreg TLR + 1) + 9) (LocPost P J N₁ c) := by
  obtain ⟨hmd, hmwf, -⟩ := E.md hI
  have hNT := win_nt E hI
  obtain ⟨htab, hbig, hTB⟩ := win_tab E hI
  obtain ⟨b7⟩ := NFLoc.nfWithin_bounds hNT E.hNF₁ (arcs_pos E.hP E.hNF₁)
  have hAW : c.nreg ALLOC ≤ W := hI.hw.1 _
  have hAc := hI.hA
  refine (locJ_irs hI E.hG E.hWh
    (by grind)
    (by grind) hmd hmwf E.hP hNT.nfAt E.hNF₁
    he hpp htab hbig (by omega) (by omega) (by omega) (by omega)
    ).mono (by grind) ?_
  grind [LocPost]


/-! ## The comparison of the key with an arc end -/

def cmpS : Stmt := callOff CD₁ wE1 kH wEE wEH cB1 wC

/-- The registers `callOff` may write. -/
def BcO (o : ℕ) (r : ℕ) : Bool :=
  Bprim r || decide (50200 ≤ r ∧ r < 50210) || decide (r = o) || decide (r = o + 1)

attribute [grind =] BcO

theorem callOff_wr (dsc ex hx ey hy g o : ℕ) : SignK.wr (BcO o) (callOff dsc ex hx ey hy g o) = true := by
  simp [callOff, callP, cps, block, SignK.wr, SignK.wrOK, BcO, show SignK.wr (BcO o) offCmp = true from wr_mono wr_offCmp (by grind)]

/-- The `b₁`-offset of a position of the walk of `C₁`. -/
noncomputable def U₁ (P : Polygon) (J : Merge.Junction) (x : WPos) : ℝ :=
  off J.left.model.W.n (b₁ J) (J.left.model.key P.sheared x)

set_option maxRecDepth 20000 in
theorem cmpS_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (he : c.nreg wE1 < J.left.model.W.n) (hee : c.nreg wEE < J.left.model.W.n)
    (hpx : J.left.model.ProperPos P.sheared P.n ⟨c.nreg wE1, c.nreg kH⟩)
    (hpy : J.left.model.ProperPos P.sheared P.n ⟨c.nreg wEE, c.nreg wEH⟩)
    (h6x : c.nreg kH = 0 → 6 ≤ c.nreg wE1) (h6y : c.nreg wEH = 0 → 6 ≤ c.nreg wEE)
    (hroom : c.nreg ALLOC + 11008 ≤ W) :
    IRS P W c₀ cmpS c 11008 (fun c' =>
      BitIs c' wC (U₁ P J ⟨c.nreg wE1, c.nreg kH⟩ < U₁ P J ⟨c.nreg wEE, c.nreg wEH⟩) ∧
      BitIs c' (sw 3011) (U₁ P J ⟨c.nreg wEE, c.nreg wEH⟩ < U₁ P J ⟨c.nreg wE1, c.nreg kH⟩) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ wC → r ≠ sw 3011) ∧
      c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC) := by
  have hM := E.hM.fix hI
  refine (IRS.addFrameB (callOff_wr _ _ _ _ _ _ _) (auto callOff_irs hI (E.ctx1' hI)
    _
    _ he hee (by rw [hM.b1]; exact b₁_lt))).mono
    le_rfl ?_
  rintro c' ⟨⟨b1, b2, k, -⟩, hf⟩
  rw [hM.b1] at b1 b2
  grind [U₁]


/-! ## The arc after the key -/

/-- The arc registers hold the arc at spine position `o`. -/
def ArcRegs (N : NF) (c : Config) (o : ℕ) : Prop :=
  c.nreg wA = OracleQ.sj N o ∧ c.nreg wR = (N.arc (OracleQ.sj N o)).reg ∧
    c.nreg wEE = (N.arc (OracleQ.sj N o)).e.edge ∧ c.nreg wEH = (N.arc (OracleQ.sj N o)).e.hgt

def swS : Stmt :=
  .instr (.addN wT (sw 3) K1) ;; .instr (.loadN wL wT) ;; .instr (.addN wO wO K1) ;;
    .ifLtN wO wL .skip (.instr (.constN wO 0)) ;; arcS

def eqS : Stmt := .ifLtN K0 wC .skip (.ifLtN K0 (sw 3011) .skip swS)

/-- The registers of the arc step. -/
def ArcW (q : ℕ) : Prop := q = wT ∨ q = wA ∨ q = wR ∨ q = wEE ∨ q = wEH ∨ q = wL ∨ q = wO

attribute [grind =] ArcW

section
variable (hI : IInv W c₀ c)
include hI

theorem eqS_irs {M : Model} {Q : Polygon} (hK₀ : Consts c₀)
    (hNF : M.IsNF Q N) (hNA : NFAt c.nmem (c.nreg (sw 3)) N)
    (hB1 : c.nreg (sw 3) + 7 ≤ W) (hB2 : c.nmem (c.nreg (sw 3) + 4) + 5 * N.arcs.length ≤ W)
    (hB3 : c.nmem (c.nreg (sw 3) + 6) + N.arcs.length ≤ W) (ho : c.nreg wO < N.arcs.length)
    {p1 p2 : Prop} (hb1 : BitIs c wC p1) (hb2 : BitIs c (sw 3011) p2) (har : ArcRegs N c (c.nreg wO)) :
    IRS P W c₀ eqS c 30 (fun c' =>
      (p1 ∨ p2 → c'.nreg wO = c.nreg wO) ∧
      (¬ p1 → ¬ p2 → c'.nreg wO = OracleQ.succP N.arcs.length (c.nreg wO)) ∧
      ArcRegs N c' (c'.nreg wO) ∧ (agreesOn q c' c, ¬ ArcW q) ∧ c'.nmem = c.nmem) := by
  have hK := hK₀.fix hI
  unfold eqS
  by_cases h1 : c.nreg K0 < c.nreg wC
  · refine (IRS.ifT h1 (IRS.skip (K := 28) hI ⟨fun _ => rfl, fun h _ => absurd (hb1.2.1 (by have := hb1.1; omega)) h, har,
      fun _ _ => rfl, rfl⟩)).mono le_rfl fun _ h => h
  have hn1 : ¬ p1 := fun hp => h1 (by rw [hK.1, hb1.2.2 hp]; norm_num)
  refine IRS.mono (IRS.ifF h1 ?_) le_rfl fun _ h => h
  by_cases h2 : c.nreg K0 < c.nreg (sw 3011)
  · exact (IRS.ifT h2 (IRS.skip hI ⟨fun _ => rfl, fun _ h => absurd (hb2.2.1 (by have := hb2.1; omega)) h, har,
      fun _ _ => rfl, rfl⟩)).mono le_rfl fun _ h => h
  have hn2 : ¬ p2 := fun hp => h2 (by rw [hK.1, hb2.2.2 hp]; norm_num)
  refine IRS.mono (IRS.ifF h2 ?_) le_rfl fun _ h => h
  refine IRS.seq (K₂ := 25) (auto win_irs_add hI _ (by rw [hK.2.1]; omega)) ?_ |>.mono (by norm_num)
    fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := 24) (auto win_irs_load) ?_ |>.mono (by norm_num) fun _ h => h
  rintro_c₂
  rw [v1, m1, hK.2.1, hNA.2.1] at v2
  refine IRS.seq (K₂ := 23) (auto win_irs_add hI₂ _ (by
    rw [o2 _ (by rne), o1 _ (by rne), (hK₀.fix hI₂).2.1]; omega)) ?_ |>.mono (by norm_num)
    fun _ h => h
  rintro c₃ hI₃ - - ⟨v3, o3, m3⟩
  rw [o2 _ (by rne), o1 _ (by rne), (hK₀.fix hI₂).2.1] at v3
  refine IRS.seq (K₂ := 16) (show IRS P W c₀ (.ifLtN wO wL .skip (.instr (.constN wO 0))) c₃ 3
      (fun c' => win_Upd c₃ c' wO (OracleQ.succP N.arcs.length (c.nreg wO))) by
      by_cases h : c₃.nreg wO < c₃.nreg wL
      · refine (IRS.ifT h (IRS.skip (K := 1) hI₃ ⟨?_, by omega, rfl⟩)).mono
          (by norm_num) fun _ h => h
        rw [o3 wL (by rne), v2, v3] at h
        rw [v3]; unfold OracleQ.succP; rw [ite_eq_left h]
      · refine (IRS.ifF h (auto win_irs_const' hI₃ _ (Nat.zero_le W))).mono (by norm_num) ?_
        rintro c' ⟨a, b, d⟩
        refine ⟨?_, b, d⟩
        grind) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₄ hI₄ - - ⟨v4, o4, m4⟩
  have e3 : c₄.nreg (sw 3) = c.nreg (sw 3) := by
    rw [o4 _ (by rne), o3 _ (by rne), o2 _ (by rne), o1 _ (by rne)]
  have hs := OracleQ.succP_lt ho
  refine (arcS_irs hI₄ (hK₀.fix hI₄) hNF (by grind) (by omega)
    (by grind) (by grind) (by omega)).mono
    le_rfl ?_
  grind [ArcRegs]


/-! ## The gather of the region -/

/-- Store `wR` at the allocator, raising it by one. -/
def win_put1 : Stmt := block [.storeN ALLOC wR, .addN ALLOC ALLOC K1]

theorem win_put1_irs (hK : Consts c) (hroom : c.nreg ALLOC + 1 ≤ W) :
    IRS P W c₀ win_put1 c 2 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 1 ∧
      keeps c' c [ALLOC] ∧
      c'.nmem = upd c.nmem (c.nreg ALLOC) (c.nreg wR)) := by
  have_k1_2
  have hw := hI.hw
  have ex : runsEq P W (block [.storeN 9999 243005, .addN 9999 9999 240611]) c 2 c',
    c'.nreg 9999 = c.nreg 9999 + 1 ∧ keeps c' c [9999] ∧
      c'.nmem = upd c.nmem (c.nreg 9999) (c.nreg 243005) ∧
      sameRest c' c := by
    exec_block
    all_goals grind
  obtain_c
  grind

end


def gatherS : Stmt :=
  .instr (.copyN gL ALLOC) ;; .instr (.constN gC 1) ;; .instr (.copyN gNF (sw 3)) ;;
    win_put1 ;; gather CD₁ ;; .instr (.copyN wGB gBase) ;; .instr (.copyN wGK gK)

/-- The registers the gather tail writes (besides the oracle bands and the allocator). -/
def GathW (q : ℕ) : Prop := GSet q ∨ q = gL ∨ q = gC ∨ q = gNF ∨ q = wGB ∨ q = wGK

attribute [grind =] GathW

set_option maxRecDepth 20000 in
theorem gatherS_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hR : c.nreg wR < N₁.nRegions)
    (hroom : c.nreg ALLOC + (gatherK N₁ [c.nreg wR] + 10) ≤ W) :
    IRS P W c₀ gatherS c (gatherK N₁ [c.nreg wR] + 10) (fun c' =>
      c.nreg ALLOC ≤ c'.nreg wGB ∧ c'.nreg wGK = (regArcs N₁ [c.nreg wR]).length ∧
      c'.nreg wGB + 4 * (regArcs N₁ [c.nreg wR]).length ≤ c'.nreg ALLOC ∧
      Gath J.left.model P.sheared N₁ c'.nmem (c'.nreg wGB) (regArcs N₁ [c.nreg wR]) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ GathW r → r ≠ ALLOC)) := by
  have hAW : c.nreg ALLOC ≤ W := hI.hw.1 _
  set R := c.nreg wR with hRd
  refine IRS.seq (K₂ := gatherK N₁ [R] + 9) (auto win_irs_copy) ?_ |>.mono (by omega) fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := gatherK N₁ [R] + 8) (auto win_irs_const') ?_ |>.mono (by omega)
    fun _ h => h
  rintro_c₂
  refine IRS.seq (K₂ := gatherK N₁ [R] + 7) (auto win_irs_copy) ?_ |>.mono (by omega) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3, o3, m3⟩
  have a3 : c₃.nreg ALLOC = c.nreg ALLOC := by
    rw [o3 _ (by rne), o2 _ (by rne), o1 _ (by rne)]
  refine IRS.seq (K₂ := gatherK N₁ [R] + 5) (auto win_put1_irs hI₃ (E.hK.fix hI₃)) ?_ |>.mono
    (by omega) fun _ h => h
  rintro c₄ hI₄ - - ⟨a4, o4, m4⟩
  have r3 : c₃.nreg wR = R := by rw [o3 _ (by rne), o2 _ (by rne), o1 _ (by rne)]
  rw [a3, r3] at m4
  rw [a3] at a4
  have l4 : c₄.nreg gL = c.nreg ALLOC := by
    rw [o4 _ (by rne), o3 _ (by rne), o2 _ (by rne), v1]
  have c4 : c₄.nreg gC = 1 := by rw [o4 _ (by rne), o3 _ (by rne), v2]
  have n4 : c₄.nreg gNF = c₀.nreg (sw 3) := by
    rw [o4 _ (by rne), v3, o2 _ (by rne), o1 _ (by rne)]
    exact auto hI.hin
  have hNW : NFWithin c₄.nmem (c₀.nreg (sw 3)) (c₀.nreg ALLOC) N₁ :=
    E.hNW₁.transport (hI₄.hm)
  have hP₁ : J.left.P.Simple := E.hP
  refine IRS.seq (K₂ := 2) (auto gather_irs (rs := [R]) hI₄ E.hK (E.ctx1' hI₄)
    _
    hP₁ E.hNF₁ hNW n4 hI₄.hA _
    fun j hj => by
      simp only [List.length_singleton] at hj
      have : j = 0 := by omega
      subst this; rw [l4, m4, Nat.add_zero, upd_same]; rfl) ?_ |>.mono (by omega)
    fun _ h => h
  rintro c₅ hI₅ - - ⟨⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩
  refine IRS.seq (K₂ := 1) (auto win_irs_copy) ?_ |>.mono le_rfl fun _ h => h
  rintro c₆ hI₆ - - ⟨v6, o6, m6⟩
  refine (win_irs_copy hI₆ (by grind)).mono le_rfl ?_
  rintro c₇ ⟨v7, o7, m7⟩
  have e7B : c₇.nreg wGB = c.nreg ALLOC + 1 := by grind
  have e7A : c₇.nreg ALLOC = c.nreg ALLOC + 1 + 4 * (regArcs N₁ [R]).length := by
    rw [o7 _ (by rne), o6 _ (by rne), g3, a4]
  refine ⟨by omega, by grind, by omega, fun k hk => ?_, fun a ha => ?_,
    fun r hr hg hra => ?_⟩
  · grind
  · rwd [m7, m6, g5, m4, upd_other, m3, m2, m1]
  · rw [o7 r fun h => hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))),
      o6 r fun h => hg (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), g6 r hr (fun h => hg (Or.inl h)) hra,
      o4 r hra, o3 r fun h => hg (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      o2 r fun h => hg (Or.inr (Or.inr (Or.inl h))), o1 r fun h => hg (Or.inr (Or.inl h))]
