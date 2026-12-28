module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoBruteMath

/-!
# The sweep RAM (WP-D), answers: a shot from the symbolic point of the query

`symShot sh md base cnt dsc tg` shoots, in the chain model of the model descriptor whose address
is in register `md`, from the point of the symbolic point in `sO` (`sw 3231 …`), in the direction
of code `qD`, at the `cnt` arcs (four-word records) at `base` with no holes (`shotList` with the
shot block `RS`), and offers its hit (if any) to the accumulator `accA` with the chain descriptor
register `dsc` and the tag register `tg`.  Used by the brute-force shot (`BruteSpec`, tag `0`) and
by the label shots (`Lab0Spec`, tag `1`).

`symShot_irs`: at most one candidate is added, a point of the chain or of the box on the ray at a
positive parameter; if the direction is free and the exit point lies on the arcs, the first hit
of the chain is offered.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt rayPt_snd)

@[expose] public section

variable {md base cnt dsc tg : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The shot block preparation: model descriptor, arcs, origin `sO`, direction `qD`, weight bound
`sw 5`, context handle `sw 10`, no holes. -/
def sPrepL (md base cnt : ℕ) : List Instr :=
  [.copyN 241300 md, .copyN 241301 base, .copyN 241302 cnt, .copyN 241303 sO,
    .copyN 241304 (sO + 1), .copyN 241305 (sO + 2), .copyN 241306 qD, .copyN 241307 (sw 5),
    .copyN 241308 (sw 10), .constN 241309 0]

/-- Offer the hit of the shot. -/
def sOffer (dsc tg : ℕ) : Stmt := .ifLtN K0 241320 (offer accA dsc 241321 241322 tg qD) .skip

/-- **The shot from `sO`** and the offer of its hit. -/
def symShot (sh : Stmt) (md base cnt dsc tg : ℕ) : Stmt :=
  block (sPrepL md base cnt) ;; ShotList.shotList sh RS ;; sOffer dsc tg

/-- The cost of the shot and its offer. -/
def symShotK (Fg K : ℕ) : ℕ := 10 + (ShotList.shotCost Fg K + (offerK + 2))

/-- A register usable as an input of `symShot`: in band `bSweep`, outside the shot block and the
accumulator. -/
def SRegOK (r : ℕ) : Prop :=
  240000 ≤ r ∧ r < 250000 ∧ (r < 241300 ∨ 241600 ≤ r) ∧ (r < 242000 ∨ 242012 < r)

attribute [grind =] symShotK SRegOK

section
variable (m f : ℕ → ℕ)

theorem sPrepL_val (_h1 : md < 241300 ∨ 241309 < md)
    (h2 : base < 241300 ∨ 241309 < base) (h3 : cnt < 241300 ∨ 241309 < cnt) :
    regB m (sPrepL md base cnt) f 241300 = f md ∧ regB m (sPrepL md base cnt) f 241301 = f base ∧
    regB m (sPrepL md base cnt) f 241302 = f cnt ∧ regB m (sPrepL md base cnt) f 241303 = f sO ∧
    regB m (sPrepL md base cnt) f 241304 = f (sO + 1) ∧
    regB m (sPrepL md base cnt) f 241305 = f (sO + 2) ∧
    regB m (sPrepL md base cnt) f 241306 = f qD ∧ regB m (sPrepL md base cnt) f 241307 = f (sw 5) ∧
    regB m (sPrepL md base cnt) f 241308 = f (sw 10) ∧ regB m (sPrepL md base cnt) f 241309 = 0 ∧
    (∀ q, (q < 241300 ∨ 241309 < q) → regB m (sPrepL md base cnt) f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => regB_other _ _ _ fun i hi => by
    simp only [sPrepL, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]⟩ <;>
  · simp only [sPrepL, regB, regI, upd, sO, qD, sw]
    simp (disch := omega) only [ite_eq_right, ite_true, Nat.reduceAdd]

theorem sPrepL_ok (md base cnt : ℕ) (hW : 0 ≤ W) : okB W m (sPrepL md base cnt) f := by
  simp only [sPrepL, okB, okI]
  grind

end

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The shot from `sO`** and the offer of its hit. -/
theorem symShot_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {C : Chain} {H : Host} {Mod : ℕ → Chain} {R₀ : ℝ} {L : Set ℝ}
    {s : SymPt} {z : Point}
    (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P C.model) (hmd : MdFacts P c (c.nreg md) H C)
    (hreg : HostRegular P.n H) (hctx : ChainCtx P W c dsc C)
    (harcs : ∀ j, j < c.nreg cnt →
      ShotList.PieceOK C.model P.sheared P.n (ShotList.arcAt c.nmem (c.nreg base) j) ∧
      C.model.arcWt (C.model.key P.sheared (ShotList.arcAt c.nmem (c.nreg base) j).1)
        (C.model.key P.sheared (ShotList.arcAt c.nmem (c.nreg base) j).2) ≤ c₀.nreg (sw 5))
    (hAB : c.nreg base + 4 * c.nreg cnt ≤ c.nreg ALLOC)
    (hs : c.SymPtIn sO s) (hsl : s.Lt P.n) (hz : s.eval P.sheared = z)
    (hzD : z ∈ C.dom) (hz1 : |z.1| < C.radius) (hz2 : |z.2| < C.radius) (hzt : z.2 ≤ C.top.2)
    (hacc : AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L c) (htag : c.nreg tg ≤ 2)
    (hMod : Mod (c.nreg tg) = C) (hR : C.radius = R₀)
    (hr : SRegOK md ∧ SRegOK base ∧ SRegOK cnt ∧ SRegOK dsc ∧ SRegOK tg)
    (hroom : c.nreg ALLOC + symShotK (F (c₀.nreg (sw 5))) (c.nreg cnt) ≤ W) :
    IRS P W c₀ (symShot sh md base cnt dsc tg) c (symShotK (F (c₀.nreg (sw 5))) (c.nreg cnt))
      (fun c' => ∃ L', AccOK P accA Mod R₀ z (dirOf (c.nreg qD)) L' c' ∧
        (L' = L ∨ ∃ τ, L' = insert τ L ∧ 0 < τ ∧ C.OnCB (rayPt z (dirOf (c.nreg qD)) τ)) ∧
        (C.FreeAt z (dirOf (c.nreg qD)) →
          rayPt z (dirOf (c.nreg qD)) (C.hitParam z (dirOf (c.nreg qD))) ∈
            ShotList.loSet C.model P.sheared c.nmem (c.nreg base) (c.nreg cnt) [] →
          C.hitParam z (dirOf (c.nreg qD)) ∈ L') ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ (RS ≤ r ∧ r < RS + 300) → (r < accA ∨ accA + 12 < r) →
          r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  set σ := dirOf (c.nreg qD) with hσ
  set K := c.nreg cnt with hKd
  obtain ⟨rmd, rbase, rcnt, rdsc, rtg⟩ := hr
  -- 1. prepare the shot block
  refine IRS.seq (K₂ := ShotList.shotCost (F (c₀.nreg (sw 5))) K + (offerK + 2))
    (IRS.block (sPrepL md base cnt) hI (sPrepL_ok _ _ _ _ _ (Nat.zero_le _))) ?_ |>.mono
      (by simp [sPrepL, symShotK]) fun _ h => h
  rintro c₁ hI₁ - - hc1
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := auto sPrepL_val c.nmem c.nreg
    (md := md) (base := base) (cnt := cnt)
  have_hm1
  have q1 : agreesOn q c₁ c, (q < 241300 ∨ 241309 < q) := fun q hq => by
    rw [hc1]; grind
  have_hA1
  have c0 : c₁.nreg RS = c.nreg md := by rw [hc1]; grind
  have c1' : c₁.nreg (RS + 1) = c.nreg base := by rw [hc1]; grind
  have_c2
  have c7 : c₁.nreg (RS + 7) = c₀.nreg (sw 5) := by
    rw [hc1]; show regB _ _ _ 241307 = _; exact auto hI.hin
  have c8 : c₁.nreg (RS + 8) = c₀.nreg (sw 10) := by
    rw [hc1]; show regB _ _ _ 241308 = _; exact auto hI.hin
  have c9 : c₁.nreg (RS + 9) = 0 := by rw [hc1]; grind
  have hhl : ShotList.holeList c₁ RS = [] := by
    unfold ShotList.holeList; rw [c9]; rfl
  have hori : c₁.OriginIn (RS + 3) (.sym s) :=
    SweepIo.symPtIn_copy hs (by rw [hc1]; grind) (by rw [hc1]; grind)
      (by rw [hc1]; grind)
  obtain ⟨hmd0, hmdC, hmdW⟩ := hmd
  -- 2. the precondition of the shot
  have hlow := hI₁.hm
  have hev : Origin.eval C.model P.sheared (Origin.sym s) = z := hz
  refine IRS.seq (shot_irs hsh hBs hXl hI₁ (by
      refine ⟨hG, hWh, by
          rw [c8]
          exact X.mono _ _ _ _ _ hI₁.hA (auto X.local_ _ _ _ _ _ _ hX), by
          rw [c7, c8, auto hXl P c₀.nmem c₁.nmem]; omega, by grind, by grind,
        by omega, by omega, H, C, by rwa [c0, hm1],
        fun H' hH' => ?_, hOk, hctx.2.2.2.2.2, fun j hj => ?_, fun j hj => ?_, .sym s, hori, hsl,
        Or.inr ⟨by rw [hev]; exact innerPt_box C hz1 hz2, by grind⟩,
        by grind, ?_⟩
      · rw [c0, hm1] at hH'
        rw [← NFLoc.hostAt_unique hmdC.1 hH']
        omega
      · rw [c2'] at hj
        rw [c1', hm1, c7]
        exact harcs j hj
      · omega
      · rw [hhl, hev]
        intro p t hp ht0 ht1 hpt
        exact absurd hpt (walk_ne_of_dom C hctx.2.2.2.2.1 hzD hp ht0 ht1)) (by
    rw [c7, c2', hA1]; grind)) ?_ |>.mono (by rw [c7, c2']) fun _ h => h
  rintro c₂ hI₂ - hAb ⟨hpost, k2, hA2, hm2⟩
  obtain ⟨hfl, A, hlo, hhi, hyes, hno⟩ := auto hpost C.model (.sym s)
  rw [show c₁.nreg (RS + 6) = c.nreg qD by rw [hc1]; grind, hev] at hyes hno
  rw_c1
  have keep2 : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → ¬ (RS ≤ r ∧ r < RS + 300) :=
    fun r h1 h2 h3 => auto k2 r (not_oracle_sw h1 h2)
  have_keepc
  have t2 : c₂.nreg tg = c.nreg tg := by grind
  have d2 : c₂.nreg qD = c.nreg qD := by grind
  have hm2' : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := by grind
  have k0₂ := (hK.fix hI₂).1
  -- the completeness of the shot
  have complete : C.FreeAt z σ →
      rayPt z σ (C.hitParam z σ) ∈
        ShotList.loSet C.model P.sheared c.nmem (c.nreg base) K [] →
      c₂.nreg 241320 = 1 ∧ ∀ t, FirstHit A z σ t → t = C.hitParam z σ := by
    intro hf hlo'
    have hTA := hlo hlo'
    refine ⟨?_, fun t ht => firstHit_exit C (by grind [dirOf]) hzt hf (by
        intro w hw
        have_hhi
        exact Sweep.arcSet_subset_compl_dom C hctx.2.2.2.2.1 _ _ hj) ht hTA⟩
    by_contra hne
    obtain ⟨hT0, -⟩ := Merge.hit_of_freeAt C hzt (by grind [dirOf]) hf
    exact auto hno
  have frame2 : agreesOn r c₂ c, bandOf r ∉ oracleBands → ¬ (RS ≤ r ∧ r < RS + 300) → r ≠ ALLOC := by grind
  unfold sOffer
  by_cases hflag : c₂.nreg K0 < c₂.nreg 241320
  · rw [k0₂] at hflag
    obtain ⟨t, hFH, hpp2, he2, hpos2⟩ := auto hyes
    refine (IRS.ifT (by omega) (offer_irs hI₂ hK hG
      (by unfold hostWords at hWh; omega)
      ⟨by unfold accA sw; norm_num, by unfold accA sw; norm_num⟩
      ⟨rdsc.1, rdsc.2.1, by norm_num, by norm_num, by norm_num, by norm_num, rtg.1, rtg.2.1,
        by unfold qD sw; norm_num, by unfold qD sw; norm_num⟩
      ⟨by grind, by unfold accA sw; omega,
        by unfold accA sw; omega, by unfold accA sw; grind,
        by unfold qD accA sw; omega⟩
      (by rw [d2]; exact hacc.transport fun j hj =>
                         keepc _ (by unfold accA sw; omega) (by unfold accA sw; omega) (by unfold accA RS sw; omega)) (by rwa [t2]) (by rw [t2, hMod]; exact auto hctx.transport _ hm2' (hA1 ▸ hA2))
      (by rwa [t2, hMod]) (by rwa [t2, hMod])
      (by rwa [t2, hMod]) (by rwa [t2, hMod, d2])
      (by rwa [← hR]) (by
        rw [c7, c2', hA1] at hAb; grind))).mono (by omega) ?_
    rintro c' ⟨hacc', k3, hA3, hm3⟩
    rw [d2] at hacc'
    refine ⟨insert t L, hacc', Or.inr ⟨t, rfl, hFH.1, ?_⟩, fun hf hlo' => ?_,
      fun r hr hrs hra hrA => ?_, (hA1 ▸ hA2).trans hA3, fun a ha => by
        rwd [hm3]; exact hm2' a ha⟩
    · rw [← hpos2]
      refine walk_hit_onCB C P.sheared he2 hpp2 ?_
      rwa [hpos2, rayPt_snd]
    · obtain ⟨-, ht⟩ := complete hf hlo'
      rw [← ht t hFH]
      exact Set.mem_insert _ _
    · rw [auto k3 r]; exact auto frame2 r
  · refine (IRS.ifF hflag (IRS.skip (K := offerK) hI₂ ⟨L, hacc.transport fun j hj =>
          keepc _ (by unfold accA sw; omega) (by unfold accA sw; omega) (by unfold accA RS sw; omega), Or.inl rfl, fun hf hlo' => ?_,
      fun r hr hrs hra hrA => auto frame2 r, hA1 ▸ hA2, hm2'⟩)).mono (by omega) fun _ h => h
    exact auto absurd (complete hf hlo').1
