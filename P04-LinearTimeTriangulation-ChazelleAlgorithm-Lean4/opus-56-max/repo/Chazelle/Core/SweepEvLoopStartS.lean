module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartR

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, RAM part 2: one stop step)

`stStep_irs`: from `StI`, one stop step keeps `StI`, advances `sP` iff the stop `sP` lies at the
start key, and writes only the registers `WS` (inside `StR`) and the oracle bands.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

variable {l rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {i : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (h : i < l.length)
include h

theorem getD_d5 :
    l.getD i (0, 0, 0, 0, 0) = l[i] := List.getD_eq_getElem _ _ h

theorem getD_d5' :
    l.getD i d5 = l[i] := List.getD_eq_getElem _ _ h

end

set_option hygiene false

local macro "intro_q_2" : tactic => `(tactic| (
    intro q hq
    have hq' : 242400 ≤ q ∧ q ≤ 242484 := by
      unfold LblR at hq
      simp only [kN, kL, aF, sP, sw] at hq
      omega))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **One stop step.** -/
theorem stStep_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {J : Merge.Junction} {N₁ N₂ : NF}
    (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
 (hSD : StopData P J N₂ c rs ax)
    (hlay : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC ∧ c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC)
    (hS : StI P J N₂ rs ax c) (hkE : c.nreg kE = pK0 J) (hkH : c.nreg kH = 0)
    (hroom : c.nreg ALLOC + stStepK ≤ W) :
    IRS P W c₀ stStep c stStepK (fun c' => StI P J N₂ rs ax c' ∧
      (∀ hi, P.soff J rs[c.nreg sP] = Lst J →
        c'.nreg sP = c.nreg sP + 1) ∧
      ((∀ hi, P.soff J rs[c.nreg sP] ≠ Lst J) →
        c'.nreg sP = c.nreg sP) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ WS r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨hl, hlax, hSR, hAR, hst, hw, haux, -⟩ := hSD
  obtain ⟨sN, sP2, sPl, sAt, sLen, sLab, sReg, aF1, aFi⟩ := hS
  have hK₀ := E.hK.fix hI
  have hNF := E.hNF₂
  have hAW := hI.hw.1 ALLOC
  obtain ⟨⟨hpKn, hpKp, hpK6⟩, hoK, -⟩ := startMathTask P J N₂ E.hP hNF
  set i := c.nreg sP with hid
  have nob : ∀ j, j < 10000 → bandOf (sw j) ∉ oracleBands := fun j hj => not_oracle_sw (by grind) (by grind)
  refine (IRS.ite (K := 11990) (fun hlt => ?_) fun hge => ?_).mono
    (by grind) (fun _ h => h)
  swap
  · refine IRS.skip hI ⟨⟨sN, sP2, sPl, sAt, sLen, sLab, sReg, aF1, aFi⟩,
      by omega, fun _ => rfl, by omega, le_rfl, by omega⟩
  have hi : i < rs.length := by omega
  have hr1 := hSR i hi
  obtain ⟨hpw, -⟩ := hw rs[i] (List.getElem_mem hi)
  obtain ⟨-, -, -, hsL⟩ := stop_facts hst hi
  -- 1. load the stop
  refine IRS.seq (K₁ := 7) (K₂ := 11008 + 84) (IRS.block lsStLoad hI (auto stLoad_ok _ _ hK₀.2.1)) ?_ |>.mono
    (by simp) fun _ h => h
  rintro c₁ hI₁ hA₁ - hc₁
  obtain ⟨v1E, v1H⟩ := stLoad_val c.nmem c.nreg hK₀.2.1
  have_hm1
  have k1 : keeps c₁ c [zX, zE, zH] := fun q h1 h2 h3 => by
    rw [hc₁]; exact auto stLoad_other
  have e1E : c₁.nreg zE = rs[i].1 := by rw [hc₁]; grind
  have e1H : c₁.nreg zH = rs[i].2.1 := by rw [hc₁]; grind
  have e1kE : c₁.nreg kE = pK0 J := by
    rw [auto k1]; omega
  have e1kH : c₁.nreg kH = 0 := by
    rw [auto k1]; omega
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC :=
    auto k1
  refine IRS.seq (auto callOff_irs hI₁ (E.ctxW' hI₁)
    _ _
    (by rw [e1kE]; exact hpKn) (by rw [e1E]; exact hpw.1) (by rw [E.gw' hI₁]; exact (corr_right0 J E.hP hNF.1.2.1 hNF.1.1).hg)
    (by rw [e1kE, e1kH]; exact hpKp) (by rw [e1E, e1H]; exact hpw.2.1)
    (by grind [pK0]) (by rw [e1E, e1H]; exact hpw.2.2)) ?_
  rintro c₂ hI₂ hA₂ - ⟨b2, -, k2, hal2, hm2⟩
  rw [E.gw' hI₁, e1kE, e1kH, e1E, e1H] at b2
  have hb2 : BitIs c₂ zO (Lst J < P.soff J rs[i]) := by
    rw [show off J.whole.model.W.n (gW J : ℝ) (J.whole.model.key P.sheared ⟨pK0 J, 0⟩)
        = Lst J from (show P.offK J (pK0 J) 0 = Lst J by
          rw [show P.offK J (pK0 J) 0 = J.oW (((pK0 J : ℕ) : ℝ) + 0) by
              unfold Polygon.offK Merge.Junction.oW; rfl]; unfold pK0; omega)] at b2
    exact b2
  have k12 : agreesOn q c₂ c, bandOf q ∉ oracleBands → q ≠ zX → q ≠ zE → q ≠ zH → q ≠ zO → q ≠ zO + 1 →
      q ≠ ALLOC := by grind
  have hm12 : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun a ha => by
    grind
  -- the registers of the state, kept so far
  have keepS : agreesOn q c₂ c, (LblR kN kL q ∨ q = aF ∨ q = sP) := by
    intro_q_2
    refine k12 q (not_oracle_sw (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | (grind) | (intro h; subst h; unfold LblR at hq; simp [kN, kL, aF, sP, zX, zE, zH, zO, sw] at hq)
  have fr12 : agreesOn r c₂ c, bandOf r ∉ oracleBands → ¬ WS r → r ≠ ALLOC :=
    by grind
  -- 3. the test
  refine IRS.ite (K := 82) (fun h => ?_) fun h => ?_
  · -- the stop lies beyond the key
    rw [(E.hK.fix hI₂).1] at h
    have hgt : Lst J < P.soff J rs[i] := hb2.2.1 (by have := hb2.1; omega)
    exact IRS.skip hI₂ ⟨stI_congr ⟨sN, sP2, sPl, sAt, sLen, sLab, sReg, aF1, aFi⟩ keepS,
      by grind, fun _ => auto keepS sP, fr12,
      by omega, hm12⟩
  · -- the stop lies at the key
    rw [(E.hK.fix hI₂).1] at h
    have hat : P.soff J rs[i] = Lst J := by
      have : ¬ Lst J < P.soff J rs[i] := fun hh => h (by have := hb2.2.2 hh; omega)
      linarith
    have hi1 : i ≤ 1 := by
      by_contra h2
      have := auto stops_two E.hP hNF hst (i := 0)
      grind
    have hax := auto hAR i
    rw [auto getD_d5] at hax
    obtain ⟨xa, xn, xl, xm, -⟩ := hax
    have haux' := haux i hi
    rw [getD_d5 hi, auto getD_d5] at haux'
    obtain ⟨ax1, -, axn, axl, axm, -⟩ := haux'
    -- the auxiliary record
    have sP2' : c₂.nreg sP = i := auto keepS sP
    have aB2 : c₂.nreg aB = c.nreg aB := auto k12 _ (nob _ (by norm_num)) (by simp [aB, zX, sw])
      (by simp [aB, zE, sw]) (by simp [aB, zH, sw]) (by simp [aB, zO, sw]) (by simp [aB, zO, sw])
    refine IRS.seq (K₁ := 11) (K₂ := 70 + 1) (IRS.block stAux hI₂ (auto stAux_ok _ _ (E.hK.fix hI₂).2.1)) ?_ |>.mono
      (by simp) fun _ h => h
    rintro c₃ hI₃ - - hc₃
    obtain ⟨v3A, v3N, v3L, v3M⟩ := stAux_val c₂.nmem c₂.nreg (E.hK.fix hI₂).2.1
    have mm : ∀ k, k < 5 → c₂.nmem (c.nreg aB + 5 * i + k) = c.nmem (c.nreg aB + 5 * i + k) :=
      fun k hk => auto hm12
    have e3A : c₃.nreg zA = (ax[i]'(by omega)).1 := by
      rw [hc₃]; show regB _ _ _ _ = _; rw [v3A, aB2, sP2', ← xa]
      simpa using auto mm 0
    have e3N : c₃.nreg zN = (ax[i]'(by omega)).2.1 := by
      rw [hc₃]; show regB _ _ _ _ = _; rw [v3N, aB2, sP2', ← xn]; exact auto mm 1
    have e3L : c₃.nreg zL = (ax[i]'(by omega)).2.2.1 := by
      rw [hc₃]; show regB _ _ _ _ = _; rw [v3L, aB2, sP2', ← xl]; exact auto mm 2
    have e3M : c₃.nreg zM = (ax[i]'(by omega)).2.2.2.1 := by
      rw [hc₃]; show regB _ _ _ _ = _; rw [v3M, aB2, sP2', ← xm]; exact auto mm 3
    have k3 : keeps c₃ c₂ [zX, zA, zN, zL, zM] :=
      fun q h1 h2 h3 h4 h5 => by rw [hc₃]; exact auto stAux_other
    have keep3 : agreesOn q c₃ c₂, (LblR kN kL q ∨ q = aF ∨ q = sP) := by
      intro_q_2
      refine k3 q ?_ ?_ ?_ ?_ ?_ <;>
        (intro h; subst h; unfold LblR at hq; simp [kN, kL, aF, sP, zX, zA, zN, zL, zM, sw] at hq)
    have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC :=
      k3 _ (by simp [ALLOC, zX, sw]) (by simp [ALLOC, zA, sw]) (by simp [ALLOC, zN, sw])
        (by simp [ALLOC, zL, sw]) (by simp [ALLOC, zM, sw])
    -- the labels
    refine IRS.seq (K₁ := 70) (K₂ := 1) (auto stLabs_irs hI₃ E.hK (by
        rw [keep3 kN (Or.inl (Or.inl rfl)), keepS kN (Or.inl (Or.inl rfl))]; omega)) ?_
    rintro c₄ hI₄ hA₄ - ⟨n4, l4, a4, f4, m4⟩
    -- advance the pointer
    have sP4 : c₄.nreg sP = i := by
      rw [f4 _ (by simp [LblR, kN, kL, sP, sw]) (by simp [aF, sP, sw]), auto keep3 sP,
        sP2']
    have k1₄ := (E.hK.fix hI₄).2.1
    refine (IRS.instr1 (i := .addN sP sP K1) hI₄ ⟨iscr_sw (by simp [sP, sw]) (by simp [sP, sw]),
      by omega⟩).mono le_rfl ?_
    rintro c₅ hc₅
    have f5 : keeps c₅ c₄ [sP] := fun q hq => by
      rw [hc₅]; simp [regI, upd_other _ _ _ hq]
    have v5 : c₅.nreg sP = i + 1 := by rw [hc₅]; simp [regI, sP4, k1₄]
    have hm5 : c₅.nmem = c₄.nmem := by grind
    -- the label list
    have hlab5 : c₅.lblOf kN kL = c₄.lblOf kN kL :=
      lblOf_congrK fun q hq => f5 q (by unfold LblR at hq; simp only [kN, kL, sP, sw] at hq ⊢; omega)
    rw [show c₃.lblOf kN kL = c.lblOf kN kL by
        rw [lblOf_congrK fun q hq => keep3 q (Or.inl hq), lblOf_congrK fun q hq => keepS q (Or.inl hq)]] at l4
    have e3A' : c₃.nreg zA = 1 ↔ (ax[i]'(by omega)).1 = 1 := by omega
    have aF3 : c₃.nreg aF = c.nreg aF := by
      rw [auto keep3 aF, auto keepS aF]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by grind,
      fun r hr hws hra => ?_, ?_, fun a ha => ?_⟩
    · rw [f5 _ (by simp [kN, sP, sw])]; omega
    · omega
    · omega
    · grind
    · rw [hlab5, l4, v5]
      split_ifs
      · have := labAdd_len (c.lblOf kN kL) (c₃.nreg zN) (c₃.nreg zL) (c₃.nreg zM); omega
      omega
    · intro j hj v hv
      rw [hlab5, l4]
      rw [v5] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · have := sLab j h' v hv
        split_ifs
        · exact labAdd_old this
        omega
      · rw [auto getD_d5'] at hv
        unfold axLabs at hv
        by_cases ha : (ax[i]'(by omega)).1 = 1
        · rw [ite_eq_left ha] at hv
          rw [ite_eq_left (e3A'.2 ha), e3N, e3L, e3M]
          refine labAdd_new (by omega) ?_
          simp only [List.mem_append] at hv
          rcases hv with hv | hv
          · split_ifs at hv with hh
            · exact Or.inl ⟨hh, by simpa using hv⟩
            · simp at hv
          · split_ifs at hv with hh
            · exact Or.inr ⟨hh, by simpa using hv⟩
            · simp at hv
        · rw [ite_eq_right ha] at hv; simp at hv
    · intro v hv
      rw [hlab5, l4] at hv
      split_ifs at hv with ha
      · rcases labAdd_mem hv with hv | ⟨h0, rfl⟩ | ⟨h1, rfl⟩
        all_goals grind
      grind
    · rw [f5 _ (by simp [aF, sP, sw]), a4]
      split_ifs
      all_goals omega
    · rw [f5 _ (by simp [aF, sP, sw]), a4, v5]
      by_cases ha : c₃.nreg zA = 1
      · rw [ite_eq_left ha]
        refine ⟨fun _ => ⟨i, by omega, ?_⟩, fun _ => rfl⟩
        rw [auto getD_d5']; omega
      · rw [ite_eq_right ha, aF3, aFi]
        constructor
        all_goals grind [getD_d5']
    · -- the frame
      grind
    · have := auto f5 ALLOC
      omega
    · rw [hm5, m4, show c₃.nmem = c₂.nmem by grind]; exact hm12 a ha
