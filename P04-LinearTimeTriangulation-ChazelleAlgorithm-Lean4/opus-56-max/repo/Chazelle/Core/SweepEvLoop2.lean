module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvLoop

/-!
# The sweep (WP-D), stage 3: one iteration of the event loop (RAM, the run)

`iter_irs`: from `LoopInv`, one iteration runs within `iterK` steps and its stages are related by
`IterRel`, given the contracts of the window, the origin enumeration and the next key (in their
forms for the fixed environment).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {r KW KK κO KG : ℕ}

theorem keepR_of (h : (240000 ≤ r ∧ r < 240700) ∨ (242400 ≤ r ∧ r < 242410) ∨
    (242426 ≤ r ∧ r < 242460) ∨ (242480 ≤ r ∧ r < 243000)) : KeepR r := by
  grind

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **One iteration of the event loop.** -/
theorem iter_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) {win key g : Stmt} {orgs : Stmt → Stmt}
 (hgen : GenOK P W c₀ J g KG)
    (hreg : ∀ r, r < N₁.nRegions → (N₁.region r).arcs.length ≤ c₀.nreg (sw 6) + 1)
    (hcount : (keyS P J N₁ N₂).ncard ≤ 4 * N₂.nChords + 2 * N₁.nChords + 9)
    (hwin : ∀ c, IInv W c₀ c → P.PosW J (c.nreg kE) (c.nreg kH) →
      (Lst J : ℝ) ≤ P.offK J (c.nreg kE) (c.nreg kH) → c.nreg ALLOC + KW ≤ W →
      IRS P W c₀ win c KW (WinOut P J N₁ c))
    (horgs : ∀ (od : Stmt) (Kod : ℕ) (Inv : Set ℕ → Config → Prop),
      (∀ (O : Set ℕ) (c : Config), IInv W c₀ c → Inv O c → c.nreg oK < N₂.nChords →
        c.nreg oS ≤ 1 → c.nreg ALLOC + Kod ≤ W →
        IRS P W c₀ od c Kod fun c' => Inv (insert (2 * c.nreg oK + c.nreg oS) O) c' ∧
          (agreesOn r c' c, (LR r ∧ r ≠ oK ∧ r ≠ oS) ∨ ER r) ∧
          (∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → c'.nmem x = c.nmem x)) →
      (∀ (O : Set ℕ) (c c' : Config), Inv O c → (agreesOn r c' c, ¬ LR r) →
        c'.nmem = c.nmem → c'.rmem = c.rmem → c'.rreg = c.rreg → c'.output = c.output →
        Inv O c') →
      ∀ (O : Set ℕ) (c : Config), IInv W c₀ c → Inv O c →
        (∀ i, i < min (c.nreg kN) 4 → c.nreg (kL + i) < N₂.nRegions) →
        (∀ i, i < min (c.nreg gN) 2 → c.nreg (gR + i) < N₂.nRegions) →
        (∀ i, i < c.nreg sC → parOf c i ≤ N₂.nChords) →
        c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC →
        c.nreg ALLOC + ((12 * c₀.nreg (sw 6) + 8) * (Kod + κO) + κO) ≤ W →
        IRS P W c₀ (orgs od) c ((12 * c₀.nreg (sw 6) + 8) * (Kod + κO) + κO)
          (Inv (O ∪ iterO N₂ c)))
    (hkey : ∀ c, IInv W c₀ c →
      P.PosW J (c.nreg kE) (c.nreg kH) →
      (c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH)) →
      (c.nreg wX = 0 → P.PosW J (c.nreg wE) (c.nreg wH)) →
      (∀ i, i < c.nreg sC → P.PosW J (stopE c i) (stopH c i)) →
      (∀ i i', i ≤ i' → i' < c.nreg sC →
        P.offK J (stopE c i) (stopH c i) ≤ P.offK J (stopE c i') (stopH c i')) →
      (∀ i, i + 2 < c.nreg sC →
        P.offK J (stopE c i) (stopH c i) < P.offK J (stopE c (i + 2)) (stopH c (i + 2))) →
      c.nreg sP ≤ c.nreg sC → c.nreg kN ≤ 4 → c.nreg bN ≤ 4 →
      c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC → c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC →
      c₀.nreg ALLOC ≤ c.nreg lB → c.nreg lB + 7 * (c.nreg lC + 1) ≤ c.nreg ALLOC →
      c.nreg ALLOC + KK ≤ W →
      IRS P W c₀ key c KK (KeyOut P J c))
    {c : Config} (hI : IInv W c₀ c) (hL : LoopInv P J N₁ N₂ c₀ c)
    (hroom : c.nreg ALLOC + iterK KW KK κO (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) KG ≤ W) :
    IRS P W c₀ (iter win key orgs sh g) c (iterK KW KK κO (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) KG)
      (fun c' => ∃ cw cs co, IterRel P J N₁ N₂ c cw cs co c') := by
  obtain ⟨rs, ax, hlen, haxl, hrecs, haux, hSok, hword, hauxok, hsize⟩ := hL.stops
  unfold iter iterK at *
  -- 1. the window
  refine IRS.seq (auto hwin c hI hL.key hL.keyL) ?_
  rintro cw hIw hAw hAw' hWO
  have hWO' := hWO
  obtain ⟨rsW, hrsW2, hrsWR, hgK, hgB1, hgB2, harcs, hwX1, hwE, -, hmW, hfrW⟩ := hWO
  refine IRS.seq (K₁ := resetL.length)
    (IRS.block resetL hIw ⟨⟨iscr_sw (by unfold bF sw; omega) (by unfold bF sw; omega), by omega⟩,
      ⟨iscr_sw (by unfold bN sw; omega) (by unfold bN sw; omega), by omega⟩, trivial⟩) ?_
  rintro cs hIs hAs hAs' rfl
  have hrl : resetL.length = 2 := rfl
  set cs := { cw with nreg := regB cw.nmem resetL cw.nreg } with hcsd
  have hsF : cs.nreg bF = 0 := by
    simp only [hcsd, resetL, regB, regI, upd, bF, bN, sw]; simp
  have hsN : cs.nreg bN = 0 := by
    simp only [hcsd, resetL, regB, regI, upd, bF, bN, sw]; simp
  have hsO : keeps cs cw [bF, bN] := fun r h1 h2 =>
    regB_other _ _ _ (by
      intro i hi
      simp only [resetL, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Ne.symm h1
      · exact Ne.symm h2)
  have keepS : agreesOn r cs c, KeepR r := fun r h =>
    (hsO r h.2.2.2.1 h.2.2.2.2.1).trans ((fun r h =>
      auto hfrW r (band_sw_not ⟨h.1, h.2.1⟩) h.2.2.1) r h)
  have hmS : sameBelow (c.nreg ALLOC) cs.nmem c.nmem := by omega
  -- the window registers, kept by the reset
  have sGK : cs.nreg wGK = cw.nreg wGK := hsO _ (by unfold wGK bF sw; omega) (by unfold wGK bN sw; omega)
  have sGB : cs.nreg wGB = cw.nreg wGB := hsO _ (by unfold wGB bF sw; omega) (by unfold wGB bN sw; omega)
  have kTB : cs.nreg cTB = c.nreg cTB := keepS _ (keepR_of (by unfold cTB sw; omega))
  have kaB : cs.nreg aB = c.nreg aB := keepS _ (keepR_of (by unfold aB sw; omega))
  have ksC : cs.nreg sC = c.nreg sC := keepS _ (keepR_of (by unfold sC sw; omega))
  have kkN : cs.nreg kN = c.nreg kN := keepS _ (keepR_of (by unfold kN sw; omega))
  have kgN : cs.nreg gN = c.nreg gN := keepS _ (keepR_of (by unfold gN sw; omega))
  have hauxL : cs.nreg aB + 5 * cs.nreg sC ≤ cs.nreg ALLOC := by
    have := hL.lay5; omega
  -- the gathered arcs
  have hod : ∀ O c', IInv W c₀ c' →
      BatchInv P J N₂ cs (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB)
        (cs.nreg wGK) []) O c' → c'.nreg oK < N₂.nChords → c'.nreg oS ≤ 1 →
      c'.nreg ALLOC + odK (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) KG ≤ W →
      IRS P W c₀ (orgDo sh g) c' (odK (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) KG) (fun c'' =>
        BatchInv P J N₂ cs (ShotList.loSet J.left.model P.sheared cs.nmem (cs.nreg wGB)
          (cs.nreg wGK) []) (insert (2 * c'.nreg oK + c'.nreg oS) O) c'' ∧
        (agreesOn r c'' c', (LR r ∧ r ≠ oK ∧ r ≠ oS) ∨ ER r) ∧
        (∀ x, c'.nreg aB ≤ x → x < c'.nreg aB + 5 * c'.nreg sC → c''.nmem x = c'.nmem x)) := by
    intro O c' hI' hInv hk hs hroom'
    rw [sGK, hgK] at hInv ⊢
    have hmono := orgDoK_mono (Fg := F (c₀.nreg (sw 5))) (KG := KG) (show (regArcs N₁ rsW).length ≤ 2 * ((c₀.nreg (sw 6)) + 1) by
        have := regArcs_length_le
          fun r hr => hreg r (hrsWR r hr)
        have h2 : rsW.length * ((c₀.nreg (sw 6)) + 1) ≤ 2 * ((c₀.nreg (sw 6)) + 1) := Nat.mul_le_mul_right _ hrsW2
        omega)
    exact (auto orgDo_batch E hgen (regArcs_lt E.hNF₁ hrsWR) _
      _ (fun k hk' => by exact harcs k hk') (by
        have := hL.lay1; have := hL.lay2; have := hL.lay4; omega) (by
        have := hL.lay1; have := hL.lay2; have := hL.lay4; omega) (by
        have := hL.lay1; have := hL.lay3; omega) hauxL
      (by rw [keepS _ (keepR_of (by unfold kE sw; omega)), keepS _ (keepR_of (by unfold kH sw; omega))]; exact hL.key) O c' hI' hInv hk hs
      (by unfold odK at hroom'; omega)).mono (by unfold odK; omega) fun _ h => h
  refine IRS.seq
    (auto horgs (orgDo sh g) (odK (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) KG) _ hod (fun O c1 c2 h hr hm _ _ _ => auto batch_stable) ∅ cs hIs (auto batch_base)
      (fun i hi => by
        rwd [show ∀ i, i < 4 → cs.nreg (kL + i) = c.nreg (kL + i) from fun i hi =>
            keepS _ (keepR_of (by unfold kL sw; omega))]
        exact auto hL.labR i)
      (fun i hi => by
        rwd [show ∀ i, i < 2 → cs.nreg (gR + i) = c.nreg (gR + i) from fun i hi =>
            keepS _ (keepR_of (by unfold gR sw; omega))]
        exact auto hL.gapR i)
      fun i hi => by
      rw [ksC, ← hlen] at hi
      have hA := auto haux i
      have hok := (hauxok i hi).2.2.2.2.2.2.1
      unfold parOf
      rw [kaB, hmS _ (by have := hL.lay5; omega)]
      omega) ?_
  rintro co hIo hAo hAo' hBo
  rw [Set.empty_union] at hBo
  have hBo' := hBo
  obtain ⟨hregO, hAO, A, hBA⟩ := hBo
  have keepOC : agreesOn r co c, KeepR r := fun r h => ((fun r h =>
      hregO r (band_sw_not ⟨h.1, h.2.1⟩) h.2.2.2.2.2.1 h.2.2.2.2.2.2
        (by have := h.1; unfold ALLOC; omega)) r h).trans (keepS r h)
  have hmO : ∀ x, cs.nreg cTB + 6 * N₂.nChords ≤ x → x < c.nreg ALLOC → co.nmem x = c.nmem x :=
    fun x h1 h2 => (auto hBA.memT x _ (Or.inr h1)).trans (hmS x h2)
  -- registers at `co`
  have oaB : co.nreg aB = c.nreg aB := keepOC _ (keepR_of (by unfold aB sw; omega))
  have osC : co.nreg sC = c.nreg sC := keepOC _ (keepR_of (by unfold sC sw; omega))
  have osB : co.nreg sB = c.nreg sB := keepOC _ (keepR_of (by unfold sB sw; omega))
  have olB : co.nreg lB = c.nreg lB := keepOC _ (keepR_of (by unfold lB sw; omega))
  have nW : agreesOn r co cw, (r = wX ∨ r = wE ∨ r = wH) := fun r hr => by
    rw [hregO r (band_sw_not (by unfold wX wE wH sw at hr; omega))
      (by unfold OrgR CandR BestR LblR bF bE bH bN bL; unfold wX wE wH sw at hr; unfold sw; omega)
      (by unfold LR oK oS; unfold wX wE wH sw at hr; unfold sw; omega)
      (by unfold wX wE wH sw at hr; unfold ALLOC; omega)]
    exact hsO r (by unfold wX wE wH sw at hr; unfold bF sw; omega)
      (by unfold wX wE wH sw at hr; unfold bN sw; omega)
  have hstopM : ∀ i, i < c.nreg sC → stopE co i = stopE c i ∧ stopH co i = stopH c i := by
    intro i hi
    have := hL.lay4; have := hL.lay1; have := hL.lay2
    unfold stopE stopH
    rw [osB, auto hmO, auto hmO]
    omega
  have hoff : ∀ i, i < c.nreg sC → P.offK J (stopE co i) (stopH co i) = stopOff P J c i :=
    fun i hi => by rw [(hstopM i hi).1, (hstopM i hi).2]; rfl
  -- the room of the log
  refine (auto hkey co hIo (by rw [keepOC _ (keepR_of (by unfold kE sw; omega)), keepOC _ (keepR_of (by unfold kH sw; omega))]; exact hL.key) (fun h => by
      obtain ⟨⟨j, hj⟩, -⟩ := hBA.bAcc h
      exact (hBA.acc _ hj).2.2.2.2.2.2.2.1)
    (fun h => by rw [auto nW, auto nW]; rw [nW _ (Or.inl rfl)] at h; exact (hwE h).1)
    (fun i hi => by
      rw [osC] at hi
      rw [(hstopM i hi).1, (hstopM i hi).2]
      have hi' : i < rs.length := by omega
      obtain ⟨r1, r2, -⟩ := hrecs i hi'
      unfold stopE stopH; rw [r1, r2]
      exact (hword _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi')).1)
    (fun i i' h1 h2 => by
      rw [osC] at h2; rw [auto hoff i, hoff i' h2]; exact hL.sorted i i' h1 h2)
    (fun i h => by
      rw [osC] at h; rw [auto hoff i, hoff (i + 2) h]; exact hL.two i h)
    (by rw [keepOC _ (keepR_of (by unfold sP sw; omega)), osC]; exact hL.ptr) (by rw [keepOC _ (keepR_of (by unfold kN sw; omega))]; exact hL.labN) hBA.fN
    (by rw [osB, osC]; have := hL.lay4; omega) _
    (by rw [olB]; have := hL.lay1; have := hL.tab0; omega) (by
      have hm := hL.meas
      have h2 := hL.lay2; have h4 := hL.lay4
      rw [olB, keepOC _ (keepR_of (by unfold lC sw; omega))]
      have : c.nreg lC + 1 ≤ logCap N₁ N₂ := by unfold logCap; omega
      omega)).mono le_rfl ?_
  intro c' hK
  exact ⟨cw, cs, co, hWO', hAw, ⟨rfl, hsF, hsN, hsO⟩, hBo', hK⟩
