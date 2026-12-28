module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvRunCost

/-!
# The sweep (WP-D), stages 2–3: the run steps (`RunTask`)

`runTask_of`: the run steps `prep ; mk2 sh ; start ; while (dF < K1) iter` meet `RunTask`, given
the contracts of the pieces (genuineness, stage 2, window, origin enumeration, next key,
preparation, start, step, done, arcs per region, number of keys).
-/

namespace Chazelle.Core.SweepEv

open Set Machine SweepIo SweepRam

@[expose] public section

/-- **The run steps.** -/
def runProg (prep start win key : Stmt) (mk2 orgs mkG : Stmt → Stmt) (sh : Stmt) : Stmt :=
  prep ;; mk2 sh ;; start ;; .whileLtN dF K1 (iter win key orgs sh (mkG sh))

/-- **The run steps meet `RunTask`.** -/
theorem runTask_of (hGen : GenTask) (hStop : StopTask) (hWin : WinTask) (hOrgs : OrgsTask)
    (hKey : KeyTask) (hPrep : PrepTask) (hL0 : LoopStartTask) (hL1 : StepTask) (hL2 : DoneTask)
    (hRA : RegArcsTask) (hC : CountTask) : RunTask := by
  obtain ⟨mkG, κG, hG⟩ := hGen
  obtain ⟨mk2, κS, hS⟩ := hStop
  obtain ⟨win, κW, hW⟩ := hWin
  obtain ⟨orgs, κO, hO⟩ := hOrgs
  obtain ⟨key, κK, hK⟩ := hKey
  obtain ⟨prep, κP, hPr⟩ := hPrep
  obtain ⟨start, κS0, hSt⟩ := hL0
  refine ⟨runProg prep start win key mk2 orgs mkG,
    fun D => runA D (κW D) (κG D) κO κK κP (κS D) (κS0 D), ?_⟩
  intro sh Bs F X Ok P W c₀ J N₁ N₂ E hwb hroom
  have hI0 : IInv W c₀ c₀ := ⟨hwb, by omega, le_rfl, by omega, fun _ _ => rfl⟩
  beta_reduce at hroom ⊢
  obtain ⟨hfin0, hcnt0⟩ := hC P J N₁ N₂ E.hP E.hNF₁ E.hNF₂
  have hcnt : (keyS P J N₁ N₂).ncard ≤ 4 * N₂.nChords + 2 * N₁.nChords + 9 := hcnt0
  have hsum := auto run_cost (D := c₀.nreg (sw 6))
    (K' := N₁.nChords + N₂.nChords + 1) (n := (keyS P J N₁ N₂).ncard) (κWD := κW (c₀.nreg (sw 6))) (κO := κO) (κK := κK) (κP := κP) (κSD := κS (c₀.nreg (sw 6)))
    (κS0D := κS0 (c₀.nreg (sw 6)))
    (KG := κG (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)) rfl E.hTLR _
    _ rfl
  refine IRS.mono (IRS.seq (auto hPr sh Bs F X Ok P W c₀ c₀ J N₁ N₂ E hI0 E.hTA.symm) ?_)
    hsum fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' hPO
  refine IRS.seq (auto hS sh Bs F X Ok P W c₀ c₁ J N₁ N₂) ?_
  rintro c₂ hI₂ hA₂ hA₂' hSO
  refine IRS.seq (auto hSt sh Bs F X Ok P W c₀ c₁ c₂ J N₁ N₂) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨hL3, -⟩
  refine (auto loop_irs
    (fun c hIc hLc hr => auto iter_irs E (hG sh Bs F X Ok P W c₀ J N₁ N₂ E) (hRA J.left P.sheared N₁ (c₀.nreg (sw 6)) E.ctx1.2.2.2.2.1 E.hNF₁ E.hdeg₁)
      hcnt
      (fun c hIc hpos hL hr => auto hW sh Bs F X Ok P W c₀ c J N₁ N₂)
      (hO sh Bs F X Ok P W c₀ J N₁ N₂ E)
      fun c hIc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
        auto hK sh Bs F X Ok P W c₀ c J N₁ N₂)
    (fun c cw cs co c' h1 h2 h3 => auto hL1 sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c')
    (fun c cw cs co c' h1 h2 h3 => auto hL2 sh Bs F X Ok P W c₀ J N₁ N₂ c cw cs co c')
    hfin0 hI₃ (E.hK.fix hI₃).2.1).mono le_rfl ?_
  exact fun c' h => h.2
