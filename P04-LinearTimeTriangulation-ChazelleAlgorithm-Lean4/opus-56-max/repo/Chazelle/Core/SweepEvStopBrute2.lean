module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopBrute

/-!
# The sweep (WP-D), stage 2: the brute-force shot at `N₁`, the run

**`bruteTask : BruteTask`** (program `stbProg`, see `SweepEvStopBrute`).
-/

namespace Chazelle.Core.SweepEv

open Set SweepIo SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
/-- **Task B: the brute-force shot at `N₁`.** -/
theorem bruteTask : BruteTask := by
  refine ⟨stbProg, stbK, ?_⟩
  intro sh Bs F X Ok P W c₀ c J N₁ N₂ E hI s hs hsl hzC hz1 hz2 hzt hd hroom
  have hP : J.left.P.Simple := E.hP
  have hNF := E.hNF₁
  have hcost := stb_cost N₁.arcs.length N₁.nChords (F (c₀.nreg (sw 5))) (arcsTask J.left P.sheared N₁ hP hNF)
  have_nb
  obtain ⟨pv, p1, p2, p3, p4, p5, po⟩ := stbPre_val c.nmem c.nreg
  refine (IRS.seq
    ((IRS.block stbPre hI (stbPre_ok _ _)).mono (by simp [stbPre]) fun _ h => h) ?_).mono
    hcost fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  have eA1 : regB c.nmem stbPre c.nreg ALLOC = c.nreg ALLOC :=
    po _ (by unfold StbPreW; simp [ALLOC, sw, qD, accA])
  -- the chain context of `C₁` at `sw 20`
  obtain ⟨H₀, hJ₀, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, d20, w20, -⟩ := hst
  refine IRS.seq (auto bLoop_irs hI₁ E.hK ((chainCtx_of E.hG E.hWh hP hJ₀ E.hJWF d20 w20).transport
        (auto hI₁.hin) (hI₁.hm) hI₁.hA) hP hNF (E.hNW₁.transport (hI₁.hm)) (auto hI₁.hin)
    hI₁.hA) ?_
  rintro c₂ hI₂ hA₂ hA₂' hBW
  obtain ⟨w1, w2, -, w4, -, w6, w7, w8, w9⟩ := hBW
  simp only at w1 w6 w7 w8 w9 hA₂ hA₂'
  rw [eA1] at w1 w6 w7 w8 hA₂ hA₂'
  have keep : ∀ j, j < 10000 → ¬ BSet (sw j) →
      c₂.nreg (sw j) = regB c.nmem stbPre c.nreg (sw j) := by grind
  obtain ⟨md1, md2, md3, md4⟩ := E.md hI₂
  obtain ⟨-, -, -, ⟨H, hCD, hreg⟩, -⟩ := E.ctx1' hI₂
  have hss := auto symShot_irs (Mod := fun _ => J.left) E.hsh E.hBs E.hXl hI₂ E.hK E.hG E.hWh E.hX E.hcap E.hOk₁
    ⟨md3, by rwa [← md4], md2, md1⟩ hreg (E.ctx1' hI₂) (by
      intro j hj
      rw [w4] at hj
      rw [w1, w7 j hj]
      exact nArc_piece hP hNF E.hsg₁ hj) _ (by
      refine symPtIn_copy hs ?_ ?_ ?_
      · grind
      · rw [show sO + 1 = sw 3232 from rfl, auto keep 3232]
        grind
      · grind) hsl rfl (auto mem_dom_of J.left) hz1 hz2 hzt
    (auto accOK_init) (by rw [(E.hK.fix hI₂).1]; omega) rfl rfl
    _
    (by rw [w4]; omega)
  rw [w4] at hss
  refine IRS.seq hss ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨L', hacc', hL', hcomp, k3, hA3⟩
  rw [show c₂.nreg qD = c.nreg brOD by
      rw [show qD = sw 3212 from rfl, auto keep 3212]
      grind] at hacc' hL' hcomp
  refine (IRS.block stbPost hI₃ (stbPost_ok _ _)).mono (by simp [stbPost]) ?_
  rintro c' rfl
  obtain ⟨qv, q0, q1, q2, q3, qo⟩ := stbPost_val c₃.nmem c₃.nreg
  unfold BruteOut
  simp only
  set σ := dirOf (c.nreg brOD) with hσ
  set z := s.eval P.sheared with hzd
  -- the exit point lies on the arcs
  have hexit : J.left.FreeAt z σ → rayPt z σ (J.left.hitParam z σ) ∈
      ShotList.loSet J.left.model P.sheared c₂.nmem (c₂.nreg SweepIo.bBase) N₁.arcs.length [] := by
    intro hf
    obtain ⟨p, t, hp, ht0, ht1, ⟨j, hj, hin⟩, hpt⟩ :=
      exit_in_arcs J.left hP hNF (SweepPrim.dirOf_cases _) hzt hf
    refine ⟨p, t, hp, ht0, ht1, ⟨j, hj, ?_⟩, by grind, hpt.symm⟩
    rw [w1, w7 j hj]
    obtain ⟨⟨hps, -⟩, ⟨hpe, -⟩⟩ := auto arc_end_facts
    unfold_nArc
    omega
  have hmem : J.left.FreeAt z σ → J.left.hitParam z σ ∈ L' := by grind
  obtain ⟨f1, f0, fs⟩ := hacc'
  refine ⟨by omega, fun h1 => ?_, fun hf => ?_, fun a ha => ?_, ?_, ?_⟩
  · rw [q0] at h1
    obtain ⟨τ, hτ, hmin, -, hpp, he, hpos, hrec⟩ := fs h1
    rcases hL' with rfl | ⟨τ₀, rfl, hτ0, hon⟩
    · grind
    · have eτ : τ = τ₀ := by simpa using hτ
      subst eτ
      refine ⟨τ, hτ0, hon, by grind, by grind,
        by grind, ?_, fun hf => ?_⟩
      · refine absRec_transport hrec ?_ ?_ ?_ ?_
        · have := auto q3 0; omega
        · have := auto q3 1; omega
        · have := auto q3 2; omega
        · have := auto q3 3; omega
      · grind
  · rw [q0]
    have hne : L' ≠ ∅ := by grind
    grind
  · grind
  · rw [auto qo]; omega
  · intro r hr hb hra
    unfold BrR at hb
    by_cases hp : StbPostW r
    · have hr4 : 244001 ≤ r ∧ r ≤ 244005 := by
        unfold StbPostW brF at hp; unfold sw at hp hb; omega
      obtain ⟨i, hi, rfl⟩ : ∃ i, i < 5 ∧ r = sw 4001 + i :=
        ⟨r - 244001, by grind⟩
      have esv : stbSv + i = sw (3990 + i) := by unfold stbSv sw; omega
      rw [qv i hi, auto k3 _ _
        _ (by unfold accA stbSv sw; omega)]
      rw [esv, auto keep (3990 + i) _ (by unfold BSet sw; omega), ← esv]
      grind
    · have hb' := hb
      unfold sw at hb'
      rw [qo r hp, auto k3 r hr _ (by unfold accA sw; omega), w9 r hr (by unfold BSet; unfold StbPostW brF at hp; unfold sw at hb hp ⊢; omega) hra]
      exact po r (by unfold StbPreW qD accA; unfold sw at hb ⊢; omega)
