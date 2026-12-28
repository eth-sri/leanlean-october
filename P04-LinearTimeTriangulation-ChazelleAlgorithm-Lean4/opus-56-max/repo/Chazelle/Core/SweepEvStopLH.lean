module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopH

/-!
# The sweep (WP-D), stage 2: a local hit in a chain model (RAM)

`lhRun sh md cd nf nr`: the local hit (the answer stage's (`SweepIo`) `localHit`) of the model whose model descriptor,
chain descriptor, normal form and walk length are in the registers `md, cd, nf, nr`, from the
position in `(lE, lH)` (any code: it is fixed by `hHgt`) in the direction of code `lD`, into an
empty accumulator `accA` (constant model tag).  `lhRun_irs`: the candidates are points of the chain
or of the box on the ray, and under the geometric conditions (the ray in the left sector, the
point not above the top) the direction is free and the first hit is a candidate.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {md cd nf nr E : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The context of a model for the local hit, at registers `md, cd, nf` (`LCtx` with
these registers). -/
structure MCtx (P : Polygon) (W : ℕ) (C : Chain) (N : NF) (E : ℕ) (md cd nf : ℕ) (c : Config) :
    Prop where
  hctx : ChainCtx P W c cd C
  hcd : c.nreg cd = c.nreg md + 1
  hmd : ModelDescAt c.nmem (c.nreg md) P.sheared C.model
  hmwf : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg md)
  hm0 : c.nmem (c.nreg md) = 0
  hNW : NFWithin c.nmem (c.nreg nf) E N
  hE : E ≤ c.nreg ALLOC
  htab : ∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j
  hbig : N.arcs.length < 2 ^ c.nreg TLR
  hTB : E ≤ c.nreg TBR
  hTW : c.nreg TBR + c.nreg TLR ≤ c.nreg ALLOC

/-- The setup of the local hit. -/
def lhSetL (md cd nf nr : ℕ) : List Instr :=
  [.copyN lMD md, .copyN lCD cd, .copyN lNF nf, .copyN lN nr, .constN lT 0, .constN accA 0]

/-- **A local hit** in the model of the registers `md, cd, nf, nr`. -/
def lhRun (sh : Stmt) (md cd nf nr : ℕ) : Stmt :=
  block (lhSetL md cd nf nr) ;; hHgt cd nr ;; localHit sh

/-- The registers of the local-hit run (besides the oracle bands and the allocator). -/
def LHR (r : ℕ) : Prop := (sw 700 ≤ r ∧ r < sw 2200) ∨ (sw 3000 ≤ r ∧ r < sw 3200)

/-- The cost of the local-hit run. -/
def lhRunK (T Fg D : ℕ) : ℕ := 6 + (42030 + localK T Fg (D + 1) D)

attribute [grind =] LHR lhRunK

theorem lhSet_val (m f : ℕ → ℕ) (_hd : DR md) (hc : DR cd) (hn : DR nf)
    (hr : DR nr) :
    regB m (lhSetL md cd nf nr) f lMD = f md ∧ regB m (lhSetL md cd nf nr) f lCD = f cd ∧
    regB m (lhSetL md cd nf nr) f lNF = f nf ∧ regB m (lhSetL md cd nf nr) f lN = f nr ∧
    regB m (lhSetL md cd nf nr) f lT = 0 ∧ regB m (lhSetL md cd nf nr) f accA = 0 ∧
    (∀ q, q ≠ lMD → q ≠ lCD → q ≠ lNF → q ≠ lN → q ≠ lT → q ≠ accA →
      regB m (lhSetL md cd nf nr) f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 => ?_⟩ <;>
    simp only [lhSetL, regB, regI, upd, show lMD = 241100 from rfl, show lCD = 241101 from rfl, show lNF = 241102 from rfl, show lN = 241106 from rfl, show lT = 241107 from rfl, show accA = 242000 from rfl] at * <;>
    grind

/-- **The local-hit run.** -/
theorem lhRun_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {C : Chain} {N : NF}
    (hd : DR md) (hc : DR cd) (hn : DR nf) (hr : DR nr)
    (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hM : MCtx P W C N E md cd nf c) (hPs : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P C.model)
    (hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5)))
    (hdeg : C.model.DegLe (N.F C.model P.sheared) (c₀.nreg (sw 6)))
    (hnr : c.nreg nr = 2 * C.m + 7) {x : WPos} (hxE : c.nreg lE = x.edge)
    (hxH : c.nreg lH = x.hgt) (_hxD : c.nreg lD ≤ 1) (he : x.edge < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n x) (hcl : PosClass C P.sheared x)
    (hy : |(C.model.pos P.sheared x).2| < C.radius)
    (hon : C.model.pos P.sheared x ∈ C.set ∨
      |(C.model.pos P.sheared x).1| = C.radius)
    (hroom : c.nreg ALLOC + lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) ≤ W) :
    IRS P W c₀ (lhRun sh md cd nf nr) c
      (lhRunK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) (fun c' =>
      ∃ L', AccOK P accA (fun _ => C) C.radius (C.model.pos P.sheared x)
          (dirOf (c.nreg lD)) L' c' ∧
        (∀ τ ∈ L', 0 < τ ∧ C.OnCB (rayPt (C.model.pos P.sheared x) (dirOf (c.nreg lD)) τ)) ∧
        ((sideLeft C.model.W x.edge (C.model.param P.sheared x)
            (rayPt (C.model.pos P.sheared x) (dirOf (c.nreg lD)) 1) ∧
          (C.model.pos P.sheared x).2 ≤ C.top.2) →
          C.FreeAt (C.model.pos P.sheared x) (dirOf (c.nreg lD)) ∧
            C.hitParam (C.model.pos P.sheared x) (dirOf (c.nreg lD)) ∈ L') ∧
      EFr LHR c c') := by
  set_Fg
  unfold lhRun lhRunK at *
  have hDR : ∀ r, DR r → bandOf r ∉ oracleBands ∧ r ≠ ALLOC ∧ ¬ LHR r ∧ 240000 ≤ r ∧ r < 250000 :=
    fun r h => by
      unfold DR at h
      refine ⟨not_oracle_sw (by omega) (by omega), by grind, ?_, by grind⟩
      grind
  -- 1. the setup
  refine IRS.seq
    ((IRS.block _ hI (by
      simp only [lhSetL, okB, okI]
      grind)).mono (by simp [lhSetL]) fun _ h => h) ?_
  rintro c₁ hI₁ hA₁ hA₁' hc₁
  obtain ⟨v1, v2, v3, v4, v5, v6, vo⟩ := lhSet_val c.nmem c.nreg hd hc hn hr
  have r1 : ∀ r v, regB c.nmem (lhSetL md cd nf nr) c.nreg r = v → c₁.nreg r = v :=
    fun r v h => by rw [hc₁]; omega
  have_m1
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := r1 _ _ (auto vo)
  have keep1 : keeps c₁ c [lMD, lCD, lNF, lN, lT, accA] := by grind
  have kD : agreesOn r c₁ c, DR r := fun r h => by
    exact auto keep1 r
  have s1D := auto keep1 lD
  refine IRS.seq (K₁ := 42030) (K₂ := localK T Fg (D + 1) D)
    (hHgt_irs hc hr hI₁ hK (auto hM.hctx.transport (kD cd hc)) (by grind) (by rw [auto keep1 lE]; omega) (by
      rw [auto keep1 lH]; omega) he hpp hcl hy (by omega) (by grind)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨k, s2E, s2H, hkl, hkh, hkpar, hkpos, hkpp, k2, hA₂''⟩
  set xs : WPos := ⟨x.edge, k + 1⟩ with hxs
  have k2s : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → r ≠ lH → (r < sw 720 ∨ sw 726 < r) := fun r h1 h2 h3 h4 =>
    auto k2 r (not_oracle_sw h1 h2)
  have s2T : c₂.nreg lT = 0 := by
    grind
  have s2MD : c₂.nreg lMD = c.nreg md := by
    grind
  have s2CD : c₂.nreg lCD = c.nreg cd := by
    grind
  have hTBR₂ : c₂.nreg TBR = c.nreg TBR := by
    grind
  have hTLR₂ : c₂.nreg TLR = c.nreg TLR := by
    grind
  have hTLRc : c.nreg TLR = T := auto hI.hin
  have mem2 : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := by grind
  have hA2 : c.nreg ALLOC ≤ c₂.nreg ALLOC := by omega
  have hL₂ : LCtx P W C N E c₂ :=
    { hG := hG
      hWh := hWh
      hctx := by
        refine auto hM.hctx.transport
      hcd := by grind [MCtx.hcd]
      hmd := by
        rw [s2MD]
        rcases hM.hmd with ⟨h0, H, C', hC', hMC⟩ | ⟨h1, -⟩
        · obtain ⟨w1, w2, w3⟩ := auto ShotList.modelDesc_keep hM.hmwf hM.hm0
          exact Or.inl ⟨w2, H, C', w3, hMC⟩
        · have := hM.hm0; omega
      hmwf := by
        rw [s2MD]
        rcases hM.hmd with ⟨h0, H, C', hC', hMC⟩ | ⟨h1, -⟩
        · exact (auto ShotList.modelDesc_keep hM.hmwf hM.hm0).1
        · have := hM.hm0; omega
      hm0 := by rw [s2MD, mem2 _ (by have := hM.hmwf.1; omega)]; exact hM.hm0
      hP := hPs
      hNW := by rw [show c₂.nreg lNF = c.nreg nf by
                    grind]; exact (hM.hNW.transport fun b hb => mem2 b (by
        have := hM.hE; omega))
      hE := le_trans hM.hE hA2
      hNF := hNF
      htab := fun j hj => by
        rw [hTLR₂] at hj
        rw [hTBR₂, mem2 _ (by have := hM.hTW; omega)]
        exact hM.htab j hj
      hbig := by rw [hTLR₂]; exact hM.hbig
      hTB := by rw [hTBR₂]; exact hM.hTB
      hTW := by grind [MCtx.hTW] }
  obtain ⟨hAr, hCh⟩ := auto region_bounds
  refine (auto localHit_irs (Mod := fun _ => C) (x := xs)
      hsh hBs hXl hI₂ hK hL₂ hX hcap hOk hsg hAr hCh s2E s2H rfl he hkpp
      _ (by
      rw [hkpos]
      rcases hcl with h | ⟨h6, h6'⟩ | ⟨h6, hz⟩
      · grind
      · rcases hon with h | h
        · grind
        · exfalso
          have hm := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6) _ _ hpp.1 hpp.2.1
          rw [show x.edge - 6 + 6 = x.edge by omega] at hm
          exact SweepStop.not_mem_set_of_abs C h hm
      · rcases hon with h | h
        · grind
        · exfalso
          have hm := C.sideWalk_tour_pt_mem C.sideBeta
            le_rfl (fun _ => rfl) le_rfl one_pos
          rw [show C.model.pos P.sheared x = (C.sideWalk C.sideBeta).sidePt (2 * C.m + 6) 0 by
              show C.model.W.sidePt _ _ = _
              rw [cm_W, h6, hz]] at h
          exact SweepStop.not_mem_set_of_abs C h hm) (auto accOK_init accA) _ rfl rfl).mono
        (by grind) ?_
  rintro c' ⟨⟨L', hacc', -, hL', hgeo⟩, k3, hA₃, m3⟩
  rw [hkpos, show c₂.nreg lD = c.nreg lD by
      grind] at hacc' hL' hgeo
  refine ⟨L', hacc', fun τ hτ => ?_, fun ⟨hsl, htop⟩ => hgeo ?_, ?_⟩
  · rcases hL' τ hτ with h | h
    all_goals grind
  · grind [LHGeo]
  · refine ⟨fun r h1 h2 h3 => ?_, le_trans hA2 hA₃, fun a ha => ?_⟩
    · have hr2 : ¬ ((sw 700 ≤ r ∧ r < sw 2200) ∨ (sw 3000 ≤ r ∧ r < sw 3200)) := h2
      rw [k3 r h1 (fun h => auto hr2) h3,
        auto k2 r h1 fun h => hr2 (by subst h; unfold lH sw; omega), keep1 r (fun h => hr2 (by subst h; unfold lMD sw; omega))
          (fun h => hr2 (by subst h; unfold lCD sw; omega))
          (fun h => hr2 (by subst h; unfold lNF sw; omega))
          (fun h => hr2 (by subst h; unfold lN sw; omega))
          (fun h => hr2 (by subst h; unfold lT sw; omega))
          fun h => hr2 (by subst h; unfold accA sw; omega)]
    grind
