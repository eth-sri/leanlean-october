module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvGenR

/-!
# The sweep (WP-D), stage 3: the genuineness check (task A)

`mkG sh`: from the arrival position `(eA + 1, eA + 2)` of the hit `w = rayPt a σ τ` of the model
of `C₁`:

1. the inputs of the answer stage's (`SweepIo`) local hit (`gSetL`): the model and chain descriptors of `C₁`, its
   normal form `N₁`, the position, the reverse direction code `1 - oD`, the walk length, an empty
   accumulator;
2. a positive height code naming the height of the position (`gHgt`: normalisation, and at a
   vertex the code of its symbolic point);
3. the local hit (`localHit sh`): the first hit `h` of the reverse ray from `w` (the least of its
   candidates, `lh_min`), with its abscissa record at `accA + 4`;
4. the comparison of the abscissas of `h` and `a` (`gCmp`): the hit is genuine iff `h` lies beyond
   `a` (`genuine_iff_abs`).

**`genTask : GenTask`**, cost `κGen D · (F γ + TLR + 1)`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim SweepRam
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Chain (sideLeft)

@[expose] public section

/-! ## The program -/

/-- The comparison of the abscissas of the reverse hit (`accA + 4`) and the origin (`oAbsA`):
direction code `0` (`σ = -1`): genuine iff `a.1 < h.1`; code `1`: iff `h.1 < a.1`. -/
def gCmp : Stmt :=
  .ifLtN oD K1 (callAbsCmp oAbsA (accA + 4) cG) (callAbsCmp (accA + 4) oAbsA cG)

/-- **The genuineness check.** -/
def mkG (sh : Stmt) : Stmt := block gSetL ;; gHgt ;; localHit sh ;; gCmp

/-- The cost of the check. -/
def genK (Fg D T : ℕ) : ℕ := 9 + (42030 + (localK T Fg (D + 1) D + (269 + 2)))

/-- The constant of the cost bound. -/
def κGen (D : ℕ) : ℕ := localK 0 0 (D + 1) D + 16 * (3 * (D + 1) + 1) + 50000

attribute [grind =] genK κGen

theorem localK_lin (T Fg Da Dc : ℕ) :
    localK T Fg Da Dc = localK 0 0 Da Dc + 5500 * T + (3 * Da + 1) * (16 * Fg) := by
  unfold localK lh1K shotOfferK ShotList.shotCost
  ring

theorem genK_le (Fg D T : ℕ) : genK Fg D T ≤ κGen D * (Fg + T + 1) := by
  unfold genK κGen
  rw [localK_lin]
  grind

theorem dirOf_pm (v : ℕ) : dirOf v = 1 ∨ dirOf v = -1 := by
  grind [dirOf]

/-! ## The contract -/

section exec

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
/-- **The genuineness check meets its contract.** -/
theorem genOK_mkG (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) :
    GenOK P W c₀ J (mkG sh) (κGen (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)) := by
  intro c₁ a σ τ hI₁ hroom hD hσ habs haR hav ha₁ hτ he hpp harr
  set_Fg
  have hgk : 9 + (42030 + (localK T Fg (D + 1) D + (269 + 2))) ≤ κGen D * (Fg + T + 1) :=
    genK_le Fg D T
  have_hσ_4
  have hW3 : P.n + 3 ≤ W := by have := E.hWh; grind
  -- the geometry of the hit
  have hay : |a.2| < J.left.radius := by
    exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set haR).2 J.right.coordBound_lt_radius
  set x : WPos := ⟨c₁.nreg (eA + 1), c₁.nreg (eA + 2)⟩ with hxd
  set w := rayPt a σ τ with hwd
  have hw2 : w.2 = a.2 := rfl
  obtain ⟨hposx, hcl, hloc, hwD⟩ := auto arr_facts he hpp harr
  have hrev : dirOf (1 - c₁.nreg oD) = -σ := by
    grind [dirOf]
  -- 1. the inputs of the local hit
  refine (IRS.seq (K₁ := 9)
    ((IRS.block gSetL hI₁ (gSet_ok _ _ (Nat.zero_le _))).mono (by simp [gSetL])
      fun _ h => h) ?_).mono (by omega) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' hc₂
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := gSet_val c₁.nmem c₁.nreg
  have g2 : agreesOn q c₂ c₁, (q < 241100 ∨ 241107 < q) → q ≠ accA := fun q h h' => by
    rw [hc₂]; grind
  have r2 : ∀ r, ∀ v, regB c₁.nmem gSetL c₁.nreg r = v → c₂.nreg r = v := fun r v h => by
    rw [hc₂]; omega
  have s2D : c₂.nreg lD = 1 - c₁.nreg oD := by rw [auto r2, (E.hK.fix hI₁).2.1]
  have s2N : c₂.nreg lN = 2 * J.left.m + 7 := by
    rw [auto r2, (E.hM.fix hI₁).n1, WalkEmbed.cm_n]
  refine IRS.seq
    (gHgt_irs hI₂ E.hK (E.ctx1' hI₂) (by grind) (auto r2) (auto r2) he hpp hcl
      (by grind) (by omega) (by omega)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨k, s3E, s3H, hkl, hkh, hkpar, hkpos, hkpp, k3, hA₃'', m₃⟩
  set xs : WPos := ⟨x.edge, k + 1⟩ with hxs
  have k3' : agreesOn r c₃ c₂, r ≠ lH → 241000 ≤ r → r < 242200 → (r < sw 720 ∨ sw 726 < r) := fun r h1 h2 h3 h4 =>
    auto k3 r (not_oracle_sw (by omega) (by omega))
  have s3T : c₃.nreg lT = 0 := by
    grind
  have s3MD : c₃.nreg lMD = c₃.nreg MD₁ := by
    rw [k3' lMD (by grind) (by grind) (by grind)
      (Or.inr (by grind)), auto r2, auto hI₁.hin,
      auto hI₃.hin]
  have s3CD : c₃.nreg lCD = c₃.nreg CD₁ := by
    rw [k3' lCD (by grind) (by grind) (by grind)
      (Or.inr (by grind)), auto r2, auto hI₁.hin,
      auto hI₃.hin]
  have hTBR₃ : c₃.nreg TBR = c₀.nreg TBR := auto hI₃.hin
  have hTLR₃ : c₃.nreg TLR = c₀.nreg TLR := auto hI₃.hin
  have hTA := E.hTBR
  obtain ⟨md1⟩ := E.md hI₃
  have hL₃ : LCtx P W J.left N₁ (c₀.nreg TBR) c₃ :=
    { hG := E.hG
      hWh := E.hWh
      hctx := auto (E.ctx1' hI₃).transport
      hcd := by omega
      hmd := by grind
      hmwf := by grind
      hm0 := by grind
      hP := E.hP
      hNW := by
        rw [show c₃.nreg lNF = c₀.nreg (sw 3) by
            rw [k3' lNF (by grind) (by grind) (by grind)
              (Or.inr (by grind)), auto r2, auto hI₁.hin]]
        exact E.hNT₁.transport (fun b hb => auto hI₃.hm b)
      hE := by have := hI₃.hA; omega
      hNF := E.hNF₁
      htab := fun j hj => by
        rw [hTLR₃] at hj
        rwd [hTBR₃, hI₃.hm]
        exact E.htab j hj
      hbig := by rw [hTLR₃]; exact E.hbig₁
      hTB := by omega
      hTW := by rw [hTBR₃, hTLR₃]; have := hI₃.hA; omega }
  obtain ⟨hAr, hCh⟩ := region_bounds E.hP E.hNF₁ E.hdeg₁
  refine IRS.seq
    ((auto localHit_irs (Mod := fun _ => J.left) (x := xs) (d := 1 - c₁.nreg oD)
      E.hsh E.hBs E.hXl hI₃ E.hK hL₃ E.hX E.hcap E.hOk₁ E.hsg₁ hAr hCh s3E s3H _ he hkpp
      _ _ (auto accOK_init accA) _ rfl rfl _
      (by rw [hTLR₃]; show c₃.nreg ALLOC + localK T Fg (D + 1) D ≤ W; omega)).mono
        (by grind) fun _ h => h) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨⟨L', hacc', -, hL', hgeo⟩, k4, hA₄'', m₄⟩
  -- the reverse hit
  obtain ⟨hfree, hmem⟩ := hgeo (by
      refine ⟨k, rfl, hkl, by grind, ?_, by grind⟩
      rw [hkpos.trans hposx, hrev]
      show sideLeft J.left.model.W x.edge (J.left.model.param P.sheared xs) _
      rw [hkpar]
      exact harr.2.2.2.2)
  rw [hkpos.trans hposx, hrev] at hfree hmem hacc' hL'
  obtain ⟨hf1, hf0, hf⟩ := hacc'
  obtain ⟨τm, hτm, hmin, -, -, -, -, habsH⟩ := hf (by
      by_contra hne
      have h0 : c₄.nreg accA = 0 := by omega
      grind)
  rw [lh_min (by rcases hσ' with h | h <;> grind <;> norm_num) (by grind) (fun t ht => by
        rcases hL' t ht with h | h
        all_goals grind) hfree hmem hτm hmin] at habsH
  obtain ⟨gp⟩ := auto genuine_iff_abs hσ' (auto origin_mem_left_dom E.hP)
  -- the registers of `c₁` at `c₄`
  have keep : agreesOn r c₄ c₁, bandOf r ∉ oracleBands → ¬ GR r → r ≠ ALLOC := by
    intro r h1 h2 h3
    have hGR : ¬ ((sw 700 ≤ r ∧ r < sw 2200) ∨ r = cG ∨ (sw 3000 ≤ r ∧ r < sw 4000)) := h2
    rw [k4 r h1 (fun h => hGR (by unfold LHW at h; unfold cG; unfold sw at h ⊢; omega)) h3,
      auto k3 r h1 fun h => hGR (by subst h; unfold lH sw; omega),
      auto g2 r _ fun h => hGR (by subst h; unfold accA sw; omega)]
  have hD4 : c₄.nreg oD = c₁.nreg oD :=
    keep oD (not_oracle_sw (by unfold oD sw; omega) (by unfold oD sw; omega))
      (by unfold GR oD cG sw; omega) (by unfold oD ALLOC sw; omega)
  have kA : ∀ i, i < 4 → c₄.nreg (oAbsA + i) = c₁.nreg (oAbsA + i) := fun i hi =>
    keep _ (not_oracle_sw (by unfold oAbsA sw; omega) (by unfold oAbsA sw; omega))
      (by unfold GR oAbsA cG sw; omega) (by unfold oAbsA ALLOC sw; omega)
  have habs4 : AbsRec P c₄ oAbsA a.1 J.left.radius :=
    absRec_transport habs (auto kA 0) (auto kA 1) (auto kA 2)
      (auto kA 3)
  have hk1₄ : c₄.nreg K1 = 1 := (E.hK.fix hI₄).2.1
  -- the frame
  have hfin : ∀ c', (agreesOn r c' c₄, bandOf r ∉ oracleBands → r ≠ cG → r ≠ ALLOC) →
      c₄.nreg ALLOC ≤ c'.nreg ALLOC → (sameBelow (c₄.nreg ALLOC) c'.nmem c₄.nmem) →
      EFr GR c₁ c' := fun c' h1 h2 h3 => by
    refine ⟨fun r hr1 hr2 hr3 => ?_, by omega, fun b hb => ?_⟩
    · grind
    · rw [auto h3 b, auto m₄ b, auto m₃ b, show c₂.nmem = c₁.nmem by grind]
  unfold gCmp
  refine IRS.ite (K := 269) (fun hlt => ?_) fun hlt => ?_
  · -- code `0`: `σ = -1`
    have hsn : σ = -1 := by rw [hσ, show c₁.nreg oD = 0 by omega]; rfl
    refine (auto callAbsCmp_irs (o := cG) hI₄ E.hG hW3
      ⟨by unfold oAbsA sw; omega, by unfold oAbsA sw; omega, by unfold accA sw; omega,
        by unfold accA sw; omega⟩ ⟨by unfold cG sw; omega, by unfold cG sw; omega⟩ habs4 habsH).mono le_rfl ?_
    rintro c' ⟨hbit, h1, h2, h3⟩
    refine ⟨by grind, auto hfin c'⟩
  · -- code `1`: `σ = 1`
    have hsp : σ = 1 := by grind [dirOf]
    refine (auto callAbsCmp_irs (o := cG) hI₄ E.hG hW3
      ⟨by unfold accA sw; omega, by unfold accA sw; omega, by unfold oAbsA sw; omega,
        by unfold oAbsA sw; omega⟩ ⟨by unfold cG sw; omega, by unfold cG sw; omega⟩ habsH habs4).mono le_rfl ?_
    rintro c' ⟨hbit, h1, h2, h3⟩
    refine ⟨by grind, auto hfin c'⟩

end exec

/-- **Task A: the genuineness check.** -/
theorem genTask : GenTask :=
  ⟨mkG, κGen, fun _ _ _ _ _ _ _ _ _ _ _ E => genOK_mkG E⟩
