module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFin2
public import Chazelle.Core.SweepEvStartM

/-!
# The sweep (WP-D), stage 2, the finish of a stop origin: the offsets (RAM)

`slfOffs`: the offsets of the attachments `A₀` (`oF0 + 1, oF0 + 2`) and `A₁` (`a1F + 1, a1F + 2`)
compared with `Lst` (the start key `(cGL, 0)`) and with `0` (the base `(cGW, 0)`), and the anchor
flag `slfA` (`1` iff an attachment lies before the start).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

variable {ex hx y o e h : ℕ}

/-- One comparison of the offset of `(ex, hx)` with that of `(y, 0)`. -/
def slfCmp (ex hx y o : ℕ) : Stmt := callOff (sw 2) ex hx y K0 cGW o

/-- The anchor flag. -/
def slfAnc : Stmt :=
  .ifLtN K0 slfO (.instr (.constN slfA 1))
    (.ifLtN K0 (slfO + 4) (.instr (.constN slfA 1)) (.instr (.constN slfA 0)))

/-- **The offsets** of `A₀`, `A₁` against `Lst` and `0`, and the anchor flag. -/
def slfOffs : Stmt :=
  (slfCmp (oF0 + 1) (oF0 + 2) cGL slfO ;; slfCmp (oF0 + 1) (oF0 + 2) cGW (slfO + 2)) ;;
    (slfCmp (a1F + 1) (a1F + 2) cGL (slfO + 4) ;;
      slfCmp (a1F + 1) (a1F + 2) cGW (slfO + 4 + 2)) ;; slfAnc

/-- The offset of a stored position. -/
noncomputable def slfOff (P : Polygon) (J : Merge.Junction) (c : Config) (e h : ℕ) : ℝ :=
  J.oW ((c.nreg e) + J.whole.model.param P.sheared ⟨c.nreg e, c.nreg h⟩)

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

/-- **One comparison.** -/
theorem slfCmp_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hr : 240000 ≤ ex ∧ ex < 250000 ∧ 240000 ≤ hx ∧ hx < 250000 ∧ 240000 ≤ y ∧ y < 250000)
    (ho : 240700 ≤ o ∧ o + 1 < 250000)
    (hex : c.nreg ex < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨c.nreg ex, c.nreg hx⟩)
    (h6 : c.nreg hx = 0 → 6 ≤ c.nreg ex) (hyn : c.nreg y < J.whole.model.W.n)
    (h6y : 6 ≤ c.nreg y) {v : ℝ} (hv : J.oW ((c.nreg y) + 0) = v)
    (hroom : c.nreg ALLOC + 11008 ≤ W) :
    IRS P W c₀ (slfCmp ex hx y o) c 11008 (fun c' =>
      BitIs c' o (slfOff P J c ex hx < v) ∧ BitIs c' (o + 1) (v < slfOff P J c ex hx) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ o → r ≠ o + 1 → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hgw := E.gw' hI
  have_k0
  have_hgn_2
  refine (callOff_irs hI (E.ctxW' hI)
    (by grind) ho hex hyn (by omega) hpp
    (by grind [Core.Model.ProperPos, Model.param]) h6 (fun _ => h6y) hroom).mono le_rfl ?_
  rintro c' ⟨b1, b2, fr, hA, hm⟩
  rw [hgw, k0] at b1 b2
  have hk : ∀ e h, J.whole.model.key P.sheared ⟨e, h⟩ =
      e + J.whole.model.param P.sheared ⟨e, h⟩ := fun _ _ => rfl
  rw [show off J.whole.model.W.n (gW J)
      (J.whole.model.key P.sheared ⟨c.nreg y, 0⟩) = v by
      exact hv] at b1 b2
  exact ⟨b1, b2, fr, hA, hm⟩

/-! ## Frames -/

/-- The frame of a finish step writing the registers `R`. -/
def SlfFr (R : ℕ → Prop) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ R r → r ≠ ALLOC) ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

theorem SlfFr.trans {R : ℕ → Prop} {c c₁ c₂ : Config} (h₁ : SlfFr R c c₁) (h₂ : SlfFr R c₁ c₂) :
    SlfFr R c c₂ :=
  ⟨fun r a b d => (auto h₂.1 r).trans (auto h₁.1 r), h₁.2.1.trans h₂.2.1,
    fun a ha => (h₂.2.2 a (by have := h₁.2.1; omega)).trans (h₁.2.2 a ha)⟩

theorem SlfFr.mono {R R' : ℕ → Prop} {c c' : Config} (h : SlfFr R c c') (hR : ∀ r, R r → R' r) :
    SlfFr R' c c' :=
  ⟨fun r a b d => auto h.1 r, h.2.1, h.2.2⟩

/-- The registers of the offsets step. -/
def slfOffR (r : ℕ) : Prop := sw 4054 ≤ r ∧ r ≤ sw 4062

attribute [grind =] slfOffR

theorem slfAnc_irs (hI : IInv W c₀ c) (k0 : c.nreg K0 = 0) (hb0 : c.nreg slfO ≤ 1)
    (hb4 : c.nreg (slfO + 4) ≤ 1) (hW : 1 ≤ W) :
    IRS P W c₀ slfAnc c 5 (fun c' => c'.nreg slfA ≤ 1 ∧
      (c'.nreg slfA = 1 ↔ (c.nreg slfO = 1 ∨ c.nreg (slfO + 4) = 1)) ∧
      keeps c' c [slfA] ∧ c'.nmem = c.nmem) := by
  unfold slfAnc
  by_cases h0 : c.nreg K0 < c.nreg slfO
  · refine (IRS.ifT h0 (auto set1_irs)).mono (by norm_num) ?_
    grind
  · refine (IRS.ifF h0 ?_).mono le_rfl fun _ h => h
    by_cases h4 : c.nreg K0 < c.nreg (slfO + 4)
    · refine (IRS.ifT h4 (auto set1_irs)).mono (by norm_num) ?_
      grind
    · refine (IRS.ifF h4 (auto set1_irs)).mono (by norm_num) ?_
      grind

/-- The facts of a position compared in the offsets step. -/
def SlfPos (P : Polygon) (J : Merge.Junction) (c : Config) (e h : ℕ) : Prop :=
  c.nreg e < J.whole.model.W.n ∧
    J.whole.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩ ∧ (c.nreg h = 0 → 6 ≤ c.nreg e)

theorem SlfPos.congr {c c' : Config} (hp : SlfPos P J c e h) (he : c'.nreg e = c.nreg e)
    (hh : c'.nreg h = c.nreg h) : SlfPos P J c' e h := by
  grind [SlfPos]

theorem slfOff_congr {c c' : Config} (he : c'.nreg e = c.nreg e)
    (hh : c'.nreg h = c.nreg h) : slfOff P J c' e h = slfOff P J c e h := by
  grind [slfOff]

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
include E hI

/-- **Comparing a position with the start and the base.** -/
theorem slfCmp2_irs
    (hr : 240000 ≤ ex ∧ ex < 250000 ∧ 240000 ≤ hx ∧ hx < 250000)
    (ho : 240700 ≤ o ∧ o + 3 < 250000) (hoe : ex < o ∨ o + 3 < ex) (hoh : hx < o ∨ o + 3 < hx)
    (hp : SlfPos P J c ex hx) (hroom : c.nreg ALLOC + 2 * 11008 ≤ W) :
    IRS P W c₀ (slfCmp ex hx cGL o ;; slfCmp ex hx cGW (o + 2)) c (2 * 11008) (fun c' =>
      BitIs c' o (slfOff P J c ex hx < Lst J) ∧ BitIs c' (o + 3) (0 < slfOff P J c ex hx) ∧
      SlfFr (fun r => o ≤ r ∧ r ≤ o + 3) c c') := by
  have_hgn_2
  have hgl := (E.hM.fix hI).gl
  have hcl : 240000 ≤ cGL ∧ cGL < 250000 := by grind
  have hcw : 240000 ≤ cGW ∧ cGW < 250000 := by grind
  refine IRS.seq (K₂ := 11008) (auto slfCmp_irs E hI _ _ hp.1 hp.2.1 hp.2.2 (by rw [hgl]; exact auto Nat.mod_lt)
    (by rw [hgl]; exact start_key_ge_six J) (v := (Lst J)) (by
      rw [hgl, oW_def]
      have := off_key hgn (Lst_lt_n J) le_rfl one_pos
      grind)) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨b1, -, fr1, -, hm1⟩
  have k1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r ≠ o → r ≠ o + 1 :=
    fun r h1 h2 h3 h4 => auto fr1 r (band_sw_not (by omega))
  have e1 := auto k1 ex hr.1 hr.2.1
  have h1 := auto k1 hx hr.2.2.1 hr.2.2.2
  have hp1 := hp.congr e1 h1
  refine (slfCmp_irs E hI₁ (by omega) (by omega)
    hp1.1 hp1.2.1 hp1.2.2 (by rw [E.gw' hI₁]; omega) (by rw [E.gw' hI₁]; unfold gW; omega)
    (v := 0) (by rw [E.gw' hI₁, add_zero, oW_def]; exact off_self _ _) (by omega)).mono le_rfl ?_
  rintro c₂ ⟨-, b2, fr2, hA2, hm2⟩
  rw [slfOff_congr e1 h1] at b2
  refine ⟨b1.of_eq (auto fr2 o (band_sw_not (by omega))), b2, ⟨fun r hb hr' ha => ?_, hA₁.trans hA2, fun a ha => ?_⟩⟩
  · rwd [fr2, fr1]
  · rwd [hm2, hm1 a ha]

/-- **The offsets step.** -/
theorem slfOffs_irs
    (hp₀ : SlfPos P J c (oF0 + 1) (oF0 + 2)) (hp₁ : SlfPos P J c (a1F + 1) (a1F + 2))
    (hroom : c.nreg ALLOC + 44037 ≤ W) :
    IRS P W c₀ slfOffs c 44037 (fun c' =>
      BitIs c' slfO (slfOff P J c (oF0 + 1) (oF0 + 2) < Lst J) ∧
      BitIs c' (slfO + 3) (0 < slfOff P J c (oF0 + 1) (oF0 + 2)) ∧
      BitIs c' (slfO + 4) (slfOff P J c (a1F + 1) (a1F + 2) < Lst J) ∧
      BitIs c' (slfO + 7) (0 < slfOff P J c (a1F + 1) (a1F + 2)) ∧
      c'.nreg slfA ≤ 1 ∧ (c'.nreg slfA = 1 ↔ (slfOff P J c (oF0 + 1) (oF0 + 2) < Lst J ∨
        slfOff P J c (a1F + 1) (a1F + 2) < Lst J)) ∧ SlfFr slfOffR c c') := by
  have r1 : 240000 ≤ a1F + 1 ∧ a1F + 1 < 250000 ∧ 240000 ≤ a1F + 2 ∧ a1F + 2 < 250000 := by
    grind
  have hO : 240700 ≤ slfO ∧ slfO + 3 < 250000 := by grind
  have_k0
  refine IRS.seq (K₁ := 2 * 11008) (K₂ := 2 * 11008 + 5) (auto slfCmp2_irs E hI _ hO
    (by unfold oF0 slfO sw; omega) (by unfold oF0 slfO sw; omega)) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨b0, b3, fr1⟩
  have k1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → (r < slfO ∨ slfO + 3 < r) :=
    fun r h1 h2 h3 => auto fr1.1 r (band_sw_not (by omega))
  have e1 := k1 (a1F + 1) r1.1 r1.2.1 (by unfold a1F slfO sw; omega)
  have h1 := k1 (a1F + 2) r1.2.2.1 r1.2.2.2 (by unfold a1F slfO sw; omega)
  refine IRS.seq (auto slfCmp2_irs E hI₁ r1 (by unfold slfO sw; omega)
    (by unfold a1F slfO sw; omega) (by unfold a1F slfO sw; omega) (hp₁.congr e1 h1)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨b4, b7, fr2⟩
  rw [slfOff_congr e1 h1] at b4 b7
  have k2 : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → (r < slfO + 4 ∨ slfO + 4 + 3 < r) :=
    fun r h1 h2 h3 => auto fr2.1 r (band_sw_not (by omega))
  have b0' := b0.of_eq (auto k2 slfO)
  refine (slfAnc_irs hI₂ (by grind) b0'.1 b4.1 (by omega)).mono le_rfl ?_
  rintro c₃ ⟨a1, a2, a3⟩
  have hne : agreesOn q c₃ c₂, (q < slfA ∨ slfA < q) := by grind
  refine ⟨auto b0'.of_eq,
    auto (b3.of_eq (auto k2 (slfO + 3))).of_eq,
    auto b4.of_eq,
    auto b7.of_eq, a1, ?_, ?_⟩
  · rw [a2, b0'.2, b4.2]
  · refine (fr1.mono (by grind)).trans ((fr2.mono (by grind)).trans
      ⟨by grind,
        by grind,
        by grind⟩)
    all_goals grind
