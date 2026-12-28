module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFTest
public import Chazelle.Core.RestoreTDisp
public import Chazelle.Core.RestoreTSetup

/-!
# WP-E, the search on the RAM (`FindOK`), part 4: comparing keys of the host walk

`fKey a b d e`: set the registers the key primitives read (`83020` the chain descriptor address
`MD + 1`, `83021` the model header word, `83022 = 0`, `83023 = 1`, `83000 = MD`), then run the
test's dispatcher `gKey`: bits `50210` (`key x < key y`) and `50211` (`key y < key x`) for the
positions `x = (a, b)`, `y = (d, e)` of the host model.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim NFLoc SignK

/-- The setup of a key comparison. -/
def fKeySetL : List Instr := [.addN 83020 81000 81012, .loadN 83021 81000, .constN 83022 0,
  .constN 83023 1, .copyN 83000 81000]

/-- **A key comparison** of the host positions `(a, b)` and `(d, e)`. -/
def fKey (a b d e : ℕ) : Stmt := Stmt.block fKeySetL ;; gKey a b d e

theorem fKeySet_eff (m f : ℕ → ℕ) :
    regB m fKeySetL f 83020 = f 81000 + f 81012 ∧ regB m fKeySetL f 83021 = m (f 81000) ∧
      regB m fKeySetL f 83022 = 0 ∧ regB m fKeySetL f 83023 = 1 ∧
      regB m fKeySetL f 83000 = f 81000 ∧
      ∀ q, q ≠ 83000 → q ≠ 83020 → q ≠ 83021 → q ≠ 83022 → q ≠ 83023 →
        regB m fKeySetL f q = f q := by
  refine ⟨by simp [fKeySetL, regB, regI, upd], by simp [fKeySetL, regB, regI, upd],
    by simp [fKeySetL, regB, regI, upd], by simp [fKeySetL, regB, regI, upd],
    by simp [fKeySetL, regB, regI, upd], fun q h0 h1 h2 h3 h4 => regB_other m _ f fun i hi => ?_⟩
  grind [dstI, fKeySetL]

variable {E : FEnv} {c₀ c : Config}

/-- The registers a key comparison writes in band `bRestore`. -/
def KeyW (q : ℕ) : Prop := q = 83000 ∨ (83020 ≤ q ∧ q ≤ 83023)

attribute [grind =] KeyW

set_option hygiene false

local macro "have_h8" : tactic => `(tactic| (
    have h8 : agreesOn q c' c₁, 80000 ≤ q → q < 90000 := fun q h1 h2 =>
      auto hf.1 q (by rw [band8 h1 h2]; simp [primBands, bRestore, bSign, bLocate])))

/-- **A key comparison** as a run step of the search. -/
theorem fKey_fs (hE : FGood E c₀) {B : Finset ℕ} (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    {a b d e : ℕ} (ha : InR a) (hb : InR b) (hd : InR d) (he : InR e)
    (hka : ¬ KeyW a) (hkb : ¬ KeyW b) (hkd : ¬ KeyW d) (hke : ¬ KeyW e)
    (hx : E.M.PosG E.P.sheared E.P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : E.M.PosG E.P.sheared E.P.n ⟨c.nreg d, c.nreg e⟩)
    (hroom : c.nreg ALLOC + 11020 ≤ E.W) :
    FRS B E.P E.W c₀ (fKey a b d e) c 11020 (fun c' =>
      BitIs c' 50210 (E.M.key E.P.sheared ⟨c.nreg a, c.nreg b⟩ <
        E.M.key E.P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' 50211 (E.M.key E.P.sheared ⟨c.nreg d, c.nreg e⟩ <
        E.M.key E.P.sheared ⟨c.nreg a, c.nreg b⟩) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q) := by
  have hA := hI.allocA hE
  obtain ⟨hMD, hwf⟩ := Gran.desc_agree' hE.hwf hE.hMD (hI.agree hE)
  have i0 : c.nreg 81000 = E.MD := by rw [auto hI.hin, hE.i0]
  have_k1
  have hAW := hI.hw.1 ALLOC
  have hMD6 : E.MD + 6 ≤ c.nreg ALLOC := le_trans hwf.1 hA
  refine (FRS.seq (K₂ := 11010) (FRS.block hB fKeySetL hI (by
      simp only [fKeySetL, okB, okI, FScr, FOut]
      grind)) fun c₁ hI₁ _ h₁ => ?_).mono
    (by simp [fKeySetL]) fun _ h => h
  obtain ⟨s20, s21, s22, s23, s00, sfr⟩ := fKeySet_eff c.nmem c.nreg
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem fKeySetL c.nreg q := fun q => by rw [h₁]
  have m₁ : c₁.nmem = c.nmem := by grind
  have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := by
    rwd [e₁, sfr]
  have f₁ : agreesOn q c₁ c, ¬ KeyW q := fun q hq => by
    rw [e₁, auto sfr q]
  have r20 : c₁.nreg 83020 = E.MD + 1 := by grind
  have r21 : c₁.nreg 83021 = c.nmem E.MD := by grind
  have r23 : c₁.nreg 83023 = 1 := by grind
  have hx₁ : E.M.PosG E.P.sheared E.P.n ⟨c₁.nreg a, c₁.nreg b⟩ := by grind
  have hy₁ : E.M.PosG E.P.sheared E.P.n ⟨c₁.nreg d, c₁.nreg e⟩ := by grind
  rw [← f₁ a hka, ← f₁ b hkb, ← f₁ d hkd, ← f₁ e hke]
  have hfin : ∀ c' : Config, (agreesOn q c' c₁, 80000 ≤ q → q < 90000) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q := by grind
  rcases hMD with ⟨h0, H, C, hC, hM⟩ | ⟨h1, hbit, hM⟩
  · -- a chain model
    obtain ⟨c', k, ex, hk, b1, b2, hf⟩ := auto keyCmp_exec ha hb hd he hI₁.hw hE.hG hE.hWh (by rw [m₁, r20, hA₁]; exact (hwf.mono hA).2 h0) (by rwa [m₁, r20])
      _ (by grind [PosOK, Core.Model.PosG]) (by grind [Core.Model.PosG, PosOK]) (walk_le_W hE.hMD hE.hwf hE.hWh hM)
    have_h8
    refine auto FRS.prim hB hI₁ (auto .ifLtN_true)
  · -- the interior model
    have hn := interior_n (P := E.P)
    have hD : c₁.nreg 83000 + 1 ≤ E.W := by grind
    have hmd : c₁.nmem (c₁.nreg 83000 + 1) = c.nmem (E.MD + 1) := by grind
    rw [hM] at hx₁ hy₁
    obtain ⟨c', k, ex, hk⟩ := iKey_exec
      hE.hG (by have := hE.hWh; grind) hI₁.hw hbit hmd hD
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          unfold InR at ha hb hd he
          omega)
      hx₁.2.1 hy₁.2.1 (by rw [← hn]; exact hx₁.1) (by rw [← hn]; exact hy₁.1)
    have hf := frame_of_frameB (exec_frameB ex (wr_iKey a b d e)) Bik_band k
    have_h8
    refine auto FRS.prim hB hI₁ (auto .ifLtN_false)
