module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFEnd

/-!
# WP-E, the search on the RAM (`FindOK`), part 10: the tests at an end of a node chord

`endTst s σ`: if the host edge `s + 1` of the end is in the edge range `[81021, 81025)`, test the
candidate `(s + 1, s + 2)` (height vertex `81152`) in the direction `σ` (towards the other end)
and then in the other direction; keep the far position (`s + 3`, `s + 4`) of the first test and
`s + 5 := [the flag was clear ∧ valid ∧ hit ∧ (s + 4 ≠ 0 ∨ 81021 ≤ s + 3)]` (`s + 8` keeps the
flag before the tests).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B : Finset ℕ} {s σ : ℕ}

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B)
include hE hB

/-- **The test call with its outcome.** -/
theorem tcall_out
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hcand : c.nreg 81007 = 0 →
      CandOK E ⟨c.nreg 81060, c.nreg 81061⟩ (c.nreg 81062) (c.nreg 81063))
    (hroom : c.nreg ALLOC + tK E ≤ E.W) :
    FRS B E.P E.W c₀ (tcall E.sT) c (tK E) (fun c' => TKeep c c' ∧ FWin E c' ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        c.nreg 81061 = 0 → GoodAt E reg (c.nreg 81060) (c.nreg 81063) → c'.nreg 81007 = 1) ∧
      (c.nreg 81007 = 0 → TOut E c c')) := by
  refine (tcall_fs hE hB hBT hI hw.1 hcand hroom).mono le_rfl
    fun c' ⟨hk, hfl, h1, h0⟩ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw.1 with hz | ho
  · have hout := h0 hz
    exact ⟨hk, ⟨hfl, fun hf reg hregs => (hout.2.2 reg hregs).1 hf⟩, by omega,
      fun reg hregs hch hx1 hg => auto hout.good, fun _ => hout⟩
  · obtain ⟨f1, t8, t9, t10⟩ := h1 ho
    refine ⟨hk, ⟨hfl, fun _ reg hregs => ?_⟩, fun _ => f1, by grind⟩
    rw [t8, t9, t10]; exact hw.2 ho reg hregs

/-- The validity bit of the first test. -/
def endVal (s : ℕ) : Stmt :=
  .ifLtN 81011 (s + 8) .skip (.ifLtN 81011 83010 (.ifLtN 81011 83011
    (.ifLtN 81011 (s + 4) (Stmt.block [.constN (s + 5) 1])
      (.ifLtN (s + 3) 81021 .skip (Stmt.block [.constN (s + 5) 1]))) .skip) .skip)

theorem endVal_fs (hI : FInv E.W c₀ c)
 (hs5 : SReg (s + 5)) (h5 : c.nreg (s + 5) = 0)
     :
    FRS B E.P E.W c₀ (endVal s) c 11 (fun c' => c'.nreg (s + 5) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 ↔ (c.nreg (s + 8) = 0 ∧ 0 < c.nreg 83010 ∧ 0 < c.nreg 83011 ∧
        (0 < c.nreg (s + 4) ∨ c.nreg 81021 ≤ c.nreg (s + 3)))) ∧
      agreesOn q c' c, q ≠ s + 5) := by
  have k0 : c.nreg 81011 = 0 := by rw [auto hI.hin, hE.k0]
  have no : ¬ (c.nreg (s + 8) = 0 ∧ 0 < c.nreg 83010 ∧ 0 < c.nreg 83011 ∧
      (0 < c.nreg (s + 4) ∨ c.nreg 81021 ≤ c.nreg (s + 3))) →
      FRS B E.P E.W c₀ .skip c 0 (fun c' => c'.nreg (s + 5) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 ↔ (c.nreg (s + 8) = 0 ∧ 0 < c.nreg 83010 ∧ 0 < c.nreg 83011 ∧
        (0 < c.nreg (s + 4) ∨ c.nreg 81021 ≤ c.nreg (s + 3)))) ∧
      agreesOn q c' c, q ≠ s + 5) := fun hn =>
    auto FRS.skip
  have yes : (c.nreg (s + 8) = 0 ∧ 0 < c.nreg 83010 ∧ 0 < c.nreg 83011 ∧
      (0 < c.nreg (s + 4) ∨ c.nreg 81021 ≤ c.nreg (s + 3))) →
      FRS B E.P E.W c₀ (Stmt.block [.constN (s + 5) 1]) c 1 (fun c' => c'.nreg (s + 5) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 ↔ (c.nreg (s + 8) = 0 ∧ 0 < c.nreg 83010 ∧ 0 < c.nreg 83011 ∧
        (0 < c.nreg (s + 4) ∨ c.nreg 81021 ≤ c.nreg (s + 3)))) ∧
      agreesOn q c' c, q ≠ s + 5) := fun hy =>
    (setR_fs hB hI hs5 (by have := hE.hWh; grind)).mono le_rfl fun c' ⟨v, f⟩ =>
      ⟨by omega, by omega, f⟩
  by_cases a1 : c.nreg 81011 < c.nreg (s + 8)
  · exact auto (FRS.ifT a1 (no fun h => by omega)).mono
  refine_ifF_2
  by_cases a2 : c.nreg 81011 < c.nreg 83010
  · refine (FRS.ifT a2 ?_).mono (K := 9) (by omega) fun _ h => h
    by_cases a3 : c.nreg 81011 < c.nreg 83011
    · refine (FRS.ifT a3 ?_).mono (K := 7) (by omega) fun _ h => h
      by_cases a4 : c.nreg 81011 < c.nreg (s + 4)
      · exact auto (FRS.ifT a4 (yes ⟨by omega, by omega,
          by omega, auto Or.inl⟩)).mono _
          fun _ h => h
      refine (FRS.ifF a4 ?_).mono le_rfl fun _ h => h
      by_cases a5 : c.nreg (s + 3) < c.nreg 81021
      · exact auto (FRS.ifT a5 (no fun h => by
          rcases h.2.2.2 with h' | h' <;> omega)).mono
      · exact auto (FRS.ifF a5 (yes ⟨by omega, by omega,
          by omega, auto Or.inr⟩)).mono _ fun _ h => h
    · exact auto (FRS.ifF a3 (no fun h => by omega)).mono
  · exact auto (FRS.ifF a2 (no fun h => by omega)).mono

/-- The candidate of an end in direction `σ`, after saving the flag in `s + 8`. -/
def endCandL (s σ : ℕ) : List Instr := [.copyN (s + 8) 81007, .copyN 81060 (s + 1),
  .copyN 81061 (s + 2), .copyN 81062 81152, .constN 81063 σ]

/-- The two tests at an end. -/
def endRun (s σ : ℕ) (sT : Stmt) : Stmt :=
  Stmt.block (endCandL s σ) ;; tcall sT ;;
    Stmt.block [.copyN (s + 3) 83012, .copyN (s + 4) 83013] ;; endVal s ;;
      Stmt.block [.constN 81063 (1 - σ)] ;; tcall sT

/-- The cost bound of `endRun`. -/
def erK (E : FEnv) : ℕ := 2 * tK E + 19

/-- The registers an end's tests write below the test's registers. -/
def RunW (s q : ℕ) : Prop := VertW q ∨ q = s + 3 ∨ q = s + 4 ∨ q = s + 5 ∨ q = s + 8

attribute [grind =] RunW

/-- **The two tests at an end.** -/
theorem endRun_fs
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hs : 81100 ≤ s ∧ s + 9 < 83000) (hσ : σ ≤ 1) (h5 : c.nreg (s + 5) = 0)
    (hcand : ∀ σb, σb ≤ 1 → CandOK E ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ (c.nreg 81152) σb)
    (h52 : 81152 ≠ s + 8) (hroom : c.nreg ALLOC + erK E ≤ E.W) :
    FRS B E.P E.W c₀ (endRun s σ E.sT) c (erK E) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ RunW s q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        c.nreg (s + 2) = 0 → ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg (s + 1)) σb →
          c'.nreg 81007 = 1) ∧
      c'.nreg (s + 5) ≤ 1 ∧ (c'.nreg (s + 5) = 1 → c.nreg 81007 = 0) ∧
      (c.nreg 81007 = 0 → ∃ ct ct' : Config, TOut E ct ct' ∧ ct.nreg 81060 = c.nreg (s + 1) ∧
        ct.nreg 81061 = c.nreg (s + 2) ∧ ct.nreg 81063 = σ ∧
        c'.nreg (s + 3) = ct'.nreg 83012 ∧ c'.nreg (s + 4) = ct'.nreg 83013 ∧
        (c'.nreg (s + 5) = 1 ↔ (ct'.nreg 83010 = 1 ∧ ct'.nreg 83011 = 1 ∧
          (0 < ct'.nreg 83013 ∨ c.nreg 81021 ≤ ct'.nreg 83012))) ∧
        (ct'.nreg 81007 = 1 → c'.nreg 81007 = 1))) := by
  obtain ⟨hs1, hs2⟩ := hs
  have hW1 : 1 ≤ E.W := by grind [erK]
  have hAW := hI.hw.1 ALLOC
  have wc : ∀ {c' c'' : Config}, FWin E c' → (agreesOn q c'' c', 81007 ≤ q → q ≤ 81010) →
      FWin E c'' := fun hw' h => by
    unfold FWin
    rwd [h, h,
      h, h]
    exact hw'
  -- the candidate
  refine (FRS.seq (K₂ := 2 * tK E + 14) (FRS.block hB _ hI (by
      simp only [endCandL, okB, okI]
      grind)) fun c₁ hI₁ hA₁ h₁ => ?_).mono
    (by grind [endCandL, erK]) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem (endCandL s σ) c.nreg q := fun q => by rw [h₁]
  have u60 : c₁.nreg 81060 = c.nreg (s + 1) := by
    rw [e₁]; simp [endCandL, regB, regI, upd]
  have u61 : c₁.nreg 81061 = c.nreg (s + 2) := by
    rw [e₁]; simp [endCandL, regB, regI, upd, show s + 2 ≠ 81060 by omega]
  have u62 : c₁.nreg 81062 = c.nreg 81152 := by
    rw [e₁]; simp [endCandL, regB, regI, upd, show s ≠ 81144 by omega]
  have u63 : c₁.nreg 81063 = σ := by rw [e₁]; simp [endCandL, regB, regI, upd]
  have f₁ : agreesOn q c₁ c, q ≠ s + 8 → ¬ VertW q := fun q h1 h2 => by
    unfold VertW at h2
    rw [e₁]; simp [endCandL, regB, regI, upd, h1, show q ≠ 81060 by omega,
      show q ≠ 81061 by omega, show q ≠ 81062 by omega, show q ≠ 81063 by omega]
  have fl₁ : agreesOn q c₁ c, 81007 ≤ q → q ≤ 81010 := by grind
  refine (FRS.seq (K₂ := tK E + 14) (auto tcall_out hE hB hBT hI₁ (wc hw fl₁)
    _ (by rw [show c₁.nreg ALLOC = c.nreg ALLOC by grind]; unfold erK at hroom; omega))
    fun c₂ hI₂ hA₂ ⟨k₂, w₂, m₂, g₂, o₂⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := tK E + 12) (FRS.block hB _ hI₂ (by
      simp only [okB, okI]
      grind)) fun c₃ hI₃ hA₃ h₃ => ?_).mono
    (by grind) fun _ h => h
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem [.copyN (s + 3) 83012, .copyN (s + 4) 83013]
      c₂.nreg q := fun q => by rw [h₃]
  have u3 : c₃.nreg (s + 3) = c₂.nreg 83012 := by
    rw [e₃]; simp [regB, regI, upd]
  have u4 : c₃.nreg (s + 4) = c₂.nreg 83013 := by
    rw [e₃]; simp [regB, regI, upd, show (83013 : ℕ) ≠ s + 3 by omega]
  have f₃ : agreesOn q c₃ c₂, q ≠ s + 3 → q ≠ s + 4 := fun q h1 h2 => by
    rw [e₃]; simp [regB, regI, upd, h1, h2]
  refine (FRS.seq (K₂ := tK E + 1) (auto endVal_fs hE hB hI₃ (s := s)
    _ (by
      rw [auto f₃, auto k₂, auto f₁, h5])) fun c₄ hI₄ hA₄ ⟨v₄, b₄, f₄⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := tK E) (auto setR_fs hB hI₄ (r := 81063)) fun c₅ hI₅ hA₅ ⟨u₅, f₅⟩ => ?_).mono (by omega) fun _ h => h
  have g5 : agreesOn q c₅ c₂, q ≠ 81063 → q ≠ s + 5 → q ≠ s + 3 → q ≠ s + 4 := by grind
  have hcand₂ : c₅.nreg 81007 = 0 → CandOK E ⟨c₅.nreg 81060, c₅.nreg 81061⟩ (c₅.nreg 81062)
      (c₅.nreg 81063) := fun _ => by
    rw [u₅, auto g5 81060,
      auto g5 81061,
      auto g5 81062,
      auto k₂, auto k₂,
      auto k₂, u60, u61, u62]
    grind
  refine (tcall_out hE hB hBT hI₅ (wc w₂ fun q h1 h2 => auto g5 q) hcand₂ (by
      simp only [endCandL, List.length_cons, List.length_nil] at *
      unfold erK at hroom; omega)).mono le_rfl
    fun c₆ ⟨k₆, w₆, m₆, g₆, o₆⟩ => ?_
  have m26 : c₂.nreg 81007 = 1 → c₆.nreg 81007 = 1 := fun h => m₆ (by rw [auto g5]; omega)
  have s5 : c₆.nreg (s + 5) = c₄.nreg (s + 5) := by
    rw [auto k₆, auto f₅]
  have s3 : c₆.nreg (s + 3) = c₂.nreg 83012 := by
    rw [auto k₆, auto f₅, auto f₄, u3]
  have s4 : c₆.nreg (s + 4) = c₂.nreg 83013 := by
    rw [auto k₆, auto f₅, auto f₄, u4]
  have i8 : c₃.nreg (s + 8) = c.nreg 81007 := by
    rw [auto f₃, auto k₂, show c₁.nreg (s + 8) = c.nreg 81007 by
        rw [e₁]; simp [endCandL, regB, regI, upd, show s + 8 ≠ 81060 by omega,
          show s + 8 ≠ 81061 by omega, show s + 8 ≠ 81062 by omega, show s + 8 ≠ 81063 by omega]]
  have i21 : c₃.nreg 81021 = c.nreg 81021 := by
    rw [auto hI₃.hin, auto hI.hin]
  refine ⟨w₆, by
      intro q h1 h2 hq
      rw [k₆ q h1 h2, auto g5 q, k₂ q h1 h2,
        auto f₁ q], by grind,
    fun reg hregs hch hc2 σb hσb hg => ?_, by omega, fun h => ?_, fun hz => ?_⟩
  · rcases (show σb = σ ∨ σb = 1 - σ by omega) with rfl | rfl
    · grind
    · refine g₆ reg hregs hch ?_ ?_
      · rw [auto g5 81061,
          auto k₂, u61]; omega
      · rw [u₅, auto g5 81060, auto k₂, u60]; omega
  · grind
  · have hout := o₂ (by rw [auto fl₁]; exact hz)
    obtain ⟨t0, t1, -⟩ := hout
    grind
